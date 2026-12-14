"""Track manuscript statements and flag changes without certifying proof correspondence."""

import argparse
import hashlib
import json
import os
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
KINDS = r"theorem\*?|lemma|proposition|corollary|definition\*?|construction|remark|example|notation|warningenv"
STATEMENT = re.compile(r"\\begin\{(" + KINDS + r")\}(.*?)\\end\{\1\}", re.S)


def digest(text):
    # Source indentation and sentence wrapping do not change the statement.
    text = re.sub(r"(?<!\\)%[^\n]*", "", text)
    return hashlib.sha256(re.sub(r"\s+", "", text).encode()).hexdigest()


def inventory(source, previous, source_path):
    old = {entry["id"]: entry for entry in previous.get("statements", [])}
    by_label = {}
    for entry in old.values():
        for label in entry.get("labels", [entry["id"]]):
            by_label[label] = entry
    matches = list(STATEMENT.finditer(source))
    sections = list(re.finditer(r"\\section(?:\[[^\]]*\])?\{", source))
    entries, used = [], set()
    section, counter = 0, 0
    for index, match in enumerate(matches):
        current_section = sum(item.start() < match.start() for item in sections)
        if current_section != section:
            section, counter = current_section, 0
        kind, body = match.groups()
        numbered = not kind.endswith("*")
        if numbered:
            counter += 1
        number = f"{section}.{counter}" if numbered else None
        labels = re.findall(r"\\label\{([^}]+)\}", body)
        next_start = matches[index + 1].start() if index + 1 < len(matches) else len(source)
        following = source[match.end():next_start]
        # Only an immediately following proof belongs to this statement.
        proof_match = re.match(r"\s*\\begin\{proof\}(.*?)\\end\{proof\}", following, re.S)
        proof = proof_match[1] if proof_match else ""
        statement_hash, proof_hash = digest(body), digest(proof)
        content_hash = digest(body + proof)
        key = labels[0] if labels else f"unlabelled:{kind}:{statement_hash[:16]}"
        prior = next((by_label[label] for label in labels if label in by_label), old.get(key, {}))
        if not prior and not labels:
            candidates = [entry for entry in old.values()
                          if entry.get("kind") == kind
                          and not entry.get("labels")
                          and entry.get("statement_sha256") == statement_hash]
            if len(candidates) == 1:
                prior = candidates[0]
                key = prior["id"]
        if prior:
            used.add(prior["id"])
        entry = dict(prior)
        status = prior.get("status", "not_formalized")
        if prior and prior.get("content_sha256") != content_hash and status != "not_formalized":
            entry.setdefault("previous_status", status)
            status = "needs_review"
        entry.update({
            "id": key, "kind": kind, "number": number, "labels": labels,
            "source_line": source.count("\n", 0, match.start()) + 1,
            "statement_sha256": statement_hash, "proof_sha256": proof_hash,
            "content_sha256": content_hash, "status": status,
            "lean_declarations": prior.get("lean_declarations", []),
            "lean_sources": prior.get("lean_sources", []),
            "subject": prior.get("subject", "Correspondence not yet recorded"),
            "notes": prior.get("notes", ""),
            "explicit_references": sorted(set(re.findall(r"\\(?:auto|eq|page|c|C)?ref\{([^}]+)\}", body + proof))),
        })
        entries.append(entry)
    archived = {entry["id"]: entry for entry in previous.get("archived_statements", [])}
    for key, entry in old.items():
        if key not in used and key not in {item["id"] for item in entries}:
            archived[key] = entry
    return {
        "schema_version": 2,
        "source": source_path,
        "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
        "scope": "All numbered statement environments, warnings, and unnumbered introductory "
                 "definitions and theorems. Declaration links are a correspondence index, not "
                 "a certification that a changed manuscript statement has been fully formalized. "
                 "A successful Lean build and axiom audit certify the Lean declarations only.",
        "statements": entries,
        "archived_statements": list(archived.values()),
    }


def coverage_table(data, source_prefix=""):
    lines = ["<!-- manuscript-inventory:start -->", "",
             "| Article | Subject | Correspondence | Lean source |",
             "| --- | --- | --- | --- |"]
    names = {"formalized": "Matched", "partial": "Partial", "needs_review": "Changed since comparison",
             "not_formalized": "Not formalized", "notation": "Notation"}
    for entry in data["statements"]:
        number = entry["number"] or "Introduction (" + entry["kind"].rstrip("*") + ")"
        links = " · ".join(f"[{Path(path).name}]({source_prefix}{path})" for path in entry["lean_sources"])
        lines.append(f"| {number} | {entry['subject']} | {names[entry['status']]} | {links or '—'} |")
    lines.extend(["", "<!-- manuscript-inventory:end -->"])
    return "\n".join(lines)


def comparison_details(data):
    """Keep the readable comparison and its declaration list beside the table."""
    lines = ["<!-- comparison-details:start -->", ""]
    for entry in data["statements"]:
        number = entry["number"] or "Introduction (" + entry["kind"].rstrip("*") + ")"
        lines.extend(["### " + number + " — " + entry["subject"], "", entry["notes"], ""])
        remaining = entry.get("semantic_review", {}).get("remaining")
        if remaining:
            lines.extend(["**Still to formalize.** " + remaining, ""])
        if entry["lean_declarations"]:
            lines.extend(["<details>", "<summary>Lean declarations</summary>", ""])
            lines.extend("- `" + name + "`" for name in entry["lean_declarations"])
            lines.extend(["", "</details>", ""])
    lines.append("<!-- comparison-details:end -->")
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", nargs="?", type=Path, default=ROOT.parent / "nagata.tex")
    parser.add_argument("--check", action="store_true", help="Fail if the ledger or generated table is stale")
    args = parser.parse_args()
    output = ROOT / "verification-status.json"
    previous = json.loads(output.read_text()) if output.exists() else {}
    paper = args.paper.resolve()
    data = inventory(paper.read_text(), previous, os.path.relpath(paper, ROOT))
    serialized = json.dumps(data, indent=2, ensure_ascii=False) + "\n"
    readme = ROOT / "docs" / "CORRESPONDENCE.md"
    if not readme.exists():
        readme = ROOT / "README.md"
    old_readme = readme.read_text()
    new_readme = re.sub(r"<!-- manuscript-inventory:start -->.*?<!-- manuscript-inventory:end -->",
                        lambda _: coverage_table(data, "../" if readme.parent.name == "docs" else ""), old_readme, flags=re.S)
    if "<!-- comparison-details:start -->" in new_readme:
        new_readme = re.sub(r"<!-- comparison-details:start -->.*?<!-- comparison-details:end -->",
                            lambda _: comparison_details(data), new_readme, flags=re.S)
    if args.check:
        if not output.exists() or output.read_text() != serialized or old_readme != new_readme:
            raise SystemExit("The manuscript inventory is stale; run scripts/update_inventory.py first.")
    else:
        output.write_text(serialized)
        if old_readme != new_readme:
            readme.write_text(new_readme)
    print(f"Inventoried {len(data['statements'])} statements; "
          f"{len(data['archived_statements'])} earlier entries retained separately.")


if __name__ == "__main__":
    main()
