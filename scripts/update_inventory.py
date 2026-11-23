"""Inventory manuscript statements without treating textual references as complete dependencies."""

import argparse
import hashlib
import json
import os
import re
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("paper", nargs="?", type=Path, default=ROOT.parent / "nagata.tex",
                    help="Path to the article source (default: ../nagata.tex from the project root)")
PAPER = parser.parse_args().paper.resolve()
OUTPUT = ROOT / "verification-status.json"
source = PAPER.read_text()
previous = json.loads(OUTPUT.read_text()) if OUTPUT.exists() else {"statements": []}
old = {entry["id"]: entry for entry in previous["statements"]}
pattern = re.compile(
    r"\\begin\{(theorem|lemma|proposition|corollary|definition|construction|remark|example|notation)\}"
    r"(.*?)\\end\{\1\}",
    re.S,
)
matches = list(pattern.finditer(source))
entries = []
for index, match in enumerate(matches):
    kind, body = match.groups()
    line = source.count("\n", 0, match.start()) + 1
    label = re.search(r"\\label\{([^}]+)\}", body)
    key = label.group(1) if label else f"{kind}@line{line}"
    end = matches[index + 1].start() if index + 1 < len(matches) else len(source)
    proofs = re.findall(r"\\begin\{proof\}(.*?)\\end\{proof\}", source[match.end():end], re.S)
    content = body + "".join(proofs)
    digest = hashlib.sha256(content.encode()).hexdigest()
    prior = old.get(key, {})
    # Unlabelled statements move when preceding manuscript text changes. Reuse
    # an unambiguous exact-content match instead of losing their verification.
    if not label and prior.get("content_sha256") != digest:
        candidates = [entry for entry in old.values()
                      if entry["kind"] == kind
                      and entry["id"].startswith(f"{kind}@line")
                      and entry["content_sha256"] == digest]
        if len(candidates) == 1:
            prior = candidates[0]
    status = prior.get("status", "not_formalized")
    if prior.get("content_sha256", digest) != digest and status != "not_formalized":
        status = "needs_review"
    entries.append({
        "id": key,
        "kind": kind,
        "source_line": line,
        "content_sha256": digest,
        "status": status,
        "lean_declarations": prior.get("lean_declarations", []),
        "notes": prior.get("notes", ""),
        "explicit_references": sorted(set(re.findall(r"\\(?:auto|c|C)?ref\{([^}]+)\}", content))),
    })
OUTPUT.write_text(json.dumps({
    "source": os.path.relpath(PAPER, ROOT),
    "source_sha256": hashlib.sha256(source.encode()).hexdigest(),
    "scope": "All named statement environments, including unlabelled remarks. "
             "References are syntactic and do not include all implicit or external dependencies.",
    "statements": entries,
}, indent=2, ensure_ascii=False) + "\n")
print(f"Inventoried {len(entries)} statements in {OUTPUT.name}.")
