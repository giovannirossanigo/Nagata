"""Check the recorded comparison files and declaration names; not their mathematical meaning."""

import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def record_errors(data, root):
    errors = []
    for entry in data['statements']:
        label = entry['number'] or entry['id']
        review = entry.get('semantic_review', {})
        if entry['status'] == 'needs_review':
            errors.append(f'{label}: the manuscript changed after the comparison')
        if review.get('content_sha256') != entry['content_sha256']:
            errors.append(f'{label}: no comparison for the current statement and proof')
        if not review.get('finding'):
            errors.append(f'{label}: missing comparison note')
        if entry['status'] == 'partial' and not review.get('remaining'):
            errors.append(f'{label}: partial coverage needs an explanation')
        if entry['status'] == 'formalized' and not entry['lean_declarations']:
            errors.append(f'{label}: no Lean declarations recorded')
        fingerprints = review.get('lean_source_sha256', {})
        for path in entry['lean_sources']:
            file = root / path
            if not file.is_file():
                errors.append(f'{label}: missing source {path}')
            elif fingerprints.get(path) != hashlib.sha256(file.read_bytes()).hexdigest():
                errors.append(f'{label}: {path} changed after the comparison')
    return errors


def main():
    data = json.loads((ROOT / 'verification-status.json').read_text())
    errors = record_errors(data, ROOT)
    if errors:
        raise SystemExit('\n'.join(errors))
    names = sorted({name for entry in data['statements'] for name in entry['lean_declarations']})
    code = 'import NagataVerification\n' + '\n'.join('#check @' + name for name in names) + '\n'
    with tempfile.TemporaryDirectory(prefix='nagata-correspondence-') as directory:
        file = Path(directory) / 'Check.lean'
        file.write_text(code)
        result = subprocess.run(['lake', 'env', 'lean', str(file)], cwd=ROOT,
                                text=True, capture_output=True)
    if result.returncode:
        print(result.stdout)
        print(result.stderr)
        raise SystemExit(result.returncode)
    print(f"Checked the source records for {len(data['statements'])} entries and resolved "
          f"{len(names)} Lean declarations. Mathematical correspondence is documented in "
          'docs/CORRESPONDENCE.md.')


if __name__ == '__main__':
    main()
