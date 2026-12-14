"""Changes to the compared source must not retain an apparently current record."""

import hashlib
from pathlib import Path
import tempfile
import unittest
from check_correspondence import record_errors


class CorrespondenceTests(unittest.TestCase):
    def test_source_change_is_detected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            file = root / 'Example.lean'
            file.write_text('theorem example : True := trivial\n')
            entry = {'id': 'example', 'number': '1.1', 'status': 'formalized',
                     'content_sha256': 'paper', 'lean_declarations': ['example'],
                     'lean_sources': ['Example.lean'],
                     'semantic_review': {'content_sha256': 'paper', 'finding': 'The claims agree.',
                         'lean_source_sha256': {'Example.lean': hashlib.sha256(file.read_bytes()).hexdigest()}}}
            data = {'statements': [entry]}
            self.assertEqual(record_errors(data, root), [])
            file.write_text('theorem example (h : False) : False := h\n')
            self.assertTrue(any('changed after' in e for e in record_errors(data, root)))

    def test_partial_entry_requires_the_missing_assertion(self):
        entry = {'id': 'example', 'number': '1.1', 'status': 'partial',
                 'content_sha256': 'paper', 'lean_declarations': [], 'lean_sources': [],
                 'semantic_review': {'content_sha256': 'paper', 'finding': 'One implication.'}}
        errors = record_errors({'statements': [entry]}, Path('.'))
        self.assertTrue(any('needs an explanation' in e for e in errors))


if __name__ == '__main__':
    unittest.main()
