"""Check the regression corpus and reject stale or corrupted evidence."""
from collections import Counter
import json
from pathlib import Path
import tempfile
import unittest

import catalogue
from theorems import ROOT, search
from leanpipe import printed_root


def read(path):
    return json.loads((ROOT/path).read_text())


class CatalogueTests(unittest.TestCase):

    def test_binder_headers(self):
        self.assertTrue(printed_root('theorem Goal (n : Nat) :', 'Goal'))
        self.assertTrue(printed_root('theorem Goal :', 'Goal'))
        self.assertFalse(printed_root('theorem Goal_extra :', 'Goal'))
        self.assertFalse(printed_root('theorem Goal.sub :', 'Goal'))
        self.assertFalse(printed_root('axiom Goal :', 'Goal'))

    def test_tampering(self):
        with tempfile.TemporaryDirectory() as tmp:
            dst = Path(tmp)
            (dst/'SHA256SUMS').write_text('0'*64+'  catalogue.json\n')
            (dst/'catalogue.json').write_text('{}')
            with self.assertRaisesRegex(RuntimeError,'changed'):
                catalogue.replay(dst)
            with self.assertRaisesRegex(RuntimeError,'missing exported theorem'):
                raw = dst/'proof.ndjson'
                raw.write_text('{"meta":{}}\n{"in":1,"str":{"pre":0,"str":"AdynatosRule0"}}\n')
                catalogue.audit_export(raw,['AdynatosRule0'])
            with self.assertRaisesRegex(RuntimeError,'fresh'):
                search({'example':'False'},1,dst)


if __name__ == '__main__':
    unittest.main()
