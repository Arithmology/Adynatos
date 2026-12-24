"""The checkers refuse untrusted modules and saved proofs that their sources do not produce."""
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from recheck import ROOT, recheck
from leanpipe import replay, tool_env, untrusted

TOOLS = all(shutil.which(x, path=tool_env()['PATH']) for x in ('lean', 'leanexport', 'nanoda_bin'))
PILOT = 'pilots/three_cubes/links'


def committed():
    """Tracked folders that hold a proof export with its Lean sources."""
    out = subprocess.run(['git', 'ls-files', '*SHA256SUMS'], cwd=ROOT, check=True,
                         stdout=subprocess.PIPE, text=True).stdout
    folders = []
    for path in out.split():
        names = {line.split('  ', 1)[1] for line in (ROOT/path).read_text().splitlines()}
        if {'Claims.lean', 'proof.ndjson.gz'} <= names:
            folders.append(str(Path(path).parent))
    return folders


def reseal(folder):
    """Recompute SHA256SUMS, as anyone editing the folder could."""
    names = [line.split('  ', 1)[1] for line in (folder/'SHA256SUMS').read_text().splitlines()]
    (folder/'SHA256SUMS').write_text(''.join(
        hashlib.sha256((folder/n).read_bytes()).hexdigest() + '  ' + n + '\n' for n in names))


class UntrustedModules(unittest.TestCase):
    def test_reports_sorry_and_native_evaluation(self):
        self.assertEqual(untrusted('', 'T.lean:1:8: warning: declaration uses `sorry`'),
                         'declaration uses `sorry`')
        self.assertEqual(untrusted('', "T.lean:1:8: warning: declaration uses 'sorry'"),
                         "declaration uses 'sorry'")
        self.assertEqual(untrusted('example : 2 + 2 = 4 := by native_decide', ''), 'native_decide')
        self.assertEqual(untrusted('example : 2 + 2 = 4 := by decide +native', ''), 'decide +native')
        self.assertIsNone(untrusted('-- not native_decide\n/- nor native_decide -/\n'
                                    'example : 2 + 2 = 4 := by decide +kernel', ''))

    @unittest.skipUnless(TOOLS, 'Lean and Nanoda required')
    def test_replay_refuses_a_module_with_sorry(self):
        # The claim itself depends on no axioms, so only the module check can catch this.
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp)
            (src/'Hole.lean').write_text('theorem hole : 1 = 2 := sorry\n')
            (src/'Claims.lean').write_text('import Hole\ntheorem claim : True := trivial\n#print axioms claim\n')
            with self.assertRaisesRegex(RuntimeError, 'untrusted Lean dependency in Hole'):
                replay(src, ['Hole'], ['claim'], nanoda=False, libraries=[])


@unittest.skipUnless(TOOLS, 'Lean and Nanoda required')
class RebuildBinding(unittest.TestCase):
    def copy(self, tmp):
        folder = Path(tmp)/'evidence'
        shutil.copytree(ROOT/PILOT, folder)
        return folder

    def test_committed_proofs_rebuild_from_their_sources(self):
        folders = committed()
        self.assertIn(PILOT, folders)
        for name in folders:
            with self.subTest(name):
                recheck(ROOT/name, quiet=True, rebuild=True)

    def test_changed_inputs_are_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            folder = self.copy(tmp)
            cases = json.loads((folder/'inputs.json').read_text())
            cases['coprime_left'] = 'True'
            (folder/'inputs.json').write_text(json.dumps(cases))
            reseal(folder)
            with self.assertRaisesRegex(RuntimeError, 'different claims'):
                recheck(folder, quiet=True)

    def test_a_changed_statement_is_refused(self):
        # The export still replays, but it does not prove the recorded statement.
        with tempfile.TemporaryDirectory() as tmp:
            folder = self.copy(tmp)
            audit = json.loads((folder/'audit.json').read_text())
            cases = json.loads((folder/'inputs.json').read_text())
            row = audit['results']['coprime_left']
            changed = row['statement'].replace('¬ v.Coprime e', 'v.Coprime e')
            self.assertNotEqual(changed, row['statement'])
            row['statement'] = cases['coprime_left'] = changed
            (folder/'audit.json').write_text(json.dumps(audit))
            (folder/'inputs.json').write_text(json.dumps(cases))
            reseal(folder)
            recheck(folder, quiet=True)
            with self.assertRaisesRegex(RuntimeError, '(?i)type mismatch'):
                recheck(folder, quiet=True, rebuild=True)

    def test_a_different_export_is_refused(self):
        # Renaming a bound variable keeps every proof valid, so Nanoda still accepts it.
        with tempfile.TemporaryDirectory() as tmp:
            folder = self.copy(tmp)
            data = gzip.decompress((folder/'proof.ndjson.gz').read_bytes())
            changed = data.replace(b',"str":"a_1"}}', b',"str":"renamed"}}', 1)
            self.assertNotEqual(changed, data)
            (folder/'proof.ndjson.gz').write_bytes(gzip.compress(changed, mtime=0))
            reseal(folder)
            recheck(folder, quiet=True)
            with self.assertRaisesRegex(RuntimeError, 'not the one its sources produce'):
                recheck(folder, quiet=True, rebuild=True)


if __name__ == '__main__':
    unittest.main()
