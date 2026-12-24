"""The adynatos command runs each script as a checkout would."""
import contextlib
import io
from pathlib import Path
import shutil
import subprocess
import sys
import unittest

try:
    import tomllib
except ImportError:  # Python 3.10
    tomllib = None

from adynatos import cli

sys.path.insert(0, str(Path(__file__).resolve().parent/'engine'))
from leanpipe import tool_env  # noqa: E402

ROOT = Path(__file__).resolve().parent


class CommandTests(unittest.TestCase):
    def test_every_command_names_a_script(self):
        for name, (script, _, _) in cli.COMMANDS.items():
            with self.subTest(name):
                self.assertTrue((ROOT/script).is_file())

    def test_a_checkout_runs_in_place(self):
        self.assertEqual(cli.ROOT, ROOT)

    def test_help_lists_every_command(self):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            self.assertEqual(cli.main([]), 0)
        for name in cli.COMMANDS:
            self.assertIn(f'  {name} ', out.getvalue())

    def test_unknown_command_fails(self):
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(cli.main(['nope']), 2)

    @unittest.skipIf(tomllib is None, 'tomllib needs Python 3.11')
    def test_the_wheel_carries_every_script_and_its_data(self):
        config = tomllib.loads((ROOT/'pyproject.toml').read_text())
        shipped = set(config['tool']['hatch']['build']['targets']['wheel']['force-include'])
        tracked = subprocess.run(['git', 'ls-files', '*.py'], cwd=ROOT, check=True,
                                 capture_output=True, text=True).stdout.split()
        scripts = {name for name in tracked if '/' not in name and not name.startswith('test_')}
        self.assertLessEqual(scripts, shipped)
        # What the scripts read from the checkout.
        self.assertLessEqual({'engine', 'lean', 'lean-toolchain', 'theorem_cases.json',
                              'benchmarks/holdout.json'}, shipped)

    @unittest.skipUnless(shutil.which('nanoda_bin', path=tool_env()['PATH']), 'Nanoda required')
    def test_recheck_through_the_command(self):
        result = subprocess.run([sys.executable, '-BS', '-m', 'adynatos', 'recheck', 'examples/lemmas'],
                                cwd=ROOT, env=tool_env(), capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn('no errors', result.stdout)


if __name__ == '__main__':
    unittest.main()
