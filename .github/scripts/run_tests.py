"""Run one shard of the unit tests, as CI does, and fail on any skip.

The live tests skip when lean, leanexport or nanoda_bin is missing, so a
skip means the toolchain is incomplete. Test modules are dealt to shards in
name order. Run from the repository root:

    lake env python3 -BS .github/scripts/run_tests.py --shard 0 --shards 8
    python3 -BS .github/scripts/run_tests.py --shards 8 --list
"""
import argparse
from collections import defaultdict
import os
from pathlib import Path
import sys
import time
import unittest

ROOT = Path(__file__).resolve().parents[2]


def flatten(suite):
    for test in suite:
        if isinstance(test, unittest.TestSuite):
            yield from flatten(test)
        else:
            yield test


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--shard', type=int, default=0, help='zero-based shard index')
    parser.add_argument('--shards', type=int, default=1, help='number of shards')
    parser.add_argument('--list', action='store_true', help='print every shard and exit')
    args = parser.parse_args()
    if not 0 <= args.shard < args.shards:
        parser.error('expected 0 <= --shard < --shards')
    os.chdir(ROOT)
    sys.path.insert(0, str(ROOT))
    loader = unittest.TestLoader()
    suite = loader.discover(str(ROOT), top_level_dir=str(ROOT))
    if loader.errors:
        print(*loader.errors, sep='\n', file=sys.stderr)
        sys.exit('test discovery failed')
    modules = defaultdict(list)
    for test in flatten(suite):
        modules[type(test).__module__].append(test)
    names = sorted(modules)
    if args.list:
        for shard in range(args.shards):
            chosen = names[shard::args.shards]
            count = sum(len(modules[name]) for name in chosen)
            print(f'{shard}: {count} tests in', ' '.join(chosen))
        return
    runner = unittest.TextTestRunner(stream=sys.stdout, verbosity=2)
    rows, bad = [], []
    for name in names[args.shard::args.shards]:
        start = time.monotonic()
        result = runner.run(unittest.TestSuite(modules[name]))
        problems = (len(result.failures) + len(result.errors) + len(result.skipped)
                    + len(result.unexpectedSuccesses))
        rows.append((name, result.testsRun, problems, time.monotonic() - start))
        if problems:
            bad.append(name)
    print('\nModule durations')
    for name, run, problems, seconds in rows:
        print(f'  {name}: {run} tests, {seconds:.0f} s'
              + (f', {problems} failed, errored or skipped' if problems else ''))
    summary = os.environ.get('GITHUB_STEP_SUMMARY')
    if summary:
        with open(summary, 'a') as f:
            f.write('| Module | Tests | Problems | Seconds |\n|---|---:|---:|---:|\n')
            f.writelines(f'| `{name}` | {run} | {problems} | {seconds:.0f} |\n'
                         for name, run, problems, seconds in rows)
    if bad:
        sys.exit('failures, errors or skips in ' + ', '.join(bad))


if __name__ == '__main__':
    main()
