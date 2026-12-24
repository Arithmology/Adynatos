"""Replay every committed proof export with Nanoda, as CI does.

Run from the repository root with the pinned toolchain active:

    lake env python3 -BS .github/scripts/replay_exports.py

Each tracked directory with a SHA256SUMS manifest is checked the way its
contents call for. The inventory replays through catalogue.py and proof
batches through recheck.py. A search that proved nothing has no export, so
its audit must not claim a proof.
"""
from contextlib import redirect_stdout
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
import catalogue  # noqa: E402
from recheck import recheck  # noqa: E402


def committed():
    """Directories holding a tracked SHA256SUMS manifest, in path order."""
    out = subprocess.run(['git', 'ls-files', '-z'], cwd=ROOT, check=True,
                         stdout=subprocess.PIPE).stdout.decode()
    return sorted(Path(name).parent for name in out.split('\0')
                  if name.endswith('/SHA256SUMS'))


def files(folder):
    """Check every digest in SHA256SUMS and return the listed file names."""
    names = set()
    for line in (folder/'SHA256SUMS').read_text().splitlines():
        digest, name = line.split('  ', 1)
        if Path(name).name != name or name in names:
            raise RuntimeError('invalid manifest')
        if hashlib.sha256((folder/name).read_bytes()).hexdigest() != digest:
            raise RuntimeError('changed file ' + name)
        names.add(name)
    return names


def unproved(folder):
    audit = json.loads((folder/'audit.json').read_text())
    statuses = [row['status'] for row in audit['results'].values()]
    if (audit['roots'] or audit['lean'] not in {'NO_CLAIMS', 'NO_PROOFS'}
            or set(statuses) - {'UNKNOWN'}):
        raise RuntimeError('the audit claims a proof but there is no export')
    return f'{len(statuses)} UNKNOWN, nothing to replay'


def replay(folder):
    names = files(folder)
    if 'catalogue.json' in names:
        with redirect_stdout(io.StringIO()) as log:
            catalogue.replay(folder)
        return log.getvalue().splitlines()[0]
    if 'proof.ndjson.gz' in names:
        recheck(folder, quiet=True)
        audit = json.loads((folder/'audit.json').read_text())
        return f"{len(audit['roots'])} roots, {audit['declarations']} declarations"
    return unproved(folder)


def main():
    rows, failed = [], 0
    for rel in committed():
        start = time.monotonic()
        try:
            result = replay(ROOT/rel)
        except Exception as exc:  # report every folder before failing
            failed += 1
            result = f'FAILED: {exc}'
        seconds = time.monotonic() - start
        print(f'{rel}: {result} ({seconds:.0f} s)', flush=True)
        rows.append((rel, result, seconds))
    summary = os.environ.get('GITHUB_STEP_SUMMARY')
    if summary:
        with open(summary, 'a') as f:
            f.write('| Export | Result | Seconds |\n|---|---|---:|\n')
            f.writelines(f'| `{rel}` | {result} | {seconds:.0f} |\n'
                         for rel, result, seconds in rows)
    if not rows:
        sys.exit('no committed exports found')
    if failed:
        sys.exit(f'{failed} of {len(rows)} exports failed')
    print(f'All {len(rows)} committed exports verified')


if __name__ == '__main__':
    main()
