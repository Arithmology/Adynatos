"""Compare proof coverage on the frozen claims using the local Lean toolchain."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

from theorems import ROOT, search, tool_env
from leanpipe import require, tool, write_json


def baseline(cases, tactic):
    """Run anonymous examples without importing other provers' proofs."""
    env = tool_env()
    lines = [s for s in (ROOT/'lean/AdynatosCatalogue.lean').read_text().splitlines()
             if s.startswith('import ')]
    lines += ['set_option autoImplicit false', 'set_option maxHeartbeats 1000000',
              'set_option maxRecDepth 8192']
    keys = {}
    for key, statement in cases.items():
        keys[len(lines)+1] = key
        lines.append(f'example : {statement} := by first | ({tactic}; done) | fail "NO_PROOF"')
    with tempfile.TemporaryDirectory() as tmp:
        proc = subprocess.run([tool('lean', env), '-j2', '-s131072', '--json', '--stdin'],
                              cwd=tmp, env=env, input='\n'.join(lines)+'\n',
                              text=True, capture_output=True)
    missed = set()
    for line in proc.stdout.splitlines():
        msg = json.loads(line)
        if msg['severity'] == 'error':
            require(msg['data'].splitlines()[0] == 'NO_PROOF', line)
            missed.add(keys[msg['pos']['line']])
    require(proc.returncode == int(bool(missed)), proc.stderr or 'Lean failed')
    return set(cases) - missed


def compare(out, inputs):
    cases = {}
    for path in inputs:
        batch = json.loads(path.read_text())
        require(not cases.keys() & batch.keys(), 'duplicate benchmark case in '+str(path))
        cases.update(batch)
    controls = {k for k in cases if k.startswith('control_')}
    audit = search(cases, 3, out/'proofs')
    solved = {'adynatos': {k for k,r in audit['results'].items() if r['status'] == 'PROVED'}}
    for tactic in ('grind', 'grind +suggestions', 'aesop'):
        solved[tactic] = baseline(cases, tactic)
    results = {}
    for name, proofs in solved.items():
        require(not proofs & controls, f'{name} proved a control')
        unique = proofs.difference(*(p for t,p in solved.items() if t != name))
        results[name] = dict(proved=sorted(proofs), unique=sorted(unique))
        print(f'{name} proved {len(proofs)}/{len(cases)-len(controls)}, {len(unique)} unique')
    write_json(out/'comparison.json', dict(toolchain=audit['toolchain'],
               controls=sorted(controls), results=results))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True, help='fresh output directory')
    parser.add_argument('--cases', type=Path, nargs='+', default=[ROOT/'benchmarks/holdout.json'],
                        help='one or more trusted Lean proposition sets')
    args = parser.parse_args()
    output = args.out.resolve()
    require(not output.exists(), 'choose a fresh output directory')
    compare(output, args.cases)
