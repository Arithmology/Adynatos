"""Independent checks for the frozen manifests. Run from the repository root."""
import argparse
from pathlib import Path
import re
import subprocess
import tempfile

from benchmark import baseline
from manifest import prepare, read
from theorems import ROOT, checked_cmd, tool, tool_env, write_json, require


def controls(docs):
    """Shift the constant term so the all-ones vector solves the equation."""
    batch = {}
    for key, doc in docs.items():
        equation, *rest = doc['constraints']
        lhs, rhs = equation.split('=')
        delta = f'({lhs})-({rhs})'
        at_one = re.sub(r'\b[xyz]\b', '1', delta)
        batch[key] = dict(doc, constraints=[f'{delta}={at_one}', *rest])
    return batch


def check_witnesses(docs):
    env = tool_env()
    lines = [s for s in (ROOT/'lean/AdynatosCatalogue.lean').read_text().splitlines() if s.startswith('import ')]
    for key, statement in prepare(docs)[0].items():
        args = ['1']*len(docs[key]['unknowns']) + ['(by decide)']*len(docs[key]['constraints'])
        lines.append(f"example : ¬ ({statement}) := fun h => h {' '.join(args)}")
    with tempfile.TemporaryDirectory() as tmp:
        checked_cmd([tool('lean', env), '--stdin'], tmp, env,
                    input=('\n'.join(lines)+'\n').encode(), stdout=subprocess.PIPE)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('out', type=Path, help='fresh directory for controls and baseline results')
    parser.add_argument('--transfer', action='store_true', help='use the second frozen batch')
    args = parser.parse_args()
    args.out.mkdir()
    original = read(Path(__file__).with_name('transfer100.json' if args.transfer else 'impossible100.json'))
    cases = prepare(original)[0]
    require(len(set(cases.values())) == 100, 'expected 100 distinct targets')
    shifted = controls(original)
    check_witnesses(shifted)
    print('Lean checked 100 witnesses', flush=True)
    write_json(args.out/'controls.json', shifted)
    results = {t: sorted(baseline(cases, t)) for t in ('grind', 'aesop')}
    write_json(args.out/'baselines.json', results)
    print(results)
