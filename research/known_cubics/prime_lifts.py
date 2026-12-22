"""Check common-prime lifting and isolate the independent generator obligations."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import local_norm as local
else:
    import local_norm as local
from leanpipe import certify
from prime_transfer import claim

PAIRS = [(2,10),(2,6),(-2,-14)]


def claims(cases):
    results = {}
    for pair in PAIRS:
        row = claim(*pair)
        results[row[0]] = row
    results['ramified'] = ('Check.ramified',
        'let a : ZMod 2 := 0; a^3 = 2 ∧ a*0 = a*1 ∧ (1:ZMod 2)^3 = 5 ∧ (0:ZMod 2)^3 ≠ 5',
        'decide +kernel')
    results['extraRoot'] = ('Check.extraRoot',
        'let f := fun x : ZMod 2 => x*(x-1); f 0 = 0 ∧ f 1 = 0 ∧ (2*1-1:ZMod 2) ≠ 0 ∧ (1:ZMod 2) ≠ 0',
        'decide +kernel')
    P = local.P
    for tag,statement,q,element,silent in local.parameters(cases):
        if silent:
            results[silent[0]] = silent[1]
            continue
        prop = (local.TOWER+f' {P}Linked E → {local.SIZE} → {P}covered E {local.BOUND} → '
                f'{P}Single 2 → {P}Single 10 → '+statement)
        proof = f"""intro K L F _ _ _ _ _ _ _ _ E link size covered first second x y z eq
  exact {P}sufficient E link size covered first second (q := {q}) (u := {element})
    (by decide) (by decide)
    (by decide) (by simpa only [show (5:ℤ)*{q} = {5*q} by decide,
      show (4:ℤ)*{q} = {4*q} by decide] using eq)"""
        results[tag+'Reduction'] = ('Check.'+tag+'Reduction',prop,proof)
    return results


def libraries(work):
    libs = local.libraries(work)
    libs.update({m:local.ROOT/'lean'/(m+'.lean') for m in
                 ('ResidueMap','CubicRoot','PrimeTransfer')})
    libs['Joint'] = local.HERE/'Joint.lean'
    libs['JointApplication'] = local.HERE/'JointApplication.lean'
    return libs


def run(out):
    cases = json.loads((local.HERE/'cases.json').read_text())
    with TemporaryDirectory() as work:
        libs = libraries(work)
        return certify(dict(cases=cases,pairs=PAIRS),out,libs,claims(cases),
                       dict(cubic_refutations=[],remaining=['linked tower','size','covered',
                                                             'Single 2','Single 10']))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    run(parser.parse_args().out)
