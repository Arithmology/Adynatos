"""Derive unrestricted necessary conditions for signed sums of three cubes."""

import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT/'engine'))
from heights import gap_proof, search
from leanpipe import certify, require


def pilot(k):
    return search([0, 0, 0, 1], slope=2, divisor=3, magnitude=k, minimum=205,
                  common=2, growth=4, prior=51)


def claim(k, cert):
    args = ' '.join(f'({key}:={cert[key]})' for key in ('H', 'u', 'v', 'R'))
    step = gap_proof(cert, k).replace('\n', '\n  ')
    proof = (f'apply SignedCubes.globalBound {args} (by decide +kernel) '
             '(by decide +kernel) (by decide +kernel)\n'
             '    _ (by decide) (by decide) (by decide) (by decide) (by decide)\n  ' + step)
    return f'SignedCubes.height_{k}', f'SignedCubes.GlobalBound {k} {cert["C"]}', proof


def submit(ks, out):
    require(ks and all(type(k) is int and 0<k<1000 for k in ks)
            and len(ks)==len(set(ks)), 'expected distinct positive targets below 1000')
    libs = {m:ROOT/'lean'/(m+'.lean') for m in
            ['Reduction', 'Sieve', 'Rules', 'Descent', 'Spread', 'Height']}
    libs.update({m:ROOT/(m+'.lean') for m in ['Cone', 'Product', 'Global']})
    libs['Survival'] = ROOT/'lean/Survival.lean'
    libs.update({m:HERE/'verified'/(m+'.lean') for m in ['Links', 'LocalForms', 'CubesTrial']})
    libs['PriorModular'] = HERE/'verified/Claims.lean'
    libs['Survivors'] = HERE/'Survivors.lean'
    points = json.loads((HERE/'verified/points.json').read_text())
    claims, inputs, goals = {}, {}, {}
    for k in ks:
        key = str(k)
        cert = pilot(k)
        inputs[key] = dict(target=k, certificate=cert)
        goals[key] = dict(status='UNKNOWN', remaining='exclude all exact factorizations or find a solution')
        if cert:
            claims[key] = claim(k, cert)
            goals[key].update(theorem=claims[key][0], bound=cert['C'])
        if key in points:
            tag = f'survivors_{key}'
            claims[tag] = (f'ThreeCubes.{tag}', f'ThreeCubes.Survives {k} {k//3}',
                           f'exact ThreeCubes.survives (by decide) simultaneous_{k}')
            goals[key]['limitation'] = claims[tag][0]
    require(claims, 'no proof found')
    audit = certify(inputs, out, libs, claims, goals)
    print(audit['lean'], audit['nanoda'], audit['declarations'], 'declarations')
    for key, row in goals.items():
        print(key, row['status'], row.get('bound'))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--targets', type=Path, default=ROOT/'targets.json')
    parser.add_argument('--out', type=Path, default=Path('replay_global'))
    args = parser.parse_args()
    submit(json.loads(args.targets.read_text()), args.out)
