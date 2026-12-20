"""Certify a restriction and arbitrarily large excluded coordinates for each level."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import certify, require
import forced


def submit(levels,out):
    libs = {m:ROOT/'lean'/(m+'.lean') for m in ['Forced','ForcedPrimes','FactorWindow']}
    rows,claims,goals = {},{},{}
    for n,k in levels:
        key = f'power_{n}_{k}'
        plan = forced.family(n,k)
        require(plan,f'unsupported level {key}')
        rows[key] = plan
        claims[key] = forced.family_claim(f'Windows.{key}',plan)
        goals[key] = dict(status='UNKNOWN',reason='the family need not cover every coordinate')
    audit = certify(rows,out,libs,claims,goals)
    print(audit['lean'],audit['nanoda'],audit['declarations'],'declarations')


def interval(ks,bound,out):
    require(type(bound) is int and bound>=0,'nonnegative bound required')
    libs = {'DivisorRange':ROOT/'lean/DivisorRange.lean',
            'CubeRange':Path(__file__).with_name('CubeRange.lean')}
    rows,claims,goals = {},{},{}
    for k in ks:
        key = str(k)
        rows[key] = dict(target=k,bound=bound)
        prop = f'∀ x y z : ℤ, |z|≤{bound} → x^3+y^3+z^3={k} → False'
        proof = f'exact SignedCubes.Range.closed (B:={bound}) (k:={k}) (by decide +kernel)'
        claims[key] = f'SignedCubes.interval_{k}',prop,proof
        goals[key] = dict(status='UNKNOWN',reason=f'coordinates above {bound} remain unrestricted')
    audit = certify(rows,out,libs,claims,goals)
    print(audit['lean'],audit['nanoda'],audit['declarations'],'declarations')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--interval',type=int,help='instead cover every third coordinate with |z| at most this bound')
    args = parser.parse_args()
    ks = json.loads((ROOT/'targets.json').read_text())
    if args.interval is None:
        submit([(3,k) for k in ks]+[(5,47),(7,79)],args.out)
    else:
        interval(ks,args.interval,args.out)
