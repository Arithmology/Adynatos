"""Generate and check the complementary quantifier for the same finite filters."""
import argparse
import json
from math import gcd,prod
from pathlib import Path

from replay import ROOT,HERE,certify

# Pairwise coprime components of 3M, including the extra precision at 3.
PARTS = (2,81,5,7,11,13,19)
M = prod(PARTS)//3


def crt(values):
    n = 3*M
    return sum((n//p)*pow(n//p,-1,p)*x for p,x in zip(PARTS,values))%n


def seed(k):
    for d in range(1,100):
        if gcd(d,3*M)!=1:
            continue
        residues = []
        for p in PARTS:
            pair = next(((x,z) for x in range(p) for z in range(p)
                         if gcd(d+x,p)==1 and (x**3+(-d-x)**3+z**3-k)%p==0),None)
            if pair is None:
                break
            residues.append(pair)
        else:
            x,t = map(crt,zip(*residues))
            u = next((t+j*3*M for j in range(d) if (k-(t+j*3*M)**3)%d==0),None)
            if u is not None:
                return d,x,-d-x,u
    raise ValueError(f'No survivor seed found for {k}')


def submit(targets,out):
    inputs,claims,goals = {},{},{}
    for k in [*targets,3,6]:
        d,x,y,u = seed(k)
        iv = pow(y*y,-1,M)
        inputs[str(k)] = dict(k=k,M=M,d=d,x=x,y=y,u=u,inverse=iv)
        claims[str(k)] = (f'Checked.surviving{k}',f'Adynatos.Offset.Remaining {k} {M} {d}',
            f'apply Adynatos.Offset.remaining {x} ({y}) {u} {iv}\n  all_goals decide +kernel')
        if k in targets:
            goals[str(k)] = dict(status='UNKNOWN',reason='Passing the finite tests supplies no integer pair')
    libs = {m:ROOT/'lean'/(m+'.lean') for m in ('Forced','ForcedPrimes','FactorWindow','BinaryLocal')}
    pilot = ROOT/'pilots/three_cubes/verified'
    libs.update(Coherent=HERE.parent/'godel/Coherent.lean',Offset=HERE/'Offset.lean',
                Links=pilot/'Links.lean',LocalForms=pilot/'LocalForms.lean',Joint=HERE/'Joint.lean',
                Surviving=HERE/'Surviving.lean')
    return certify(inputs,out,libs,claims,goals)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',required=True,type=Path)
    args = parser.parse_args()
    audit = submit(json.loads((ROOT/'targets.json').read_text()),args.out)
    print(audit['lean'],audit['nanoda'],len(audit['roots']),'roots,',audit['declarations'],'declarations')
