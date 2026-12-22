"""Exhaust the fixed offsets on the discovered signed branches."""
import argparse
import json
from pathlib import Path
from textwrap import indent

from trial import HERE, ROOT, certify, reductions
import fixed_offset


def one(q,s,r):
    k = -r[0]
    prop = (f'∀ h u : ℤ, 0<u → Adynatos.Coupled.Joint (3*u) (2*h+u) (h^3-({k})) → '
            '∀ n : ℤ, 6≤|h-3*u*n^2|')
    proofs = ['apply Offsets.separate (by decide)']
    record = {}
    for t in (-3,0,3):
        cert = fixed_offset.plan(q,s,r,t)
        if not cert or cert['step']!=3:
            raise ValueError(f'open offset {t} for {k}')
        statement,proof = fixed_offset.emit(q,s,r,t,cert)
        proofs += [f'· have complete : {statement} := by',indent(proof,'    '),
                   '  intro u n hu joint','  apply complete u n hu','  convert joint using 1 <;> ring']
        record[str(t)] = cert
    return prop,'\n'.join(proofs),record


def submit(targets,out):
    inputs,claims = {},{}
    for k in targets:
        f = reductions.plan({'aaa':1,'bbb':1,'ccc':1,'':-k})['frame']
        if (f['scale'],f['total'],f['rhs'])!=(3,[0,2],[-k,0,0,1]):
            raise ValueError('incompatible frame')
        for side,j in (('pos',k),('neg',-k)):
            name = f'offset{side}{k}'
            statement,proof,inputs[name] = one(f['scale'],f['total'],[-j,*f['rhs'][1:]])
            claims[name] = ('Checked.'+name,statement,proof.replace('\n','\n  '))
    libs = {m:ROOT/'lean'/(m+'.lean') for m in ['Integrality','Coupled','FixedOffset']}
    libs['Offsets'] = HERE/'Offsets.lean'
    return certify(inputs,out,libs,claims,{})


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',required=True,type=Path)
    args = parser.parse_args()
    audit = submit(json.loads((ROOT/'targets.json').read_text()),args.out)
    print(audit['lean'],audit['nanoda'],len(audit['roots']))
