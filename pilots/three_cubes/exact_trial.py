"""Partition all exact signed solutions and check a centered band of remainders."""
import argparse
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/'engine'))
import exact_partition as partition
from leanpipe import certify,require


def equation(k):
    return {'sss':1,'aab':-3,'abb':-3,'abs':-6,'':-k}


def claim(k,radius):
    ns = 'SignedCubes.ExactTrial'
    plans,lines = {},[]
    for name,K in [('pos',k),('neg',-k)]:
        poly = equation(K)
        cert = partition.plan(poly,30,radius)
        require(cert and cert['shear']==0 and cert['limit']==3 and cert['radius']==radius,
                f'no matching exclusion for {K}')
        plans[name] = cert
        prop,proof = partition.emit(poly,cert)
        lines += [f'have {name} : {ns}.Step ({K}) {radius} := by',
                  f'  have cut : {prop} := by','    '+proof.replace('\n','\n    '),
                  '  intro s b a hs ha hab eq',
                  f'  exact {ns}.branch (by omega) (by decide)',
                  '    (cut s b a hs ha hab (by linear_combination eq))']
    lines.append(f'exact {ns}.result (by decide +kernel) (by decide +kernel) pos neg')
    return plans,(f'{ns}.partition_{k}',f'{ns}.Result {k} {radius}','\n  '.join(lines))


def submit(ks,out,radius=32):
    libs = {m:ROOT/'lean'/(m+'.lean') for m in
            ['Reduction','Sieve','Rules','Descent','Spread','ExactPartition']}
    libs.update(Cone=ROOT/'Cone.lean',Product=ROOT/'Product.lean',ExactTrial=HERE/'ExactTrial.lean')
    inputs,claims,goals = {},{},{}
    for k in ks:
        key = str(k)
        inputs[key],claims[key] = claim(k,radius)
        goals[key] = dict(status='UNKNOWN',remaining=f'exclude |r| > {radius} or find a solution')
    ns = 'SignedCubes.ExactTrial'
    claims['projection'] = (f'{ns}.unbounded',f'∀ k : ℤ, 0<k → ∀ R : ℤ, {ns}.Projection k R',
                            f'exact {ns}.projection')
    audit = certify(inputs,out,libs,claims,goals)
    print(audit['lean'],audit['nanoda'],audit['declarations'],'declarations')
    for k in goals:
        print(k,'all quotients covered, excluded |r| <=',radius,'UNKNOWN')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    parser.add_argument('--radius',type=int,default=32)
    args = parser.parse_args()
    submit(json.loads((ROOT/'targets.json').read_text()),args.out,args.radius)
