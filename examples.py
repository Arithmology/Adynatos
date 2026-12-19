"""Find and formally exclude totals which survive the modular and cofactor tests."""
from pathlib import Path
import argparse
import json
import sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'engine'))
from balance import witness
from check import check, factor
from prove import run
from leanpipe import certify


def candidate(k,s):
    if s**3<=9*k or s%3 or k%3:
        return
    N=(s**3-k)//3
    fac=factor(N)
    if any((N//(p**e))<=2 or 51*(N//(p**e))**2<=s for p,e in fac.items()):
        return
    p=max(fac)
    if p<=2*s:
        return
    task=dict(kind='assignment',offset=2*s,divisor=p,quotient=N//p)
    r=run(task)
    if r['status']!='IMPOSSIBLE' or not r['tree']['limit'] or not check(task,r['tree'],{}):
        return
    base=dict(offset=[0,6],product=[-k//3,0,0,9])
    local=[]
    for m in range(2,257):
        pair=witness(base,m,s//3)
        if pair is None:
            return
        local.append([m,*pair])
    return dict(target=k,total=s,N=N,prime=p,M=N//p,limit=r['tree']['limit'],
                modular_witnesses=local)


def submit(ks,previous,out):
    inputs,claims,rows={},{},{}
    for k in ks:
        streams=[('general',(3*t for t in range(69,2049)))]
        if previous[str(k)]['slice_status']=='UNKNOWN':
            streams.append(('previous_family',(k*(2*j)**2 for j in range(1,21))))
        for tag,totals in streams:
            for s in totals:
                result=candidate(k,s)
                if result:
                    break
            else:
                raise ValueError(f'No example found for {k} in {tag}')
            key=f'{k}_{s}'
            name='SignedCubes.total_'+key
            p,m,h=(result[k] for k in ('prime','M','limit'))
            inputs[key]=result
            prop=f'∀ x y z : ℤ, x^3+y^3+z^3={k} → x+y+z≠{s}'
            proof=(f'exact Adynatos.excludeTotal (p:={p}) (M:={m}) (H:={h}) '
                   '(by decide +kernel) (by decide +kernel) '
                   '(Adynatos.smallPrime (by decide) (by decide +kernel)) (by decide +kernel)')
            claims[key]=(name,prop,proof)
            rows[key]=dict(target=k,total=s,scope=tag,excluded_total=name,full_target='UNKNOWN')
    libs={x:ROOT/'lean'/(x+'.lean') for x in ('Reduction','Sieve','Rules','Allocation')}
    libs['Fixed']=ROOT/'Fixed.lean'
    info=certify(inputs,out,libs,claims,rows)
    print(info['lean'],info['nanoda'],info['declarations'],'declarations')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,default=Path('replay_examples'))
    parser.add_argument('--evidence',type=Path,default=ROOT/'evidence')
    args=parser.parse_args()
    prior=json.loads((args.evidence/'obligations.json').read_text())
    submit(list(map(int,prior)),prior,args.out)
