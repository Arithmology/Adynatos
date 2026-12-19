"""Run exact additive reductions, the modular search and the global divisor test."""
import argparse
import json
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'engine'))
from balance import support
from check import check
from leanpipe import certify,require
from prove import run


def modular_problem(l,n):
    return dict(kind='balance',offset=l,product=n,moduli=list(range(2,257)))


def scan(p):
    result=run(p)
    tree=result['tree']
    if result['status']=='IMPOSSIBLE':
        require(check(p,tree,{}),'invalid exclusion')
        return dict(status='IMPOSSIBLE',modulus=tree['modulus'])
    require([z[0] for z in tree['samples']]==p['moduli'],'incomplete modular scan')
    for m,t,a,b in tree['samples']:
        l,n=(sum(c*t**d for d,c in enumerate(poly)) for poly in (p['offset'],p['product']))
        require((a*b*(a+b+l)-n)%m==0,'bad residue witness')
    return dict(status='UNKNOWN',samples=tree['samples'])


def filters(p):
    rows={}
    for m in (2,5,7,9,27):
        keep=support(p,m)
        if len(keep)==m:
            continue
        if any(m%d==0 and set(keep)=={i for i in range(m) if i%d in old}
               for d,old in rows.items()):
            continue
        for d in list(rows):
            if m%d==0 and all(i%d in rows[d] for i in keep):
                del rows[d]
        rows[m]=keep
    return rows


def theorem(k,base,part,full,sub):
    n=k//3
    statements=[f'SignedCubes.AdditiveResult {k} {n}']
    proofs=['res']
    guards={}
    for p,result,tag in [(base,full,'base'),(part,sub,'slice')]:
        if result['status']=='IMPOSSIBLE':
            m=result['modulus']
            guard=f'(Adynatos.balanceRule (m:={m}) (by decide) (by decide +kernel))'
            if tag=='slice':
                statements.append(f'(∀ x y z j : ℤ, x^3+y^3+z^3={k} → x+y+z ≠ {k}*(2*j)^2)')
                proofs.append(f'SignedCubes.noSlice res {guard}')
            else:
                statements.append(f'(¬ SignedCubes.HasSolution {k})')
                proofs.append(f'(by intro sol; obtain ⟨t,a,b,h⟩ := res.1.1.mp sol; '
                              f'exact Adynatos.balanceRule (L:=[0,6]) (N:=[-{n},0,0,9]) '
                              f'(m:={m}) (by decide) (by decide +kernel) t a b h)')
            guards[tag]=dict(excluded_modulo=m)
            continue
        guards[tag]=filters(p)
        for m,keep in guards[tag].items():
            if tag=='base':
                statements.append(f'(∀ x y z : ℤ, x^3+y^3+z^3={k} → ((x+y+z)/3)%{m} ∈ ({keep} : List ℤ))')
                method=f'SignedCubes.baseFilter (k:={k}) (n:={n}) (by decide)'
            else:
                statements.append(f'(∀ x y z j : ℤ, x^3+y^3+z^3={k} → x+y+z={k}*(2*j)^2 → j%{m} ∈ ({keep} : List ℤ))')
                method='SignedCubes.sliceFilter res'
            proofs.append(method+f' (m:={m}) (keep:={keep}) (by decide) (by decide +kernel)')
    setup=f'have res : SignedCubes.AdditiveResult {k} {n} := SignedCubes.additive (by decide) '+(
          '(by decide +kernel) '*4)
    code=setup.rstrip()+'\n  exact ⟨'+',\n    '.join(proofs)+'⟩'
    return ('SignedCubes.additive_'+str(k),' ∧\n    '.join(statements),code),guards


def submit(ks,out):
    require(ks and all(type(k)==int and 0<k<1000 and k%3==0 for k in ks)
            and len(ks)==len(set(ks)),'expected distinct positive multiples of 3 below 1000')
    libs={m:ROOT/'lean'/(m+'.lean') for m in
          ['Reduction','Sieve','Rules','Descent','Spread','Gap','Allocation','Pin','Balance']}
    libs.update({m:ROOT/(m+'.lean') for m in ['Cone','Product','Joint','Exact','Distance']})
    claims,goals,inputs={},{},{}
    for k in ks:
        key=str(k)
        n=k//3
        base=modular_problem([0,6],[-n,0,0,9])
        part=modular_problem([0,0,8*k],[-n,0,0,0,0,0,64*n*k*k])
        full,sub=scan(base),scan(part)
        claims[key],guards=theorem(k,base,part,full,sub)
        inputs[key]=dict(target=k,base=base,slice=part,full_test=full,slice_test=sub)
        goals[key]=dict(status=full['status'],slice_status=sub['status'],theorem=claims[key][0],
            slice='x+y+z = k*(2*j)^2',filters=guards,
            remaining='all admissible signed totals and factorizations outside the proved exclusions'
                if full['status']=='UNKNOWN' else None)
    audit=certify(inputs,out,libs,claims,goals)
    print(audit['lean'],audit['nanoda'],audit['declarations'],'declarations')
    for key,v in goals.items():
        print(key,'full',v['status'],'slice',v['slice_status'])


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--targets',type=Path,default=ROOT/'targets.json')
    parser.add_argument('--out',type=Path,default=Path('replay_additive'))
    args=parser.parse_args()
    submit(json.loads(args.targets.read_text()),args.out)
