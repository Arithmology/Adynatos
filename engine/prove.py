"""Prove a disjunction impossible only when all alternatives have certificates."""
import json
from pathlib import Path
from math import isqrt
import sys
import refine
from forms import close,divisors
from norms import reduction,insist


def evaluate(coefs,t):
    y=0
    for v in reversed(coefs):
        y=y*t+v
    return y


def polynomial(P):
    # A(t)y^2=B(t). A(0)=0 forces t to divide B(0) for t nonzero.
    A,B=P['A'],P['B']
    lo=P['min']
    if not A or not B or not all(type(v)==int for v in A+B+[lo]):
        raise ValueError('bad polynomial input')
    if A==[1]:
        from rays import discover
        return discover(B,lo)
    if A[0] or not B[0] or lo<1 or abs(B[0])>10**12:
        return dict(rule='open')
    values=sorted(d for d in divisors(B[0]) if d>=lo)
    for t in values:
        a,b=evaluate(A,t),evaluate(B,t)
        if a==0:
            if b==0:
                return dict(rule='open')
        elif b%a==0 and b//a>=0 and isqrt(b//a)**2==b//a:
            return dict(rule='open')
    return dict(rule='divisors',values=values)


def power(P):
    a,b,c,n=(P[k] for k in ('a','b','c','n'))
    if not all(type(v)==int for v in [a,b,c,n]) or min(a,c)<1 or n<3 or n%2==0:
        raise ValueError('invalid power equation')
    for m in P.get('moduli',[]):
        if type(m)!=int or m<2:
            raise ValueError('invalid modulus')
        if {(a*y*y+b)%m for y in range(m)}.isdisjoint({c*pow(x,n,m)%m for x in range(m)}):
            return dict(rule='residue',modulus=m)
    if not b or n>11 or max(abs(a*b),a*c)>10**13:
        return dict(rule='open')
    r=reduction(a,b,c,n)
    if r is None:
        return dict(rule='open')
    leaves=[]
    for F,G in r.pop('forms'):
        leaves.append(dict(F=list(F),G=list(G),proof=close(F,G,r['target'],r['trace_mod'])))
    return dict(rule='norm',params=r,leaves=leaves)


def solve(p):
    kind=p['kind']
    if kind=='finite':
        result=refine.solve(p)
        if result['verdict']=='IMPOSSIBLE' and refine.verify(p,result):
            return dict(rule='invariant',closed=result['closed'])
        return dict(rule='open')
    if kind=='any':
        return dict(rule='cover',children=[solve(x) for x in p['cases']])
    if kind=='power':
        return power(p)
    if kind=='polynomial':
        return polynomial(p)
    if kind in ('balance','assignment'):
        import balance
        return balance.search(p) if kind=='balance' else balance.assignment(p)
    if kind=='product':
        from factors import search
        return search(p)
    if kind=='unresolved':
        return dict(rule='open')
    raise ValueError('unrecognized question')


def graph(tree):
    states={'open':dict(depth=-1,split=0)}
    edges=[]
    def visit(t,k,depth):
        r=t['rule']
        states[k]=dict(depth=depth,split=int(r in ('cover','norm')))
        if r=='open':
            edges.append([k,'open'])
        elif r in ('cover','norm'):
            items=t['children'] if r=='cover' else [u['proof'] for u in t['leaves']]
            for i,child in enumerate(items):
                s=k+'.'+str(i)
                edges.append([k,s])
                visit(child,s,depth+1)
        elif r not in ('residue','linear-factor','divisors','content','invariant','ray','spread','balance','assignment'):
            raise ValueError('unknown proof rule')
    visit(tree,'root',0)
    return dict(kind='finite',states=states,start=['root'],goal=['open'],edges=edges)


def run(p):
    result=solve(p)
    g=graph(result)
    proof=refine.solve(g)
    insist(refine.verify(g,proof),'invalid reachability evidence')
    status='IMPOSSIBLE' if proof['verdict']=='IMPOSSIBLE' else 'UNKNOWN'
    return dict(status=status,tree=result,graph={k:v for k,v in proof.items() if k in ('closed','path','verdict')})


if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path)
    parser.add_argument('output',type=Path,help='Result JSON file')
    parser.add_argument('--lean',type=Path,help='Write and verify proofs in a new directory')
    parser.add_argument('--nanoda',action='store_true',help='Require Nanoda replay as well')
    args=parser.parse_args()
    if args.nanoda and not args.lean:
        parser.error('--nanoda requires --lean DIRECTORY')
    problems=json.loads(args.input.read_text())
    if args.lean:
        from leanpipe import export
        out=export(problems,args.lean,args.nanoda)
    else:
        out={}
        for name,p in problems.items():
            out[name]=run(p)
            print(name,out[name]['status'],flush=True)
    args.output.write_text(json.dumps(out,sort_keys=True,indent=1)+'\n')
