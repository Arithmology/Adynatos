"""Find admissible coprime splits on unbounded progressions and certify the square obstruction."""
import argparse
import json
from math import gcd,lcm
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import certify,require
from local_squares import witness


def choose(K,t,d,s,limit):
    C = t**6+20*K*t**3-8*K**2
    z = (3*s*s+9*t**4)//(4*d)-2*t
    if (z**3+K)%d or not C:
        return None

    def point(i):
        u = z+3*d*i*(s+d*d*i)
        return u,(u**3+K)//d

    def allowed(i,m):
        _,q = point(i)
        return gcd(q*d,gcd(6*C,m))==1 and gcd(q,gcd(d,m))==1

    hit = witness(lambda i:4*point(i)[1]-d*d,3,limit,allowed)
    if not hit:
        return None
    i,w,m = hit
    G = 6*abs(C)*m
    for step in range(64):
        v = i+step*m
        S = s+2*d*d*v
        Z,Q = point(v)
        derivative = 18*G*S*Z**2
        if Z>0 and S>0 and gcd(Q*d,6*C)==1 and gcd(derivative,d)==1:
            return dict(K=K,t=t,d=d,s=S,z=Z,q=Q,w=w,M=m//3,G=G,
                        inv=pow(derivative,-1,d),mu=pow(d,-1,m),limit=limit)


def find(k,limit=256):
    if type(k) is not int or k<=0 or k%9 not in (3,6):
        return None
    K = k if k%9==6 else -k
    M = lcm(*range(1,limit+1))
    # Solve the norm identity and z ≡ t modulo d before lifting the square.
    for t in range(1,81,3):
        d = t**3+K
        if d<2 or d%2==0 or gcd(d,3*t*M)!=1:
            continue
        for a in range(2*d):
            if (3*a*a+9*t**4)%(4*d) or gcd(3*a,d)!=1:
                continue
            z = (3*a*a+9*t**4)//(4*d)-2*t
            j = (t-z)*pow(3*a,-1,d)%d
            row = choose(K,t,d,a+2*d*j,limit)
            if row:
                return row


def claim(k,row):
    ns = 'SignedCubes.SquareFamilies'
    prop = f"{ns}.Result {k} ({row['K']}) {row['M']} {row['limit']}"
    args = ' '.join(f'({a}:={row[a]})' for a in ('d','G','t','s','z','q','w','inv','mu'))
    proof = (f'apply {ns}.finish ({ns}.reduced (by decide +kernel))\n'
             f'    ({ns}.reduced (by decide +kernel)) (by decide) (by decide) (by decide +kernel)\n'
             f'  intro rule\n  apply {ns}.grow {args} rule <;> decide +kernel')
    return f'{ns}.level{k}',prop,proof


def submit(ks,out,limit=256):
    libs = {m:ROOT/'lean'/(m+'.lean') for m in ['NearSquare','LiftDigits','Forced','ForcedPrimes']}
    libs['SquareFamilies'] = Path(__file__).with_name('SquareFamilies.lean')
    rows,claims,goals = {},{},{}
    for k in ks:
        row = find(k,limit)
        require(row,f'no certified progression proposed for {k}')
        rows[str(k)] = row
        claims[str(k)] = claim(k,row)
        goals[str(k)] = dict(status='UNKNOWN',reason='arbitrarily large coprime splits pass the square restriction')
    audit = certify(rows,out,libs,claims,goals)
    print(audit['lean'],audit['nanoda'],audit['declarations'],'declarations')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    args = parser.parse_args()
    submit([*json.loads((ROOT/'targets.json').read_text()),282],args.out)
