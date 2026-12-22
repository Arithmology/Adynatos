"""Independent checks for the benchmark. No output is passed to the solver."""
import argparse
from itertools import product
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import certify

WEIGHTED = ('equalA','equalB','equalC','primeA','primeB','primeC','casselsGuy')
WITNESSES = {
    'representedEqual':(1,1,1), 'representedPrime':(1,-1,1),
    'representedChart':(1,1,-1), 'representedSum':(5,-2,-1),
    'representedTwist':(3,2,1), 'zeroAllowed':(1,-1,0),
    'representedProduct':(1,1,1),
}


def factors(n):
    n = abs(n)
    if not n:
        raise ValueError('zero coefficient')
    powers = {}
    i = 2
    while i*i<=n:
        while n%i==0:
            powers[i] = powers.get(i,0)+1
            n //= i
        i += 1
    if n>1:
        powers[n] = 1
    return powers


def line(coeff,k,p):
    # At 3 take a step of 3 and remove 9 before lifting.
    step = 3 if p==3 else 1
    q = step**2
    for xyz in product(range(9 if p==3 else p),repeat=3):
        d = sum(a*x**3 for a,x in zip(coeff,xyz))-k
        if d%(p*q):
            continue
        for i,(a,x) in enumerate(zip(coeff,xyz)):
            if (a*x)%p:
                move = [0]*3
                move[i] = step
                terms = [a*step,3*a*x,3*a*x*x//step,d//q]
                return [*xyz,*move,q,*terms,pow(terms[2],-1,p)]
    raise ValueError(f'no simple lift at {p}')


def local(statement):
    match = re.fullmatch(r'∀ x y z : ℤ, (\d+)\*x\^3\+(\d+)\*y\^3([+-]\d+)\*z\^3=(\d+) → False',
                         statement)
    if not match:
        raise ValueError(statement)
    a,b,c,k = map(int,match.groups())
    lhs = statement.split(', ')[1].split('=')[0]
    prop = ('∀ ms : List ℕ, (∀ m ∈ ms, 0<m) → ∃ x y z : ℤ, ∀ m ∈ ms, '
            f'{lhs} ≡ {k} [ZMOD m]')
    powers = factors(3*a*b*c*k)
    primes = list(powers)
    proof = [f'have ok : LocalCubes.Passes {a} {b} ({c}) {k} := by',
             f'  apply LocalCubes.check {primes} {max(powers.values())} (by decide) (by decide)',
             '  intro p mem hp n','  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem',
             '  rcases mem with '+'|'.join('rfl' for _ in primes)]
    for p in primes:
        args = ' '.join(f'({v})' for v in line((a,b,c),k,p))
        proof.append(f'  · exact LocalCubes.line hp n {args} (by intro;ring) (by decide) (by decide)')
    proof += ['intro ms pos','obtain ⟨x,y,z,h⟩ := ok ms pos',
              ('exact ⟨x,y,z,fun m mem => by convert h m mem using 1;ring⟩' if c<0
               else 'exact ⟨x,y,z,h⟩')]
    return prop,'\n  '.join(proof)


def run(out):
    cases = json.loads((HERE/'cases.json').read_text())
    claims = {tag:('Check.'+tag,*local(cases[tag])) for tag in WEIGHTED}
    for tag,xyz in WITNESSES.items():
        args = ' '.join(f'({v})' for v in xyz)
        proof = f'intro deny\n  exact deny {args}'+' (by decide)'*(1+cases[tag].count('≠'))
        claims[tag] = ('Check.'+tag,f'¬ ({cases[tag]})',proof)
    libs = {m:ROOT/'lean'/(m+'.lean') for m in ['CubicImage','LiftDigits','CubicLift']}
    libs.update({m:ROOT/'pilots/three_cubes/verified'/(m+'.lean') for m in ['Links','LocalForms']})
    libs['LocalCubes'] = HERE/'LocalCubes.lean'
    return certify({name:cases[name] for name in claims},out,libs,claims,{})


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',required=True,type=Path)
    audit = run(parser.parse_args().out)
    print(audit['lean'],audit['nanoda'],len(audit['roots']))
