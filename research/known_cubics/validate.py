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
RATIONAL = {
    'equalA':(-7,29,13,32), 'equalB':(-19,77,9,64), 'equalC':(-35,13,-49,34),
    'primeA':(-3,-5,10,30), 'primeB':(3,-5,10,45), 'primeC':(1,-1,1,3),
}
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


def local_libraries():
    libs = {m:ROOT/'lean'/(m+'.lean') for m in ['CubicImage','LiftDigits','CubicLift']}
    libs.update({m:ROOT/'pilots/three_cubes/verified'/(m+'.lean') for m in ['Links','LocalForms']})
    libs['LocalCubes'] = HERE/'LocalCubes.lean'
    return libs


def holdout(out):
    """Check all twelve coefficient changes independently of discovery."""
    cases = json.loads((HERE/'holdout.json').read_text())
    claims = {}
    for i in range(12):
        tag = f'blind{i}'
        row = re.fullmatch(r'∀ u v w : ℤ, (\d+)\*w\^3 \+ (\d+)\*u\^3 = (\d+) - (\d+)\*v\^3 → False',
                           cases[tag])
        if not row:
            raise ValueError(cases[tag])
        a,b,k,c = row.groups()
        # Canonical variable order (w,u,v). Move the third term to the left.
        claims[tag] = ('Check.'+tag,*local(f'∀ x y z : ℤ, {a}*x^3+{b}*y^3+{c}*z^3={k} → False'))
    for tag,xyz in {'known':'(-1) 1 0','zero':'0 0 0'}.items():
        claims[tag] = ('Check.'+tag,f'¬ ({cases[tag]})',f'intro deny\n  exact deny {xyz} (by decide)')
    return certify({name:cases[name] for name in claims},out,local_libraries(),claims,{})


def run(out):
    cases = json.loads((HERE/'cases.json').read_text())
    claims = {tag:('Check.'+tag,*local(cases[tag])) for tag in WEIGHTED}
    for tag,xyz in WITNESSES.items():
        args = ' '.join(f'({v})' for v in xyz)
        proof = f'intro deny\n  exact deny {args}'+' (by decide)'*(1+cases[tag].count('≠'))
        claims[tag] = ('Check.'+tag,f'¬ ({cases[tag]})',proof)
    for tag,xyzd in RATIONAL.items():
        name = tag+'Rational'
        eq = cases[tag].split(', ')[1].split(' →')[0]
        prop = f'∃ x y z d : ℤ, 0 < d ∧ {eq}*d^3'
        proof = 'exact ⟨'+','.join(map(str,xyzd))+',by decide⟩'
        cases[name] = prop
        claims[name] = ('Check.'+name,prop,proof)
    # Definition 8.1 and the congruence hypotheses of Corollary 8.10.
    # This checks arithmetic only. The point has second coordinate -3, not -1.
    prop = ('Nat.Prime 71 ∧ 71%9=8 ∧ (71:ℕ)≠2 ∧ (71:ℕ)≠5 ∧ '
            '∃ a b c d : ℤ, a^3+2*b^3+5*71*c^3+4*71*d^3=0 ∧ '
            'd=1 ∧ a%5=0 ∧ b%5≠0 ∧ b%3=0')
    proof = ('exact ⟨by decide +kernel,by decide,by decide,by decide,'
             '5,-3,-1,1,by decide⟩')
    cases['projective71'] = prop
    claims['projective71'] = ('Check.projective71',prop,proof)
    # Algebraic premise used at 3 in Proposition 8.8. No local symbol is evaluated.
    prop = ('∀ (K : Type) [Field K] [CharZero K] (q : ℕ), ¬ 5 ∣ q → '
            '∀ (r : K →+* K) (ω b ε : K), ω^2 + ω + 1 = 0 → r ω = ω → '
            'r b = ω^2 * b → ∀ x y z : ℚ, ε = OrbitNorm.eval x y z b → '
            'ε * r ε * r (r ε) = -(5 * (q : K)) → r ε ≠ ε')
    proof = ('intro K _ _ q hq r ω b ε hw fix move x y z repr prod\n  '
             'exact OrbitNorm.moved 5 q (by decide) hq r ω b ε hw fix move x y z repr '
             '(by simpa using prod)')
    cases['orbit'] = prop
    claims['orbit'] = ('Check.orbit',prop,proof)
    # Finite input to the local-symbol formula and totals in thirds.
    prop = ('OrbitNorm.row 17 3 (-1) 0 0 2 = true ∧ '
            'OrbitNorm.row 53 (-3) 2 0 0 2 = true ∧ '
            'OrbitNorm.row 71 (-9) 0 2 1 0 = true')
    cases['digits'] = prop
    claims['digits'] = ('Check.digits',prop,'decide +kernel')
    libs = local_libraries()
    libs['OrbitNorm'] = HERE/'OrbitNorm.lean'
    return certify({name:cases[name] for name in claims},out,libs,claims,{})


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',required=True,type=Path)
    parser.add_argument('--holdout',action='store_true')
    args = parser.parse_args()
    audit = (holdout if args.holdout else run)(args.out)
    print(audit['lean'],audit['nanoda'],len(audit['roots']))
