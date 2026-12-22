"""Certify a necessary prime obstruction. Never count it as a refutation."""
import argparse
from itertools import product
import json
from pathlib import Path
import re
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import certify
from pure_order import lean_rows, norm, paired_lifts

NS = 'Adynatos.Pure.'
BOUND = 599


def parameter(statement):
    m = re.fullmatch(r'∀ x y z : ℤ, 125\*x\^3\+(\d+)\*y\^3\+(\d+)\*z\^3=2 → False',statement)
    if m:
        a,b = map(int,m.groups())
        if a%5==0 and 4*a==5*b and a//5%9==8:
            return a//5


def generator(q):
    hits = ((max(map(abs,t)),t) for t in product(range(-20,21),repeat=3) if norm(10,*t)==q)
    return min(hits,default=(None,None))[1]


def table_source():
    rows = paired_lifts(2,10,15,BOUND,limit=36)
    if rows is None:
        raise ValueError('Missing norm-prime lift')
    first,second = map(lean_rows,rows)
    return f"""import NormValues
namespace Adynatos.Pure
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def firstRows : Rows := {first}
def secondRows : Rows := {second}
theorem smallPrimes : pairedTable 2 10 left right 15 {BOUND} firstRows secondRows = true := by
  decide +kernel
end Adynatos.Pure
"""


def run(out):
    cases = json.loads((HERE/'cases.json').read_text())
    support = table_source()
    prop = (f'∀ p : ℕ, p.Prime → ¬p ∣ 15 → p ≤ {BOUND} → '
            f'{NS}Compatible 2 10 {NS}left {NS}right p')
    proof = f'intro p hp ex le\n  exact {NS}verifyPairs _ _ {NS}smallPrimes hp ex le'
    claims = {'smallPrimes':('Check.smallPrimes',prop,proof)}
    obligations = {}
    for tag,statement in cases.items():
        q = parameter(statement)
        if q is None or (u := generator(q)) is None:
            continue
        a,b,c = u
        element = f'⟨{a},{b},{c}⟩'
        if (1+(a+b+c)*(b-c))%3 == 0:
            prop = (f'{NS}N (10:ℤ) {element} = {q} ∧ '
                    f'1 + {NS}right {element} = 0')
            tag = tag+'Cancellation'
            claims[tag] = ('Check.'+tag,prop,'decide')
            obligations[tag] = 'Character sum vanishes. No exclusion.'
            continue
        prop = statement.removesuffix('False')+(
            f'∃ p : ℕ, p.Prime ∧ {BOUND} < p ∧ (p:ℤ) ∣ 125*x^3-2 ∧ '
            f'¬ {NS}Compatible 2 10 {NS}left {NS}right p')
        proof = (f'intro x y z eq\n  exact {NS}largePrime (n:={BOUND}) '
                 f'(q:={q}) (u:={element}) {NS}smallPrimes '
                 f'(by decide) (by decide) (by decide) '
                 f'(x:=x) (y:=y) (z:=z) (by convert eq using 1;ring)')
        tag = tag+'ExceptionalPrime'
        claims[tag] = ('Check.'+tag,prop,proof)
        obligations[tag] = f'Prove compatibility for every remaining prime divisor above {BOUND}.'
    # A point of the relaxation that cannot be a point of the projection.
    prop = (f'∃ (x : ℤ) (v : {NS}T ℤ), x%3=2 ∧ v.a%3=2 ∧ v.b%3=0 ∧ v.c%3=0 ∧ '
            f'125*x^3-2 = -71*{NS}N 10 v ∧ '
            f'{NS}left ⟨5*x,-1,0⟩ + {NS}right ({NS}mul 10 ({NS}sc (-1) ⟨-9,0,2⟩) v) = 0 ∧ '
            f'(∀ y z, v ≠ {NS}proj y z)')
    proof = ("""refine ⟨95,⟨-307,81,27⟩,by decide,by decide,by decide,by decide,by decide,by decide,?_⟩
  intro y z hv
  have b := congrArg Adynatos.Pure.T.b hv
  have c := congrArg Adynatos.Pure.T.c hv
  simp only [Adynatos.Pure.proj] at b c
  omega""")
    claims['lostCoordinate'] = ('Check.lostCoordinate',prop,proof)
    libs = {m:ROOT/'lean'/(m+'.lean') for m in ['PureRing','PureLift','PureRule','PairedNorm']}
    libs['NormValues'] = HERE/'NormValues.lean'
    libs['Projection'] = HERE/'Projection.lean'
    inputs = {name:claim[1] for name,claim in claims.items()}
    with TemporaryDirectory() as tmp:
        libs['Support'] = Path(tmp)/'Support.lean'
        libs['Support'].write_text(support)
        return certify(inputs,out,libs,claims,obligations)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',required=True,type=Path)
    audit = run(parser.parse_args().out)
    print(audit['lean'],audit['nanoda'],len(audit['roots']),'auxiliary claims')
