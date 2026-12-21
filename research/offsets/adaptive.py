"""Certify coherent sums at every prime of the residual and find where they fail."""
import argparse
import json
from math import gcd, isqrt, lcm, prod
from pathlib import Path
import sys

from replay import ROOT, HERE, certify
from leanpipe import require

PILOT = ROOT/'pilots/three_cubes'
sys.path.insert(0,str(PILOT))
from square_families import find, family


def search(k,limit):
    # V need only contain each prime once. The proof checks L divides V^e.
    V = prod(p for p in range(2,limit+1) if all(p%d for d in range(2,isqrt(p)+1)))
    row = find(k,limit,precision=4*V)
    require(row,f'No progression with sufficient lifting precision for {k}')
    g = gcd(row['w'],row['M'])
    h = row['w']//g
    require(row['M']%(4*g*g*V)==0 and gcd(h,V)==1,'Singular lift')
    return dict(row,V=V,g=g,h=h,u=pow(h,-1,V),e=limit.bit_length())


def claim(k,row):
    _,proof,grow = family(row)
    L = row['M']
    prop = f'Adynatos.Offset.Adaptive {k} {L}'
    args = ' '.join(f'({a}:={row[a]})' for a in ('K','V','g','h','u','e'))
    proof += (f'  apply Adynatos.Offset.adaptive {args} (M:={L}) '
              '(by decide) (by decide) (by decide) (by decide +kernel) '
              '(by decide +kernel) (by decide +kernel)\n'
              f'  change SignedCubes.SquareFamilies.FamiliesAt ({row["K"]}) {L} {row["w"]}\n'
              f'  {grow}')
    return f'Checked.adaptive{k}',prop,proof


def submit(targets,out,limit=343):
    inputs,claims,goals = {},{},{}
    for k in [*targets,282]:
        row = search(k,limit)
        inputs[str(k)] = row
        claims[str(k)] = claim(k,row)
        if k in targets:
            goals[str(k)] = dict(status='UNKNOWN',reason='Other sums and coordinates are unrestricted')
    L = lcm(*range(1,limit+1))
    require(all(r['M']==L for r in inputs.values()),'Inconsistent coverage modulus')
    clauses = f'∀ m : ℕ, 0<m → m≤{limit} → m ∣ {L}'
    proof = (f'have all : (List.range {limit}).all (fun i => decide (i+1 ∣ {L}))=true := '
             'by decide +kernel\n  intro m pm cap\n'
             '  have r := List.all_eq_true.mp all (m-1) (List.mem_range.mpr (by omega))\n'
             '  rw [Nat.sub_add_cancel pm] at r\n  exact of_decide_eq_true r')
    claims['coverage'] = ('Checked.coverage',clauses,proof)
    claims['square'] = ('Checked.square',
        '∀ n : ℕ, (∃ y : ℤ, y^2=n) ↔ ∃ y : ℤ, y^2 ≡ (n:ℤ) [ZMOD (n:ℤ)^2]',
        'exact Adynatos.squareOneModulus')
    claims['criterion'] = ('Checked.criterion',
        '∀ k : ℤ, (∀ z x y : ℤ, x^3+y^3+z^3≠k) ↔ '
        '∀ z s q : ℤ, ∀ T : ℕ, k-z^3=s*q → 4*q-s^2=3*T → '
        '∃ p e : ℕ, p.Prime ∧ p ∣ T ∧ p^e ∣ T^2 ∧ '
        '∀ w : ℤ, ¬ w^2 ≡ (T:ℤ) [ZMOD (p:ℤ)^e]',
        "intro k\n  apply forall_congr'\n  intro z\n  rw [←Adynatos.binaryCubeObstruction]\n"
        "  apply forall_congr'\n  intro x\n  apply forall_congr'\n  intro y\n  omega")
    claims['control'] = ('Checked.control282','(-5:ℤ)^3+4^3+7^3=282','decide')
    claims['small'] = ('Checked.small',
        'Adynatos.Offset.Tower (114-(-937)^3) 1 (232792560*822657067) ∧ '
        '(∀ x y : ℤ, x^3+y^3+(-937)^3≠114)',
        '''constructor
  · apply Adynatos.Offset.tower (s:=1) (q:=822657067) (V:=7979518526209230)
      (e:=4) (by decide +kernel) (by decide) (by decide) (by decide)
    exact Adynatos.Offset.squareTower (g:=3) (h:=7016376291596401)
      (u:=4566071396327851) (by decide) (by decide +kernel) (by decide +kernel)
  intro x y he
  exact Adynatos.Offset.unitObstruction (N:=822657067) (T:=1096876089)
    (B:=1488) (p:=71) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (by decide) x y (by omega)''')
    libs = {m:ROOT/'lean'/(m+'.lean') for m in
            ('Forced','ForcedPrimes','FactorWindow','BinaryLocal','NearSquare','LiftDigits','PowerGap','SquareSupport')}
    libs.update(Coherent=HERE.parent/'godel/Coherent.lean',Offset=HERE/'Offset.lean',
                Links=PILOT/'verified/Links.lean',LocalForms=PILOT/'verified/LocalForms.lean',
                SquareFamilies=PILOT/'SquareFamilies.lean',Outside=HERE/'Outside.lean',
                Residual=HERE/'Residual.lean',Adaptive=HERE/'Adaptive.lean')
    return certify(inputs,out,libs,claims,goals)


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',required=True,type=Path)
    args = parser.parse_args()
    audit = submit(json.loads((ROOT/'targets.json').read_text()),args.out)
    print(audit['lean'],audit['nanoda'],len(audit['roots']),'roots,',audit['declarations'],'declarations')
