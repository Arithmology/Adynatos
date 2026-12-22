"""Verify the obstruction to separating exact norm images by eventual periods."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
if str(ROOT/'engine') not in sys.path:
    sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import certify


def libraries():
    libs = {m:ROOT/'lean'/(m+'.lean') for m in ['PeriodicSeparation','LiftDigits']}
    libs.update({m:ROOT/'pilots/three_cubes/verified'/(m+'.lean') for m in ['Links','LocalForms']})
    libs.update({m:HERE/(m+'.lean') for m in ['BranchLift','NormBranches']})
    return libs


def claims():
    P = 'Adynatos.Periodic.'
    L = 'Adynatos.LocalForms.'
    A = '(fun N : ℤ => ∃ x : ℤ, N = 125*x^3-2)'
    B = """(fun N : ℤ => ∃ y z : ℤ, y ≡ r [ZMOD (3:ℤ)^h] ∧ z ≡ s [ZMOD (3:ℤ)^h] ∧
          N = -355*y^3-284*z^3)"""
    branch = '∀ (h : ℕ) (r s : ℤ), r%3=2 → s%3=1 → '
    return {
        'criterion':('Check.periodicCriterion',
            f'∀ A B : ℤ → Prop, {P}Collide A B ↔ ¬{P}Separated A B',
            'exact '+P+'criterion'),
        'branch':('Check.branchLift',f"""
    ∀ {{F : ℤ → ℤ → ℤ → ℤ}} {{r : ℕ}}, {L}Respects F → {L}Homogeneous F r →
    ∀ {{k x y z a b : ℤ}} {{d : ℕ}}, 0 < d → F x y z = k * (d:ℤ)^r →
      (∀ n : ℕ, ∃ t : ℤ, F t a b ≡ k [ZMOD (d:ℤ)^n]) →
      ∀ m : ℕ, 0 < m → ∀ (h : ℕ) (H : ℤ),
      ∃ t u v : ℤ, H < t ∧ H < u ∧ H < v ∧
        u ≡ a [ZMOD (d:ℤ)^h] ∧ v ≡ b [ZMOD (d:ℤ)^h] ∧ F t u v ≡ k [ZMOD (m:ℤ)]""",
            'exact @'+L+'branch'),
        'overlap':('Check.normOverlap',branch+f'{P}Collide {A} {B}',
            'exact Check.Branches.overlap'),
        'limit':('Check.normPeriodLimit',branch+f'¬{P}Separated {A} {B}',
            'exact Check.Branches.obstruction')
    }


def run(out):
    return certify(dict(first=[125,-2],second=[-355,-284],denominator=3),out,libraries(),
                   claims(),dict(method_limit=['primeC'],cubic_refutations=[]))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    run(parser.parse_args().out)
