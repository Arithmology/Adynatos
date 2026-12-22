"""Audit one-place repair without importing any Brauer-group assertion."""
import argparse
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
if str(ROOT/'engine') not in sys.path:
    sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import certify


def claims():
    L = 'Adynatos.LocalPatch.'
    P = 'Check.Patch.'
    return {
        'replace':('Check.localRepair',f"""
    ∀ {{I : Type}} {{X : I → Type}} (P : ∀ i, X i) (integral : ∀ i, X i → Prop) (bad : I → Prop),
      (∀ i, ¬bad i → integral i (P i)) → (∀ i, bad i → ∃ q, integral i q) →
      ∃ Q, {L}Repair P integral bad Q""",'exact @'+L+'patch'),
        'preserve':('Check.localPreservation',f"""
    ∀ {{I : Type}} {{X : I → Type}} (P : ∀ i, X i) (integral : ∀ i, X i → Prop) (bad : I → Prop)
      (Q : ∀ i, X i), {L}Repair P integral bad Q → ∀ {{Y : Type}} (read : ∀ i, X i → Y),
      (∀ i, bad i → ∀ u v, read i u = read i v) →
      (fun i => read i (Q i)) = (fun i => read i (P i))""",'exact @'+L+'preserves'),
        'chart':('Check.chartEquivalence',f"""∀ (K : Type) [Field K] [CharZero K],
    Nonempty ({P}Chart K 125 ≃ {P}Chart K 1)""",f'intro K _ _\n  exact ⟨{P}scale K⟩'),
        'rational':('Check.rationalBase',
            '125*(1/3:ℚ)^3+355*(-(1/3:ℚ))^3+284*(1/3:ℚ)^3 = 2',
            'exact '+P+'rational'),
        'root':('Check.localCube','∃ t : ℤ_[3], t^3 = 73','exact '+P+'cube'),
        'repair':('Check.integralFamily',
            f'∃ Q, {L}Repair {P}base {P}integral {P}bad Q','exact '+P+'repair'),
        'values':('Check.allValues',f"""
    ∃ Q : ∀ p, {P}Point p, (∀ p, {P}integral p (Q p)) ∧ ∀ (Y : Type) (read : ∀ p, {P}Point p → Y),
      (∀ p, {P}bad p → ∀ u v, read p u = read p v) →
      (fun p => read p (Q p)) = (fun p => read p ({P}base p))""",'exact '+P+'sameValues')
    }


def run(out):
    libs = {'LocalPatch':ROOT/'lean'/'LocalPatch.lean','IntegralPatch':HERE/'IntegralPatch.lean'}
    return certify(dict(rational_numerators=[1,-1,1],denominator=3,changed=[3]),out,libs,
                   claims(),dict(method_limit=['primeC'],cubic_refutations=[],
                   external=['Brauer functoriality and constancy','global reciprocity']))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    run(parser.parse_args().out)
