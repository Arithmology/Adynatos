"""Certify conditional coverage, without assuming the field data or the ideal witnesses."""
import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'engine'))
from class_coverage import claim, cutoff
from leanpipe import certify

# Degree, complex pairs, upper bound on the absolute discriminant.
FIELDS = {'cube2':(3,1,108), 'cube10':(3,1,300), 'cube6':(3,1,972),
          'pair2_10':(9,4,243000**2), 'pair2_6':(9,4,157464**2)}


def run(output):
    claims = {tag:claim(*data) for tag,data in FIELDS.items()}
    bounds = {tag:cutoff(*data) for tag,data in FIELDS.items()}
    # The second application has a split/inert pair at a repeated prime.
    claims['aboveSeven'] = ('Check.aboveSeven',"""∀ (F L : Type) [Field F] [NumberField F]
    [Field L] [NumberField L] [Algebra L F]
    (B : Adynatos.LocalNorm.CubicBasis ℚ L 0 0 6) (b : NumberField.RingOfIntegers L),
    (b:L) = B.basis 1 → Module.finrank L F = 3 →
    ∀ a : NumberField.RingOfIntegers F, a^3 = 2 →
    ∀ P : ↥(nonZeroDivisors (Ideal (NumberField.RingOfIntegers F))),
    (P:Ideal (NumberField.RingOfIntegers F)).IsPrime →
    (7:NumberField.RingOfIntegers F) ∈ (P:Ideal (NumberField.RingOfIntegers F)) →
    ClassGroup.mk0 P = 1""",
        'intro F L _ _ _ _ _ B b hb rank a ha P hp mem\n  exact Check.Other.seven B b hb rank a ha P hp mem')
    libs = {m:ROOT/'lean'/(m+'.lean') for m in ['ClassCoverage','FrobeniusClass',
            'PureRing','PairedNorm','OrderProjection','LocalNorm','NormBasis','CubicWitness']}
    libs['CasselsSeven'] = Path(__file__).with_name('CasselsSeven.lean')
    return certify(FIELDS,output,libs,claims,{'conditional':True,'prime_norm_cutoffs':bounds,
                                             'cubic_refutations':[]})


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    run(parser.parse_args().out)
