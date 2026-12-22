"""Generate conservative ideal-class cutoffs from two cubic power bases."""
from class_coverage import cutoff
from cubic_index import discriminant


def bound(poly,m):
    if len(poly)!=3 or any(type(a) is not int for a in (*poly,m)):
        raise ValueError('integer cubic coefficients and radicand required')
    d = (discriminant(*poly)*(-27*m*m))**3
    if d==0:
        return None
    return d, cutoff(9,4,abs(d))


def claim(poly,m):
    result = bound(poly,m)
    if result is None:
        return None
    d,n = result
    basis = 'Adynatos.LocalNorm.CubicBasis'
    abc = ' '.join(f'({a})' for a in poly)
    prop = f"""∀ (K F : Type) [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (A : {basis} ℚ K {abc}) (B : {basis} K F 0 0 (algebraMap ℚ K ({m}))),
    IsIntegral ℤ (A.basis 1) → IsIntegral ℤ (B.basis 1) →
    NumberField.minkowskiNormBound F < ({n}:ℝ)+1"""
    proof = f"""intro K F _ _ _ _ _ A B ha hb
  exact Adynatos.ClassCoverage.productBound A ({m}) B ha hb ({d})
    (by norm_num [Adynatos.LocalNorm.delta]) (by decide +kernel)"""
    tag = '_'.join(str(i).replace('-','m') for i in (*poly,m))
    return 'productBound_'+tag,prop,proof
