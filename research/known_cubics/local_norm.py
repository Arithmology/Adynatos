"""Replay local norm tests and conditional ideal projections without closing an open case."""
import argparse
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0,str(ROOT/'engine'))
from cubic_index import claim as index_claim
from leanpipe import certify
from norm_exclusion import claim as exclude
if __package__:
    from .paired import BOUND, generator, parameter
else:
    from paired import BOUND, generator, parameter

PURE = 'Adynatos.Pure.'
P = 'Check.Principal.'
TOWER = f"""∀ (K L F : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Field F] [NumberField F] [Algebra K F] [Algebra L F] (E : {P}Tower K L F),"""
IDEAL = '↥(nonZeroDivisors (Ideal (NumberField.RingOfIntegers F)))'
SIZE = f'NumberField.minkowskiNormBound F < ({BOUND}:ℝ)+1'
BASES = [(0,0,2),(1,-3,3),(0,0,6),(0,-1,1)]
EXAMPLES = {'firstDigit':((0,0,7),2),'secondDigit':((-3,0,3),2)}


def index_source():
    lines = ['import CubicIndex','set_option maxHeartbeats 1800000','set_option maxRecDepth 20000']
    for poly in BASES:
        root,prop,proof = index_claim(poly)
        lines.append(f'theorem {root} : {prop} := by\n  {proof}')
    return '\n'.join(lines)+'\n'


def parameters(cases):
    for tag,statement in cases.items():
        q = parameter(statement)
        if q is None or (u := generator(q)) is None:
            continue
        a,b,c = u
        element = f'⟨{a},{b},{c}⟩'
        if (1+(a+b+c)*(b-c))%3 == 0:
            silent = (tag+'Silent',('Check.'+tag+'Silent',
                f'{PURE}N (10:ℤ) {element} = {q} ∧ 1 + {PURE}right {element} = 0','decide'))
            yield tag,statement,q,element,silent
            continue
        yield tag,statement,q,element,None


def claims(cases):
    result = {tag:exclude(poly,n) for tag,(poly,n) in EXAMPLES.items()}
    for poly in BASES:
        root,prop,_ = index_claim(poly)
        result[root] = ('Check.'+root,prop,'exact _root_.'+root)
    result['orderGuard'] = ('Check.orderGuard','¬ Adynatos.LocalNorm.IndexTest 0 0 10',
        """intro h
  have v := h 3 (by decide) (by decide) 1 1 1 (by decide)
  exact (by decide : ¬ (3:ℤ) ∣ 1) v.1""")
    result['digitGuard'] = ('Check.digitGuard',
        'let n := Adynatos.LocalNorm.form (0:ℤ) 0 3 1 1 0; n = 4 ∧ ¬3 ∣ n ∧ ¬3^2 ∣ n^2-1',
        'decide +kernel')
    result['doublingGuard'] = ('Check.doublingGuard',
        '∃ v : ZMod 2, v ≠ 0 ∧ v + v = 0','exact ⟨1,by decide,by decide⟩')
    result['principal'] = ('Check.principal',TOWER+
        f' ∀ (I : {IDEAL}) (v : ZMod 3), {P}marked E I v → ClassGroup.mk0 I = 1 → v = 0',
        f'intro K L F _ _ _ _ _ _ _ _ E I v\n  exact {P}principal E')
    result['cancellation'] = ('Check.cancellation',TOWER+
        f' ∀ (x y : {PURE}T ℤ) (m : ℕ), NumberField.minkowskiNormBound F < (m:ℝ)+1 → '
        f'{P}covered E m → {P}lifts E x y → {PURE}left x + {PURE}right y = 0',
        f'intro K L F _ _ _ _ _ _ _ _ E x y m\n  exact {P}cancellation E')
    for tag,statement,q,element,silent in parameters(cases):
        if silent:
            result[silent[0]] = silent[1]
            continue
        prop = TOWER+f' {SIZE} → '+statement.removesuffix('False')+(
            f'¬{P}lifts E ⟨5*x,-1,0⟩ ({PURE}mul 10 ({PURE}sc (-1) {element}) ({PURE}proj y z)) '
            f'∨ ¬{P}covered E {BOUND}')
        proof = f"""intro K L F _ _ _ _ _ _ _ _ E size x y z eq
  exact {P}exceptional E (q := {q}) (u := {element}) size (by decide) (by decide)
    (by decide) (by simpa only [show (5:ℤ)*{q} = {5*q} by decide,
      show (4:ℤ)*{q} = {4*q} by decide] using eq)"""
        result[tag+'Conditional'] = ('Check.'+tag+'Conditional',prop,proof)
    return result


def libraries(work):
    libs = {m:ROOT/'lean'/(m+'.lean') for m in (
        'PureRing','PureLift','PureRule','PairedNorm','ClassCoverage','OrderProjection',
        'LocalNorm','NormBasis','NormResidue','NormExclusion','CubicIndex')}
    libs.update({m:HERE/(m+'.lean') for m in ('NormValues','Projection','Principal','Digits','Units')})
    source = Path(work)/'IndexProofs.lean'
    source.write_text(index_source())
    libs['IndexProofs'] = source
    libs['IdealProjection'] = HERE/'IdealProjection.lean'
    libs['IdealApplication'] = HERE/'IdealApplication.lean'
    return libs


def run(out):
    cases = json.loads((HERE/'cases.json').read_text())
    with TemporaryDirectory() as work:
        libs = libraries(work)
        return certify(dict(cases=cases,examples=EXAMPLES,bases=BASES),out,libs,claims(cases),
                       dict(cubic_refutations=[],remaining=['tower','size','covered','lifts']))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    run(parser.parse_args().out)
