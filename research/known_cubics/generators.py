"""Prove the two independent generator claims and replay the resulting reduction."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import prime_lifts
else:
    import prime_lifts
from leanpipe import certify
from order_units import claim

local = prime_lifts.local
ORDERS = [((1,-3,3),(-2,-1,1)),((0,0,2),(0,0,1))]


def unit_source():
    lines = ['import OrderAdjustment','set_option maxHeartbeats 2600000',
             'set_option maxRecDepth 30000']
    for poly,gen in ORDERS:
        root,prop,proof = claim(poly,gen)
        lines.append(f'theorem {root} : {prop} := by\n  {proof}')
    return '\n'.join(lines)+'\n'


def claims(cases):
    P = local.P
    results = {}
    for poly,gen in ORDERS:
        root,prop,_ = claim(poly,gen)
        results[root] = ('Check.'+root,prop,'exact _root_.'+root)
    results['missingUnit'] = ('Check.missingUnit',
        'let i : ZMod 3 := 1; let j : ZMod 3 := 1; let k : ZMod 3 := 0; '
        'Adynatos.LocalNorm.form 1 (-3) 3 i j k ≠ 0 ∧ j+k ≠ 0','decide +kernel')
    for side,rad,poly in [('Left',2,'0 0 2'),('Right',10,'1 (-3) 3')]:
        prop = (f'∀ (K : Type) [Field K] [NumberField K] (B : Adynatos.LocalNorm.CubicBasis ℚ K {poly}) '
                f'(w : NumberField.RingOfIntegers K), (w:K) = B.basis 1 → {P}Single {rad}')
        results['single'+side] = ('Check.single'+side,prop,
                                  f'intro K _ _ B w\n  exact {P}single{side} B w')
    for tag,statement,q,element,silent in local.parameters(cases):
        if silent:
            results[silent[0]] = silent[1]
            continue
        prop = (local.TOWER+f' {P}Linked E → {local.SIZE} → {P}covered E {local.BOUND} → '+statement)
        proof = f"""intro K L F _ _ _ _ _ _ _ _ E link size covered x y z eq
  exact {P}sufficient E link size covered
    ({P}singleLeft E.baseA E.a E.rootA) ({P}singleRight E.baseW E.w E.rootW)
    (q := {q}) (u := {element}) (by decide) (by decide)
    (by decide) (by simpa only [show (5:ℤ)*{q} = {5*q} by decide,
      show (4:ℤ)*{q} = {4*q} by decide] using eq)"""
        results[tag+'ClassReduction'] = ('Check.'+tag+'ClassReduction',prop,proof)
    return results


def libraries(work):
    libs = prime_lifts.libraries(work)
    libs.update({m:local.ROOT/'lean'/(m+'.lean') for m in
                 ('DiscrBound','FactorCover','RootGenerator','OrderAdjustment')})
    source = Path(work)/'UnitProofs.lean'
    source.write_text(unit_source())
    libs['UnitProofs'] = source
    libs.update({m:local.HERE/(m+'.lean') for m in ('BaseFields','SingleFields')})
    return libs


def run(out):
    cases = json.loads((local.HERE/'cases.json').read_text())
    with TemporaryDirectory() as work:
        libs = libraries(work)
        return certify(dict(cases=cases,orders=ORDERS),out,libs,claims(cases),
                       dict(cubic_refutations=[],remaining=['linked tower','size','covered']))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    run(parser.parse_args().out)
