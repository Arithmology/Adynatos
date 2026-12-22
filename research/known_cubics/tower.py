"""Prove coverage for every linked tower and retain field existence as a condition."""
import argparse
import json
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import generators, paired
else:
    import generators
    import paired
from leanpipe import certify
from tower_bounds import claim

local = generators.local
FIELDS = [((0,0,2),5),((0,0,2),3),((0,-1,1),-2)]


def claims(cases):
    P = local.P
    results = {}
    for poly,m in FIELDS:
        row = claim(poly,m)
        results[row[0]] = row
    results['size'] = ('Check.towerSize',local.TOWER+f' {P}Linked E → {local.SIZE}',
        f'intro K L F _ _ _ _ _ _ _ _ E\n  exact {P}fieldSize E')
    results['ordinary'] = ('Check.ordinaryClasses',local.TOWER+f"""
    ∀ (I : {local.IDEAL}) {{p r : ℕ}}, p.Prime → 0 < r →
    Ideal.absNorm (I:Ideal (NumberField.RingOfIntegers F)) = p^r →
    p^r ≤ {local.BOUND} → ¬p ∣ 15 → {P}marked E I 0""",
        f'intro K L F _ _ _ _ _ _ _ _ E I p r\n  exact {P}outside E I')
    results['coverage'] = ('Check.classCoverage',
        local.TOWER+f' {P}Linked E → {P}covered E {local.BOUND}',
        f'intro K L F _ _ _ _ _ _ _ _ E link\n  exact {P}coverExcept E ({P}exceptionalCoverage E link)')
    for tag,statement,q,element,silent in local.parameters(cases):
        if silent:
            results[silent[0]] = silent[1]
            continue
        prop = local.TOWER+f' {P}Linked E → '+statement
        proof = f"""intro K L F _ _ _ _ _ _ _ _ E link x y z eq
  exact {P}sufficient E link ({P}fieldSize E link)
    ({P}coverExcept E ({P}exceptionalCoverage E link))
    ({P}singleLeft E.baseA E.a E.rootA) ({P}singleRight E.baseW E.w E.rootW)
    (q := {q}) (u := {element}) (by decide) (by decide)
    (by decide) (by simpa only [show (5:ℤ)*{q} = {5*q} by decide,
      show (4:ℤ)*{q} = {4*q} by decide] using eq)"""
        results[tag+'TowerReduction'] = ('Check.'+tag+'TowerReduction',prop,proof)
    return results


def run(out):
    cases = json.loads((local.HERE/'cases.json').read_text())
    with TemporaryDirectory() as work:
        libs = generators.libraries(work)
        libs.update({m:local.ROOT/'lean'/(m+'.lean') for m in ('IntegralStep','TowerDiscr','Projected','InverseIdeal','CubicWitness')})
        libs['Grid'] = local.HERE/'Grid.lean'
        libs['Small'] = Path(work)/'Small.lean'
        libs['Small'].write_text(paired.table_source())
        libs['Outside'] = local.HERE/'Outside.lean'
        libs['Exceptional'] = local.HERE/'Exceptional.lean'
        return certify(dict(cases=cases,fields=FIELDS),out,libs,claims(cases),
                       dict(cubic_refutations=[],remaining=['linked tower']))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    run(parser.parse_args().out)
