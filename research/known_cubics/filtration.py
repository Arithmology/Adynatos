"""Discover constraints, verify principal ideal cancellation, leave class coverage open."""
import argparse
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from . import characters, local_norm as local
else:
    import characters
    import local_norm as local

from leanpipe import certify
from local_filtration import scan, checks
from norm_characters import discover

FIRST = (2,(-3,0,0),(3,0,0),(0,1,1))
SECOND = (6,(-3,0,0),(3,-1,0),(0,1,0))


def proposed():
    data = scan(FIRST,SECOND,9,36)
    if not data:
        raise ValueError('no local filtration')
    # No prime lifts or original equation enter this search.
    options = list(discover(2,6,9,3,([],[]),local_pairs=data['pairs']))
    for f,g in options:
        for sign in (1,2):
            if (all((sign*v-characters.two(*x))%3==0 for x,v in f.items()) and
                    all((sign*v-characters.six(*x))%3==0 for x,v in g.items())):
                return data,len(options)
    raise ValueError('character pair absent from the local kernel')


def libraries(work,data):
    libs = {m:local.ROOT/'lean'/(m+'.lean') for m in (
        'PureRing','PureLift','PureRule','PairedNorm','ClassCoverage','OrderProjection',
        'LocalNorm','NormBasis','CubicIndex','LocalFiltration','NormPrecision',
        'JointProjection','ShiftNorm','OrderBasis','ResidueMap','CubicRoot',
        'CubicBuild','CubicWitness')}
    index = Path(work)/'IndexProofs.lean'
    index.write_text(local.index_source())
    libs['IndexProofs'] = index
    libs['Surface'] = local.HERE/'Surface.lean'
    path = Path(work)/'FieldChecks.lean'
    path.write_text("""import Surface
namespace Check.Surface
open Adynatos.Pure Adynatos.Pure.ShiftData
local notation "leftChar" => two
local notation "rightChar" => six
set_option maxHeartbeats 0
set_option maxRecDepth 35000
""" + checks(FIRST,SECOND,data) + 'end Check.Surface\n')
    libs['FieldChecks'] = path
    libs.update({m:local.HERE/(m+'.lean') for m in (
        'CharacterLaws','SurfaceUnits','SurfaceLocal','SurfaceFields')})
    return libs


def claims(data):
    n,q,p = data['depth'],data['modulus'],data['prime']
    S = 'Check.Surface.'
    return {
        'full': ('Check.filtration',f"""Adynatos.Pure.ShiftData.clears {S}U {q} {n} ∧
    ∀ i : Fin {n}, 0 < i.val → Adynatos.Pure.ShiftData.passes {S}U {S}V {S}two {S}six {p} i.val""",
            f'exact ⟨{S}nil,{S}test⟩'),
        'controls': ('Check.nontrivialPair',f"""{S}two ({S}U.normFactor 2) = 1 ∧
    {S}six ({S}V.normFactor 2) = 2 ∧
    ¬Adynatos.Pure.ShiftData.passes {S}U {S}V {S}two (fun z => -{S}six z) 3 2 ∧
    ¬{S}U.clears 9 17""",f'exact {S}nontrivial'),
        'principal': ('Check.principalPair',"""∃ (K L F : Type) (_ : Field K) (_ : NumberField K)
    (_ : Field L) (_ : NumberField L) (_ : Field F) (_ : NumberField F)
    (_ : Algebra K F) (_ : Algebra L F) (E : Check.Surface.Tower K L F),
    ∀ (I : ↥(nonZeroDivisors (Ideal (NumberField.RingOfIntegers F)))) (v : ZMod 3),
    Adynatos.Pure.Paired (F:=F) E.a E.b 2 6 3 Check.Surface.two Check.Surface.six I v →
    ClassGroup.mk0 I = 1 → v = 0""","""apply Check.Surface.realize
  intro K L F _ _ _ _ _ _ _ _ E
  exact ⟨K,L,F,_,_,_,_,_,_,_,_,E,Check.Surface.principal E⟩""")
    }


def run(out):
    data,count = proposed()
    with TemporaryDirectory() as work:
        return certify(dict(models=[FIRST,SECOND],filtration=data,characters=count),out,
                       libraries(work,data),claims(data),dict(cubic_refutations=[],
                       remaining=['class coverage','prime compatibility','original equation']))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    run(parser.parse_args().out)
