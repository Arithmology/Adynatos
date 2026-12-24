"""Prove coverage separately from exclusion. Include a representable control."""
import argparse
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import certify, require
import patterns
import tangent
import tangent_cover

WEIGHTS = (1,1,1)


def gap_claim(k,trial,witness=None):
    """Reuse the previous plane exclusions under exactly their original hypotheses."""
    require(not trial['remaining'],'an unexcluded plane remains')
    _,excluded,proof = tangent_cover.claim('empty',trial)
    b = trial['bound']
    cover = f'Adynatos.Tangent.PlaneCover {k} {b}'
    no = f'∀ x, Adynatos.Tangent.form (1,1,1) x={k} → False'
    lines = [f'have cut : {excluded} := by','  '+proof.replace('\n','\n  ')]
    if witness:
        x = tangent.vector(witness)
        eq = f'Adynatos.Tangent.form (1,1,1) {x}={k}'
        prop = f'{eq} ∧ {excluded} ∧ ¬ {cover}'
        lines += [f'have eq : {eq} := by decide',
                  f'exact ⟨eq,cut,fun c => (Adynatos.Tangent.planeGap cut).mp c {x} eq⟩']
    else:
        prop = f'{excluded} ∧ ({cover} ↔ {no})'
        lines.append('exact ⟨cut,Adynatos.Tangent.planeGap cut⟩')
    return f'SignedCubes.gap_{k}',prop,'\n  '.join(lines)


def submit(ks,out,control=282):
    libs = {m:ROOT/'lean'/(m+'.lean') for m in ['AdynatosCatalogue','AdynatosResidues']}
    libs.update({m:ROOT/'lean'/(m+'.lean') for m in
                 ['Jump','Quotient','Exhaustive','Tangent','TangentCover','Patterns']})
    inputs,claims,goals = {},{},{}
    for k in [*ks,control]:
        key = str(k)
        plan = patterns.search(WEIGHTS,k)
        require(plan,f'no pair of projections with escapes found for {k}')
        inputs[key] = dict(plan=plan)
        claims[key] = patterns.claim(f'SignedCubes.cells_{k}',plan)
        cuts = tangent_cover.search(k,plan['bound'])
        witness = None
        if k==control:
            witness = next((x for x in product(range(-8,9),repeat=3)
                            if tangent.form(WEIGHTS,x)==k),None)
            require(witness and not cuts['remaining'],'control failed')
            inputs[key]['solution'] = witness
        else:
            goals[key] = dict(status='UNKNOWN',reason='no exact contradiction in every cell')
        if not cuts['remaining']:
            inputs[key]['cuts'] = cuts
            claims['gap_'+key] = gap_claim(k,cuts,witness)
        print(k,len(plan['points']),'cells,',len(cuts['remaining']),'remaining planes,',
              witness or 'UNKNOWN',flush=True)
    audit = certify(inputs,out,libs,claims,goals)
    print(audit['lean'],audit['nanoda'],audit['declarations'],'declarations')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    args = parser.parse_args()
    submit(json.loads((ROOT/'targets.json').read_text()),args.out)
