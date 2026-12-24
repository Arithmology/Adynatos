"""Certify reductions of integer polynomial systems and export the remaining goals."""
import argparse
import json
from pathlib import Path
import re

from declaration import read
from theorems import ROOT, search
import eliminate
import linear_patches
import reductions
from leanpipe import certify, require


def validate(batch):
    require(type(batch) is dict and batch,'expected a nonempty object of systems')
    for key,ps in batch.items():
        require(re.fullmatch('[a-zA-Z][a-zA-Z0-9_]*',key),'invalid identifier')
        require(type(ps) is list and 1<=len(ps)<=6,'expected one to six equations')
        for p in ps:
            require(type(p) is dict and 1<=len(p)<=30,'expected polynomial coefficients')
            for t,c in p.items():
                require(len(t)<=7 and set(t)<=set('abcde') and t==''.join(sorted(t)) and
                        type(c) is int and 0<abs(c)<2**63,'invalid monomial or coefficient')
        require(eliminate.variables(ps),'expected at least one variable')


def propose(batch):
    validate(batch)
    claims,inputs,open_goals = {},{},{}
    for key,ps in batch.items():
        vs = eliminate.variables(ps)
        if len(ps)==1:
            plan = reductions.plan(ps[0])
            closed = bool(plan and plan['closed'])
        else:
            plan = eliminate.plan(ps)
            closed = bool(plan)
        inputs[key] = dict(equations=ps,plan=plan)
        if len(ps)==1 and (patch:=linear_patches.plan(ps[0])):
            inputs[key]['patches'] = patch
            statement,proof = linear_patches.emit(ps[0],patch)
            claims['local_'+key] = ('Checked.local_'+key,statement,proof.replace('\n','\n  '))
        if not closed:
            open_goals[key] = dict(status='UNKNOWN',reason='no complete refutation',branches={})
        if not plan:
            continue
        if len(ps)==1:
            statement,proof = reductions.conditional(ps[0],plan)
            for i,branch in enumerate(reductions.remaining(plan)):
                tag = f'branch_{key}_{i}'
                open_goals[key]['branches'][tag] = branch
        else:
            statement,proof = eliminate.emit(ps,vs,plan)
        # Disjoint result names prevent a necessary condition from inheriting
        # the source claim's name or being counted as its proof.
        tag = ('exclude_' if closed else 'reduce_')+key
        claims[tag] = ('Checked.'+tag,statement,proof.replace('\n','\n  '))
    return inputs,claims,open_goals


def submit(batch,out):
    require(not out.exists() or (out.is_dir() and not any(out.iterdir())),'choose a fresh directory')
    inputs,claims,open_goals = propose(batch)
    if not claims:
        return dict(roots=[],results={},lean='NO_CLAIMS',nanoda='NO_CLAIMS'),open_goals
    names = [*reductions.MODULES,'FactorBand']
    libs = {n:ROOT/'lean'/(n+'.lean') for n in names}
    if any('patches' in row for row in inputs.values()):
        local = ROOT/'pilots/three_cubes/verified'
        libs.update(Links=local/'Links.lean',LocalForms=local/'LocalForms.lean',
                    LinearPatches=ROOT/'lean/LinearPatches.lean')
    kinds = {row['plan']['rule']['kind'] for row in inputs.values()
             if len(row['equations'])>1 and row['plan']}
    if 'quotient' in kinds:
        libs.update(AdynatosCatalogue=ROOT/'lean/AdynatosCatalogue.lean',Jump=ROOT/'lean/Jump.lean',
                    Quotient=ROOT/'lean/Quotient.lean')
    if 'integrality' in kinds:
        libs['Integrality'] = ROOT/'lean/Integrality.lean'
    audit = certify(inputs,out,libs,claims,open_goals)
    return audit,open_goals


def completed(goals,results):
    """Only queue proofs for recomposition. Lean checks the actual types."""
    for key,row in goals.items():
        required = row['branches']
        if required and all(results.get(k,{}).get('status')=='PROVED' and
                            results[k]['statement']==s for k,s in required.items()):
            yield key,[results[k]['theorem'] for k in required]


def follow(batch,out,goals,depth):
    branches = {k:v for row in goals.values() for k,v in row['branches'].items()}
    if not branches:
        return
    require(not out.exists() or (out.is_dir() and not any(out.iterdir())),'choose a fresh directory')
    folder = out/'branches'
    audit = search(branches,depth,folder,replay_tactic=True)
    claims = {}
    for key,names in completed(goals,audit['results']):
        p, = batch[key]
        prop,pf = reductions.conditional(p,reductions.plan(p))
        claim = f'∀ a b c : ℤ, {reductions.expr(p)} = 0 → False'
        proof = f'have cut : {prop} := by\n  '+pf.replace('\n','\n  ')
        proof += '\nexact cut.2 '+' '.join(names)
        claims[key] = ('Checked.close_'+key,claim,proof.replace('\n','\n  '))
    if not claims:
        return audit,None
    libs = {n:ROOT/'lean'/(n+'.lean') for n in [*reductions.MODULES,'FactorBand']}
    # Recompile the search's own just-produced Lean modules in dependency order.
    def include(name):
        src = folder/(name+'.lean')
        if name in libs or not src.is_file():
            return
        for mod in re.findall(r'^import ([A-Za-z0-9_]+)$',src.read_text(),re.M):
            include(mod)
        libs['SideProofs' if name=='Claims' else name] = src
    include('Claims')
    proof = certify({k:batch[k] for k in claims},out/'closed',libs,claims,
                    {k:v for k,v in goals.items() if k not in claims})
    return audit,proof


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cases',required=True,type=Path)
    parser.add_argument('--out',required=True,type=Path)
    parser.add_argument('--follow',type=Path,help='run the theorem search on the emitted obligations')
    parser.add_argument('--depth',type=int,default=3)
    args = parser.parse_args()
    batch = read(args.cases)
    audit,goals = submit(batch,args.out)
    print(json.dumps(dict(checked=audit['roots'],unknown=list(goals))))
    if args.follow:
        result = follow(batch,args.follow,goals,args.depth)
        if result:
            sides,joined = result
            print(sides['proved'],'branch proofs,',sides['unknown'],'open branches')
            if joined:
                print('Additional source proofs',joined['roots'])
