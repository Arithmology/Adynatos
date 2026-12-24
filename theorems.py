"""Search trusted Lean propositions locally and certify successful claims in Lean and Nanoda."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / 'engine'))
import conic
import coupled
import cube_descent
import cubic
import dilation
import divisor_cover
import exhaustive
import forced
import integrality
import jump
import norm_factor
import paired_forms
import norm_laws
import quadratic_divisor
import quadratic_identity
import quadratic_gap
import root_obstruction
import quotient
import square_tail
import power_gap
import product_rules
import reductions
import eliminate
import power_cover
import power_transport
import split_norm
import pure_order
from recheck import recheck, source_order
from leanpipe import checked_cmd, tool, tool_env, write_json, publish, replay, require

MODULES = ['AdynatosCatalogue','AdynatosResidues','AdynatosForward','AdynatosRules','Probe']
OPTIONS = 'set_option maxHeartbeats 0\nset_option maxRecDepth 8192\n'


def import_facts(folder, src, compile_one):
    """Replay a trusted structured export, then rebuild its source locally."""
    if folder is None:
        return []
    recheck(folder)
    audit = json.loads((folder/'audit.json').read_text())
    names = audit['roots']
    require(all(re.fullmatch(r'Certified\.result[0-9]+', n) for n in names),
            'expected a structured engine export')
    # The folder's own modules, so an export made with an older module list still loads.
    for mod in source_order(folder):
        require(re.fullmatch('[A-Za-z][A-Za-z0-9_]*',mod), 'invalid module name')
        dest = 'Facts' if mod=='Claims' else mod
        file = src/(dest+'.lean')
        require(not file.exists(), 'conflicting module '+dest)
        shutil.copyfile(folder/(mod+'.lean'),file)
        compile_one(dest)
    return names


def propose(cases, src, compile_one, imports):
    """Select a checked intermediate lemma from the elaborated hypotheses."""
    batch = imports+OPTIONS+''.join(
        f'#polynomials "{k}" : ({v})\n' for k,v in cases.items())
    (src/'Equations.lean').write_text(batch)
    records = [json.loads(s[12:]) for s in compile_one('Equations').splitlines()
               if s.startswith('POLYNOMIALS ')]
    require([r['id'] for r in records] == list(cases), 'missing polynomial records')
    seeds = {}
    definitions = {}
    attempts = {}
    partitions = {}
    reductions_found = {}
    for rec in records:
        method = jump
        seed = jump.discover(rec['polynomials'])
        if seed is None:
            method = dilation
            trace = []
            seed = dilation.discover(rec['polynomials'],trace)
            if trace:
                attempts[rec['id']] = trace
        if seed is None:
            method = quotient
            seed = quotient.discover(rec['polynomials'],rec['divides'])
        if seed is None:
            method = exhaustive
            trace = []
            seed = exhaustive.discover(rec['polynomials'],trace)
            if trace:
                partitions[rec['id']] = trace
        if seed is None:
            method = forced
            seed = forced.discover(rec['polynomials'])
        if seed is None:
            method = square_tail
            seed = square_tail.discover(rec['polynomials'])
        if seed is None:
            method = power_gap
            seed = power_gap.discover(rec['polynomials'])
        if seed is None:
            method = quadratic_divisor
            seed = quadratic_divisor.discover(rec['polynomials'])
        if seed is None:
            method = norm_factor
            seed = norm_factor.discover(rec['polynomials'])
        if seed is None or (method is power_gap and seed['plan']['nonneg']):
            if full:=power_cover.discover(rec['polynomials']):
                method,seed = power_cover,full
        if seed is None:
            method = quadratic_gap
            seed = quadratic_gap.discover(rec['polynomials'])
        if seed is None:
            method = root_obstruction
            seed = root_obstruction.discover(rec['polynomials'])
        if seed is None:
            method = cubic
            seed = cubic.discover(rec['polynomials'])
        if seed is None:
            method = integrality
            seed = integrality.discover(rec['polynomials'],rec['divides'])
        if seed is None:
            method = cube_descent
            seed = cube_descent.discover(rec['polynomials'])
        if seed is None:
            method = power_transport
            seed = power_transport.discover(rec['polynomials'])
        if seed is None:
            method = split_norm
            seed = split_norm.discover(rec['polynomials'])
        if seed is None:
            method = pure_order
            seed = pure_order.discover(rec['polynomials'])
        if seed is None:
            method = product_rules
            seed = product_rules.discover(rec['polynomials'])
        if seed is None:
            method = conic
            seed = conic.discover(rec['polynomials'])
        if seed is None:
            method = reductions
            trace = []
            seed = reductions.discover(rec['polynomials'],trace)
            if trace:
                reductions_found[rec['id']] = trace
        if seed is None:
            method = eliminate
            seed = eliminate.discover(rec['polynomials'])
        if seed is None:
            method = divisor_cover
            seed = divisor_cover.discover(rec['polynomials'])
        if seed is None:
            method = coupled
            seed = coupled.discover(rec['polynomials'])
        if seed is None:
            method = paired_forms
            seed = paired_forms.discover(rec['polynomials'],norm_laws.LAWS)
        if seed is None:
            method = quadratic_identity
            seed = quadratic_identity.discover(rec['polynomials'])
        if seed is None:
            continue
        prop, proof = method.emit(seed['poly'], seed['variables'], seed['plan'])
        if prop not in definitions:
            definitions[prop] = (f'AdynatosStep{len(definitions)}', proof)
        seed['name'] = definitions[prop][0]
        seeds[rec['id']] = seed
    if reductions_found:
        write_json(src/'reductions.json',reductions_found)
    if attempts:
        write_json(src/'dilation.json',attempts)
    if partitions:
        write_json(src/'exhaustive.json',partitions)
    if seeds:
        modules = ['Jump']
        methods = {s.get('method') for s in seeds.values()}
        methods.update(s['plan']['rule']['kind'] for s in seeds.values() if s.get('method')=='eliminate')
        if 'exhaustive' in methods:
            methods.add('quotient')
        modules.extend(m for m in ['Dilation','Quotient','Exhaustive'] if m.lower() in methods)
        if methods & {'forced','cube_descent'}:
            modules.append('Forced')
        if 'forced' in methods:
            modules.append('Sweep')
        if 'pure_order' in methods:
            modules.extend(pure_order.MODULES)
        if 'split_norm' in methods:
            modules.extend(['CubeSymbol','SplitNorm'])
        if 'cube_descent' in methods:
            modules.append('CubeDescent')
        if methods & {'square_tail','cubic'}:
            modules.extend(['Reduction','Sieve','Rules'])
        if 'square_tail' in methods:
            modules.extend(['NearSquare','SquareTail'])
        if 'cubic' in methods:
            modules.extend(['Gap','Cubic'])
        if methods & {'power_gap','power_cover'}:
            modules.append('PowerGap')
        if 'power_cover' in methods:
            modules.extend(['FamilyCover','PowerCover'])
        if methods & {'conic','divisor_cover'}:
            methods.update(['norm_factor','quadratic_divisor'])
        if any(s.get('method')=='norm_factor' and ('shifts' in s['plan'] or 'tables' in s['plan'])
               for s in seeds.values()):
            methods.add('quadratic_divisor')
        if 'quadratic_divisor' in methods:
            modules.append('QuadraticDivisor')
        if 'quadratic_identity' in methods:
            modules.append('QuadraticIdentity')
        if 'quadratic_gap' in methods:
            modules.append('QuadraticGap')
        if 'root_obstruction' in methods:
            modules.append('RootObstruction')
        if 'norm_factor' in methods:
            modules.append('NormFactor')
        if 'reductions' in methods:
            modules.extend(reductions.MODULES)
        elif 'product_rules' in methods:
            modules.extend(['Refutation','FiniteRules','ProductRules'])
        if methods & {'integrality','coupled'}:
            modules.append('Integrality')
        if 'coupled' in methods:
            modules.append('Coupled')
        for mod in modules:
            shutil.copyfile(ROOT/'lean'/(mod+'.lean'),src/(mod+'.lean'))
            compile_one(mod)
        if 'paired_forms' in methods:
            fields = {s['plan']['module'] for s in seeds.values() if s.get('method')=='paired_forms'}
            for mod,path in norm_laws.libraries(fields).items():
                dest = src/(mod+'.lean')
                if dest.exists():
                    require(dest.read_bytes()==path.read_bytes(),'conflicting field module '+mod)
                else:
                    shutil.copyfile(path,dest)
                    compile_one(mod)
            modules.extend(sorted(fields))
        source = ''.join(f'import {mod}\n' for mod in modules)+OPTIONS
        degrees = {s['plan']['degree'] for s in seeds.values() if s.get('method')=='power_transport'}
        for n,module in [(3,'Three'),(4,'Four')]:
            if n in degrees:
                source = f'import Mathlib.NumberTheory.FLT.{module}\n'+source
        for prop,(name,proof) in definitions.items():
            source += f'theorem {name} : {prop} := by\n  '+proof.replace('\n','\n  ')+'\n'
        (src/'Steps.lean').write_text(source)
        compile_one('Steps')
    return seeds


def using(seed, facts):
    prefix = ''.join(f' using {n}' for n in facts)
    if not seed:
        return prefix
    return prefix + f" using {seed['name']} " + ' '.join(map(str,seed['args']))


def math_imports():
    return ''.join(line+'\n' for line in (ROOT/'lean/AdynatosCatalogue.lean').read_text().splitlines()
                   if line.startswith('import Mathlib.'))


def claims_text(rows, tactic=False, facts=()):
    imports = math_imports()
    # Keep the exported terms independent of the tactic and any local .olean files.
    # A direct proof may ignore the proposed intermediate theorem entirely.
    needs_steps = any(r.get('seed') and (tactic or r['seed']['name'] in r.get('term',''))
                      for r in rows.values() if r['status']=='PROVED')
    has_residues = needs_steps and any(r.get('seed',{}).get('method') in ('dilation','exhaustive','quadratic_divisor','norm_factor',
                                                                            'quadratic_identity')
                       for r in rows.values())
    if not tactic and not has_residues and any('Adynatos.Residues.' in row.get('term','') for row in rows.values()):
        checker = (ROOT/'lean/AdynatosResidues.lean').read_text()
        imports = ''.join(line for line in imports.splitlines(True) if line not in checker) + checker
    steps = 'import Steps\n' if needs_steps else ''
    shared = 'import Facts\n' if facts else ''
    source = shared + steps + ('import AdynatosRules\n' if tactic else imports) + OPTIONS + 'set_option linter.unusedVariables false\n'
    for row in rows.values():
        if row['status'] != 'PROVED':
            continue
        proof = f"by adynatos {row['depth']}{using(row.get('seed'),facts)}" if tactic else row['term'].replace('\n','\n  ')
        name = row['theorem']
        source += f"\ntheorem {name} : {row['statement']} :=\n  {proof}\n#print axioms {name}\n"
    return source


def targets_text(targets):
    return math_imports() + OPTIONS + ''.join(f'def {k} : Prop := {v}\n' for k,v in targets.items())


def search(cases, depth, out, facts_dir=None, *, targets=None, declarations=None, replay_tactic=False):
    require(type(depth) is int and depth >= 1, 'positive round limit required')
    require(isinstance(cases,dict) and cases and all(
        re.fullmatch('[a-zA-Z][a-zA-Z0-9_]*',k) and isinstance(v,str) and v.strip()
        for k,v in cases.items()), 'expected {identifier: trusted Lean proposition}')
    require(not out.exists() or not any(out.iterdir()), 'choose a fresh output directory')
    out.parent.mkdir(parents=True,exist_ok=True)
    env = tool_env()
    lean = tool('lean', env)
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        src = Path(tmp)
        def compile_one(mod):
            return checked_cmd([lean,'-j2','-s131072','-o',mod+'.olean',mod+'.lean'],
                               src,env,stdout=subprocess.PIPE)
        log = ''
        for mod in MODULES:
            shutil.copyfile(ROOT/'lean'/(mod+'.lean'), src/(mod+'.lean'))
            log += compile_one(mod)
        facts = import_facts(facts_dir,src,compile_one)
        imports = 'import Probe\n' + ('import Facts\n' if facts else '')
        seeds = propose(cases,src,compile_one,imports)
        if seeds:
            imports += 'import Steps\n'
        queries = imports+OPTIONS+''.join(
            f'#probe "{k}" {depth}{using(seeds.get(k),facts)} : ({v})\n' for k,v in cases.items())
        (src/'Requests.lean').write_text(queries)
        print('Searching',len(cases),'claims',flush=True)
        log += compile_one('Requests')
        (src/'search.log').write_text(log)
        records = [json.loads(line[9:]) for line in log.splitlines() if line.startswith('ADYNATOS ')]
        require([r['id'] for r in records] == list(cases), 'missing or unexpected search record')
        rows, names = {}, []
        for record in records:
            key = record.pop('id')
            row = dict(statement=cases[key],status='UNKNOWN')
            if key in seeds:
                row['seed'] = seeds[key]
            if record['depth']:
                name = 'AdynatosClaim_'+key
                names.append(name)
                row.update(status='PROVED',theorem=name,**record)
            rows[key] = row
        audit = dict(roots=[],lean='NO_CLAIMS',nanoda='NO_CLAIMS')
        if names:
            header = ''
            if targets:
                (src/'Targets.lean').write_text(targets_text(targets))
                compile_one('Targets')
                header = 'import Targets\n'
            claims = src/'Claims.lean'
            # Replaying generated branches directly avoids costly elaboration of
            # pretty-printed reflected certificates. Both routes use the same checkers.
            tactic = replay_tactic
            if not tactic:
                claims.write_text(header + claims_text(rows,facts=facts))
                test = subprocess.run([lean,'-j2','-s131072','Claims.lean'],cwd=src,env=env,
                                      stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
                if test.returncode:
                    (src/'term_rendering.log').write_bytes(test.stdout)
                    tactic = True
            if tactic:
                claims.write_text(header + claims_text(rows,True,facts))
            audit = replay(src,[],names,True,libraries=[],prefix=targets or ())
            audit['proof_format'] = 'lean_tactic' if tactic else 'lean_terms'
        audit.update(round_limit=depth,facts=facts,results=rows,proved=len(names),unknown=len(cases)-len(names))
        write_json(src/'audit.json',audit)
        write_json(src/'inputs.json',cases)
        if declarations is not None:
            write_json(src/'manifests.json', declarations)
        publish(src,out)
        return audit


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cases', type=Path, default=ROOT/'theorem_cases.json',
                   help='trusted local Lean source in a JSON object')
    p.add_argument('--facts',type=Path,help='trusted local proof directory from engine/prove.py --lean --nanoda')
    p.add_argument('--depth',type=int,default=3)
    p.add_argument('--out',type=Path,default=Path('theorem_run'))
    a = p.parse_args()
    report = search(json.loads(a.cases.read_text()),a.depth,a.out.resolve(),a.facts)
    print(report['proved'],'PROVED,',report['unknown'],'UNKNOWN.')
