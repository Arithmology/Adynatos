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
from leanpipe import checked_cmd, tool, tool_env, write_json, publish, replay, require

MODULES = ['Catalogue','Residues','Forward','AdynatosRules','Probe']
OPTIONS = 'set_option maxHeartbeats 0\nset_option maxRecDepth 8192\n'


def claims_text(rows, tactic=False):
    imports = ''.join(line+'\n' for line in (ROOT/'Catalogue.lean').read_text().splitlines()
                       if line.startswith('import Mathlib.'))
    # Keep the exported terms independent of the tactic and any local .olean files.
    if not tactic and any('Adynatos.Residues.' in row.get('term','') for row in rows.values()):
        checker = (ROOT/'Residues.lean').read_text()
        imports = ''.join(line for line in imports.splitlines(True) if line not in checker) + checker
    source = ('import AdynatosRules\n' if tactic else imports) + OPTIONS + 'set_option linter.unusedVariables false\n'
    for row in rows.values():
        if row['status'] != 'PROVED':
            continue
        proof = f"by adynatos {row['depth']}" if tactic else row['term'].replace('\n','\n  ')
        name = row['theorem']
        source += f"\ntheorem {name} : {row['statement']} :=\n  {proof}\n#print axioms {name}\n"
    return source


def search(cases, depth, out):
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
            shutil.copyfile(ROOT/(mod+'.lean'), src/(mod+'.lean'))
            log += compile_one(mod)
        queries = 'import Probe\n'+OPTIONS+''.join(
            f'#probe "{k}" {depth} : ({v})\n' for k,v in cases.items())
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
            if record['depth']:
                name = 'AdynatosClaim_'+key
                names.append(name)
                row.update(status='PROVED',theorem=name,**record)
            rows[key] = row
        audit = dict(roots=[],lean='NO_CLAIMS',nanoda='NO_CLAIMS')
        if names:
            claims = src/'Claims.lean'
            claims.write_text(claims_text(rows))
            # Some dependent terms use notation that does not round-trip. In that case
            # replay the tactic from its local sources, with exactly the same checks.
            test = subprocess.run([lean,'-j2','-s131072','Claims.lean'],cwd=src,env=env,
                                  stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            tactic = test.returncode != 0
            if tactic:
                (src/'term_rendering.log').write_bytes(test.stdout)
                claims.write_text(claims_text(rows,True))
            audit = replay(src,[],names,True,libraries=[])
            audit['proof_format'] = 'lean_tactic' if tactic else 'lean_terms'
        audit.update(round_limit=depth,results=rows,proved=len(names),unknown=len(cases)-len(names))
        write_json(src/'audit.json',audit)
        write_json(src/'inputs.json',cases)
        publish(src,out)
        return audit


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cases', type=Path, default=ROOT/'theorem_cases.json',
                   help='trusted local Lean source in a JSON object')
    p.add_argument('--depth',type=int,default=3)
    p.add_argument('--out',type=Path,default=Path('theorem_run'))
    a = p.parse_args()
    report = search(json.loads(a.cases.read_text()),a.depth,a.out.resolve())
    print(report['proved'],'PROVED,',report['unknown'],'UNKNOWN.')
