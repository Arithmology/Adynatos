"""Replay a saved kernel export with Nanoda, without invoking Lean or the search.

With --rebuild, Lean also recompiles the saved sources. They must produce the
saved export byte for byte, and each recorded statement must follow from its
root theorem.
"""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import AXIOMS,compile_module,tool,tool_env,require,printed_root


def recheck(folder, *, quiet=False, rebuild=False):
    folder=folder.resolve()
    manifest={}
    for line in (folder/'SHA256SUMS').read_text().splitlines():
        digest,name=line.split('  ',1)
        require(Path(name).name==name and name not in manifest,'invalid manifest')
        manifest[name]=digest
        require(hashlib.sha256((folder/name).read_bytes()).hexdigest()==digest,'changed file '+name)
    require({'audit.json','proof.ndjson.gz','Claims.lean','nanoda.log'}<=manifest.keys(),'missing files')
    audit=json.loads((folder/'audit.json').read_text())
    roots=audit['roots']
    require(roots and audit['nanoda']=='PASS' and audit['lean']=='PASS','no double-checked roots')
    require([r['theorem'] for r in audit['results'].values() if r['status'] in {'IMPOSSIBLE','PROVED'}]==roots,
            'missing or duplicated root')
    if 'round_limit' in audit:
        # Theorem search saves the claims it was given. The audit must report them unchanged.
        require('inputs.json' in manifest,'missing files')
        cases=json.loads((folder/'inputs.json').read_text())
        require(all(cases.get(key)==r['statement'] for key,r in audit['results'].items()),
                'inputs.json and audit.json state different claims')
    cfg=dict(use_stdin=True,num_threads=2,stack_size_bytes=67108864,
             nat_extension=True,string_extension=True,permitted_axioms=AXIOMS,
             unpermitted_axiom_hard_error=True,print_success_message=True,
             pp_declars=roots,pp_to_stdout=True)
    env=tool_env()
    checker=tool('nanoda_bin',env)
    with tempfile.TemporaryDirectory() as tmp:
        config=Path(tmp)/'config.json'
        config.write_text(json.dumps(cfg))
        data=gzip.decompress((folder/'proof.ndjson.gz').read_bytes())
        proc=subprocess.run([checker,str(config)],input=data,stdout=subprocess.PIPE,env=env,check=True)
    msg=proc.stdout.decode()
    require(f"Checked {audit['declarations']} declarations with no errors" in msg,'declaration count')
    for root in roots:
        require(printed_root(msg,root),'missing proof '+root)
    if rebuild:
        bind(folder,audit,data,env)
    if not quiet:
        print(msg)
        if rebuild:
            print(f'The sources rebuild the saved export. All {len(roots)} recorded statements follow from their roots.')
    return data


def source_order(folder):
    """The saved Lean modules that Claims needs, each after the modules it imports."""
    names=[line.split('  ',1)[1] for line in (folder/'SHA256SUMS').read_text().splitlines()]
    sources={name[:-5] for name in names if name.endswith('.lean')}
    order=[]
    def visit(module):
        if module not in order:
            for dep in re.findall(r'^import\s+(\S+)',(folder/(module+'.lean')).read_text(),re.M):
                if dep in sources:
                    visit(dep)
            order.append(module)
    visit('Claims')
    return order


def bind(folder,audit,data,env):
    """Rebuild the export from the saved sources and prove each recorded statement from its root."""
    order=source_order(folder)
    # Searches given target statements export their definitions before the roots.
    prefix=re.findall(r'^def (\S+) : Prop :=',(folder/'Targets.lean').read_text(),re.M) if 'Targets' in order else []
    claims=(folder/'Claims.lean').read_text()
    header=[l for l in claims.splitlines() if l.startswith(('open ','set_option ')) and not l.endswith(' in')]
    bound=['import Claims',*header]
    for i,r in enumerate(r for r in audit['results'].values() if r['status'] in {'IMPOSSIBLE','PROVED'}):
        statement=r['statement'].replace('\n','\n    ')
        bound.append(f"theorem AdynatosBound{i} : {statement} := @{r['theorem']}")
    lean=tool('lean',env)
    with tempfile.TemporaryDirectory() as tmp:
        for module in order:
            shutil.copyfile(folder/(module+'.lean'),Path(tmp)/(module+'.lean'))
            compile_module(tmp,module,env,lean)
        proc=subprocess.run([tool('leanexport',env),'Claims','--',*prefix,*audit['roots']],cwd=tmp,env=env,
                            stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        require(proc.returncode==0,'leanexport failed\n'+proc.stderr.decode(errors='replace')[-3500:])
        require(proc.stdout==data,'the saved export is not the one its sources produce')
        (Path(tmp)/'Bound.lean').write_text('\n'.join(bound)+'\n')
        compile_module(tmp,'Bound',env,lean)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder',type=Path,help='a saved proof folder, with its SHA256SUMS')
    parser.add_argument('--rebuild',action='store_true',
                        help='also recompile the saved sources with Lean and bind the export and statements to them')
    args=parser.parse_args()
    recheck(args.folder,rebuild=args.rebuild)
