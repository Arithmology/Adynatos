"""Replay a saved kernel export with Nanoda, without invoking Lean or the search."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import AXIOMS,tool,tool_env,require,printed_root


def recheck(folder, *, quiet=False):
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
    if not quiet:
        print(msg)
    return data


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder',nargs='?',type=Path,default=ROOT/'evidence')
    recheck(parser.parse_args().folder)
