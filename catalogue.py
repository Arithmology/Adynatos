"""Generate or independently replay the complete Adynatos theorem inventory."""
from collections import Counter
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

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / 'engine'))
from leanpipe import AXIOMS, tool_env, tool, checked_cmd, write_json, require, publish


def summarize(src):
    index = json.loads((src / 'catalogue.json').read_text())
    rows = index.pop('rules')
    names = {r['source'] for r in rows}
    dirs = {(r['source'], r['direction']) for r in rows}
    require(len(names) == index['union'] and len(rows) == len(dirs) == len(names) + index['iff'],
            'duplicate or missing direction')
    links, roots = [], []
    for k, r in enumerate(rows):
        require(r['root'] == f'AdynatosRule{k}' and r['premises'] > 0, 'malformed rule')
        roots.append(r['root'])
        if r['direction'] != 0:
            require(r['direction'] in (1, 2) and (r['source'], 3-r['direction']) in dirs,
                    'missing equivalence direction')
        if 'follow' in r:
            require(0 <= r['follow'] < len(rows), 'invalid link')
            s = rows[r['follow']]
            require(r['pair'] == f'AdynatosPair{k}' and s['premises'] == 1
                    and s['source'] != r['source'], 'invalid composition')
            links.append((r['source'], s['source']))
            roots.append(r['pair'])
    first, last = {x for x,y in links}, {y for x,y in links}
    index.update(directions=len(rows), pairs=len(links), ordered_name_pairs=len(set(links)),
                 first=len(first), second=len(last), participants=len(first | last),
                 unpaired=len(names - first - last), roots=len(roots),
                 most_frequent_followers=Counter(y for x,y in links).most_common(10))
    return index, roots


def audit_export(path, roots):
    # Check that every requested top-level name has an actual theorem declaration.
    by_id, decls = {}, set()
    with path.open('rb') as f:
        meta = json.loads(f.readline())['meta']
        for line in f:
            if b'"str":' in line and b'"in":' in line:
                r = json.loads(line)
                if r['str']['pre'] == 0:
                    by_id[r['in']] = r['str']['str']
            elif b'"thm":' in line:
                r = json.loads(line)
                decls.add(r['thm']['name'])
    got = {by_id[i] for i in decls if i in by_id}
    require(set(roots) <= got, 'missing exported theorem')
    return meta


def check(src, raw, expected, roots):
    env = tool_env()
    meta = audit_export(raw, roots)
    cfg = dict(use_stdin=True, num_threads=4, stack_size_bytes=67108864,
               nat_extension=True, string_extension=True, permitted_axioms=AXIOMS,
               unpermitted_axiom_hard_error=True, print_success_message=True,
               pp_declars=[], pp_to_stdout=True)
    config = raw.parent / 'nanoda.json'
    write_json(config, cfg)
    binary = tool('nanoda_bin', env)
    with raw.open('rb') as f:
        result = checked_cmd([binary, str(config)], src, env, stdin=f, stdout=subprocess.PIPE)
    m = re.search(r'Checked (\d+) declarations with no errors', result)
    require(m and int(m[1]) >= len(roots), 'Nanoda did not finish')
    if expected is not None:
        require(int(m[1]) == expected, 'declaration count changed')
    return dict(export=meta, allowed_axioms=AXIOMS, declarations=int(m[1]), nanoda='PASS',
                nanoda_version=checked_cmd([binary,'--help'],src,env,stdout=subprocess.PIPE).splitlines()[0]), result


def seal(src, raw):
    stats, roots = summarize(src)
    info, log = check(src, raw, None, roots)
    (src/'nanoda.log').write_text(log)
    with raw.open('rb') as f, gzip.GzipFile(str(src/'proof.ndjson.gz'),'wb',compresslevel=5,mtime=0) as g:
        shutil.copyfileobj(f, g)
    write_json(src/'audit.json', dict(lean='PASS', **stats, **info))
    print(stats, log)


def build(out):
    require(not out.exists() or not any(out.iterdir()), 'choose an empty directory')
    out.parent.mkdir(parents=True, exist_ok=True)
    env = tool_env()
    with tempfile.TemporaryDirectory(dir=out.parent) as tmp:
        src = Path(tmp)
        msg = ''
        for mod in ('AdynatosCatalogue','Inventory'):
            shutil.copyfile(ROOT/'lean'/(mod+'.lean'), src/(mod+'.lean'))
            msg += checked_cmd([tool('lean', env), '-j2', '-s131072', '-o', mod+'.olean',
                                mod+'.lean'], src, env, stdout=subprocess.PIPE)
        (src/'lean.log').write_text(msg)
        _, roots = summarize(src)
        raw = src/'proof.ndjson'
        with raw.open('wb') as f:
            checked_cmd([tool('leanexport',env),'Inventory','--',*roots],src,env,stdout=f)
        seal(src,raw)
        publish(src,out)


def replay(src):
    files = set()
    for line in (src/'SHA256SUMS').read_text().splitlines():
        digest, name = line.split('  ',1)
        require(Path(name).name == name and name not in files, 'invalid manifest')
        require(hashlib.sha256((src/name).read_bytes()).hexdigest() == digest, 'changed '+name)
        files.add(name)
    require({'audit.json','catalogue.json','proof.ndjson.gz'} <= files,'missing evidence')
    audit = json.loads((src/'audit.json').read_text())
    stats, roots = summarize(src)
    require(all(audit[k] == v for k,v in json.loads(json.dumps(stats)).items()), 'count mismatch')
    with tempfile.TemporaryDirectory() as tmp:
        raw = Path(tmp)/'proof.ndjson'
        with gzip.open(src/'proof.ndjson.gz','rb') as f, raw.open('wb') as g:
            shutil.copyfileobj(f,g)
        info, log = check(src,raw,audit['declarations'],roots)
        require(info['export'] == audit['export'], 'export metadata differs')
        print(len(roots),'named roots verified')
        print(log)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument('--build', type=Path, help='rebuild from source in a fresh directory')
    mode.add_argument('--replay', type=Path, help='replay a saved inventory, such as the one in Adynatos-research')
    a = p.parse_args()
    if a.build:
        build(a.build.resolve())
    else:
        replay(a.replay.resolve())
