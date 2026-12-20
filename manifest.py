"""Compile, search and independently replay versioned mathematical declarations."""
import argparse
from contextlib import redirect_stdout
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from declaration import IDENT, LIMIT, check, compile_manifest, read
from theorems import search, targets_text, recheck, checked_cmd, tool, tool_env


def compile_batch(documents):
    check(type(documents) is dict and documents, 'expected a nonempty batch')
    result = {}
    size = 0
    for key, doc in documents.items():
        check(type(key) is str and IDENT.fullmatch(key), 'invalid case name')
        try:
            result[key] = compile_manifest(doc)
            size += len(result[key]['compiled'].encode())
            check(size <= LIMIT, 'batch expansion exceeds 2 MiB')
        except ValueError as exc:
            raise ValueError(f'{key}: {exc}') from exc
    return result


def canonical(document):
    # Compare serialized scalars as well as values (True == 1 in Python).
    return json.dumps(document, sort_keys=True, separators=(',', ':')).encode()


def prepare(documents):
    cases, targets = {}, {}
    for key, row in compile_batch(documents).items():
        cases[key] = row['compiled']
        payload = canonical(row['manifest'])
        target = 'AdynatosTarget_' + key + '_' + hashlib.sha256(payload).hexdigest()
        targets[target] = row['compiled']
    return cases, targets


def manifest(document, out, depth=3, *, batch=False):
    docs = document if batch else {'problem': document}
    cases, targets = prepare(docs)
    with redirect_stdout(sys.stderr):
        return search(cases, depth, Path(out).resolve(), targets=targets, declarations=docs)


def check_types(data, targets, roots):
    """Match kernel expression IDs in one export, without running any supplied Lean."""
    env = tool_env()
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp)/'Targets.lean').write_text(targets_text(targets))
        checked_cmd([tool('lean', env), '-o', 'Targets.olean', 'Targets.lean'],
                    tmp, env, stdout=subprocess.PIPE)
        prefix = subprocess.check_output([tool('leanexport', env), 'Targets', '--', *targets],
                                         cwd=tmp, env=env)
    check(data.startswith(prefix), 'export does not start with the recompiled declarations')
    # leanexport interns expression nodes. A root must point to precisely the value
    # of its target definition, including all implicit arguments and type classes.
    ids, expected, actual = {}, {}, {}
    for line in io.BytesIO(data):
        if b'"in":' in line and b'"str":' in line:
            row = json.loads(line)
            if row['str']['pre'] == 0:
                ids[row['in']] = row['str']['str']
        elif b'"def":' in line or b'"thm":' in line:
            row = json.loads(line)
            if 'def' in row:
                d = row['def']
                name = ids.get(d['name'])
                if name in targets:
                    check(name not in expected, 'duplicate target')
                    expected[name] = d['value']
            elif 'thm' in row:
                t = row['thm']
                name = ids.get(t['name'])
                if name in roots:
                    check(name not in actual, 'duplicate theorem')
                    actual[name] = t['type']
    check(len(expected) == len(targets), 'missing target declaration')
    check(actual == {root: expected[target] for root, target in roots.items()},
          'proof is for a different proposition')


def verify(document, out, *, batch=False):
    docs = document if batch else {'problem': document}
    cases, targets = prepare(docs)
    out = Path(out)
    check(canonical(read(out/'manifests.json', artifact=True)) == canonical(docs) and
          read(out/'inputs.json', artifact=True) == cases,
          'declaration or compiled problem changed')
    audit = read(out/'audit.json', artifact=True)
    rows = audit['results']
    check(rows.keys() == cases.keys(), 'case set changed')
    roots = {}
    for (key, statement), target in zip(cases.items(), targets, strict=True):
        row = rows[key]
        check(row['statement'] == statement, 'statement changed')
        if row['status'] == 'PROVED':
            root = 'AdynatosClaim_' + key
            check(row['theorem'] == root, 'incorrect theorem name')
            roots[root] = target
        else:
            check(row['status'] == 'UNKNOWN' and 'theorem' not in row, 'unexpected status')
    check(roots and list(roots) == audit['roots'], 'no matching proof roots')
    check(audit['proved'] == len(roots) and audit['unknown'] == len(rows)-len(roots),
          'incorrect totals')
    check_types(recheck(out, quiet=True), targets, roots)
    return dict(valid=True, binding='against_input', proved=len(roots), unknown=len(rows)-len(roots))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    subs = parser.add_subparsers(dest='operation', required=True)
    for name in ('compile_manifest','manifest','verify'):
        p = subs.add_parser(name)
        p.add_argument('file', type=Path)
        p.add_argument('--batch', action='store_true', help='mapping of case names to manifests')
        if name != 'compile_manifest':
            p.add_argument('--out', type=Path, required=True, help='proof directory')
        if name == 'manifest':
            p.add_argument('--depth', type=int, default=3)
    args = parser.parse_args()
    try:
        doc = read(args.file)
        if args.operation == 'compile_manifest':
            result = compile_batch(doc) if args.batch else compile_manifest(doc)
        elif args.operation == 'manifest':
            audit = manifest(doc, args.out, args.depth, batch=args.batch)
            result = {k:audit[k] for k in ('proved','unknown','lean','nanoda')}
            result['results'] = {k:row['status'] for k,row in audit['results'].items()}
        else:
            result = verify(doc, args.out, batch=args.batch)
        print(json.dumps(result, indent=2, ensure_ascii=False))
    except (ValueError, RuntimeError, OSError, KeyError, TypeError, subprocess.CalledProcessError) as error:
        parser.error(str(error))
