"""Local constraints over a shared finite alphabet. No witness enumeration API."""
from refutation import discover, render


def violated(kind, vs):
    if kind=='mono':
        return len(set(vs))==1
    if kind=='one':
        return sum(vs)!=1
    if kind in ('odd','even'):
        return sum(vs)%2!=int(kind=='odd')
    raise ValueError('unknown constraint')


def validate(width,tests):
    if type(width) is not int or width<1:
        raise ValueError('expected a positive width')
    if type(tests) not in (list,tuple):
        raise ValueError('expected a sequence of tests')
    keys = {}
    for test in tests:
        if type(test) not in (list,tuple) or len(test)!=2:
            raise ValueError('expected a constraint and its scope')
        kind,scope = test
        if type(kind) is not str or type(scope) not in (list,tuple) or not scope or any(type(i) is not int or i<0 for i in scope):
            raise ValueError('invalid scope')
        violated(kind,[])
        for i in set(scope):
            keys[i] = keys.get(i,0)+1

    return keys


def attempt(width,tests,budget=100000):
    keys = validate(width,tests)

    def reject(ctx):
        for j,(kind,scope) in enumerate(tests):
            if all(i in ctx for i in scope) and violated(kind,[ctx[i] for i in scope]):
                return j
        return None

    order = sorted(keys,key=lambda i:(-keys[i],i))
    return discover(order,lambda ctx,key: range(width),reject,budget=budget,
                    support=lambda j:tests[j][1])


def emit(width, tests, tree):
    validate(width,tests)
    rows = '['+','.join(f'Adynatos.Refutation.{kind} {list(scope)}' for kind,scope in tests)+']'
    ns = 'Adynatos.Refutation'
    return (f'∀ f : ℕ → Fin {width}, ¬ {ns}.Satisfies {rows} ({ns}.values f)',
            f'exact {ns}.finite {width} {rows} {render(tree)} (by decide +kernel)')


def prove(width,tests,out,budget=100000):
    """Only a successful replay can return PROVED. Incomplete runs write no proof."""
    from pathlib import Path
    from leanpipe import ROOT,certify,require

    out = Path(out)
    require(not out.exists() or (out.is_dir() and not any(out.iterdir())),
            'Choose an empty directory for fresh evidence: '+str(out))
    result = attempt(width,tests,budget)
    if result.tree is None:
        return dict(status='UNKNOWN',reason=result.reason,probes=result.probes)
    modules = {m:ROOT/'lean'/(m+'.lean') for m in ['Refutation','FiniteRules']}
    claim = 'Checked.refutation',*emit(width,tests,result.tree)
    audit = certify(dict(width=width,tests=tests),out,modules,{'claim':claim},{})
    return dict(status=audit['results']['claim']['status'],probes=result.probes,
                lean=audit['lean'],nanoda=audit['nanoda'])


if __name__=='__main__':
    import argparse
    import json
    from pathlib import Path
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
    from declaration import read
    from leanpipe import require
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('problem',type=Path)
    parser.add_argument('--out',required=True,type=Path)
    parser.add_argument('--budget',type=int,default=100000)
    args = parser.parse_args()
    doc = read(args.problem)
    require(isinstance(doc,dict) and set(doc)=={'width','tests'},'expected width and tests')
    print(json.dumps(prove(doc['width'],doc['tests'],args.out,args.budget)))
