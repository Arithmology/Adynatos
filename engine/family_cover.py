"""Audit unions of a*j²+b*j+c for natural coefficients and natural j."""
from math import lcm


def periodic(rows,limit=512):
    """Find a common period and the start of its fully covered tail."""
    lines = []
    m = 1
    for b,c in sorted((b,c) for a,b,c in rows if not a and b):
        if any(b%d==0 and c>=s and (c-s)%d==0 for d,s in lines):
            continue
        lines.append((b,c))
        m = lcm(m,b)
        if m>limit:
            return dict(status='UNKNOWN',reason='period limit')
    start = 0
    for i in range(m):
        c = min((c for b,c in lines if (i-c)%b==0),default=None)
        if c is None:
            # The negative proof checks every original row, including repetitions.
            for a,b,_ in rows:
                if not a and b:
                    m = lcm(m,b)
                    if m>limit:
                        return dict(status='UNKNOWN',reason='period limit')
            return dict(status='INFINITE_MISSES',period=m,residue=i)
        # Last index in this class before its earliest affine witness.
        start = max(start,i+((c-i-1)//m)*m+1)
    return dict(status='TAIL',period=m,start=start)


def plan(rows):
    if not isinstance(rows,list) or any(
            not isinstance(r,list) or len(r)!=3 or any(type(c) is not int or c<0 for c in r)
            for r in rows):
        raise ValueError('expected rows of three natural coefficients')
    result = periodic(rows)
    if result['status']!='TAIL':
        return result
    for n in range(result['start']):
        if n>=128:
            return dict(status='UNKNOWN',reason='prefix limit')
        if not any(a*j*j+b*j+c==n for a,b,c in rows for j in range(n+1)):
            return dict(status='MISSING_POINT',point=n)
    return dict(result,status='COVERED')


def rays(rows):
    return '['+','.join(f'⟨{a},{b},{c}⟩' for a,b,c in rows)+']'


def emit(rows,result):
    if result!=plan(rows) or result['status']=='UNKNOWN':
        raise ValueError('no matching family certificate')
    ns = 'Adynatos.FamilyCover'
    rs = rays(rows)
    if result['status']=='MISSING_POINT':
        n = result['point']
        return f'¬{ns}.Hit {rs} {n}',f'rw [←{ns}.atPoint]\n  decide +kernel'
    m = result['period']
    if result['status']=='INFINITE_MISSES':
        i = result['residue']
        return f'{ns}.Missing {rs} {m} {i}',f'exact {ns}.missed {m} {i} (by decide) (by decide +kernel)'
    h = result['start']
    return f'{ns}.Covers {rs}',f'exact {ns}.tiled {h} {m} (by decide) (by decide +kernel) (by decide +kernel)'


def submit(cases,out):
    from pathlib import Path
    from leanpipe import ROOT,certify,require,write_json

    require(isinstance(cases,dict) and cases,'expected named lists of polynomial families')
    inputs,claims,open_cases = {},{},{}
    for i,(tag,rows) in enumerate(cases.items()):
        result = plan(rows)
        inputs[tag] = dict(rows=rows,**result)
        if result['status']=='UNKNOWN':
            open_cases[tag] = result
        else:
            claims[tag] = (f'FamilyAudit.case{i}',*emit(rows,result))
    if claims:
        certify(inputs,out,{'FamilyCover':ROOT/'lean/FamilyCover.lean'},claims,open_cases)
    else:
        folder = Path(out)
        require(not folder.exists() or not any(folder.iterdir()),'expected a fresh output directory')
        folder.mkdir(parents=True,exist_ok=True)
        write_json(folder/'inputs.json',inputs)
        write_json(folder/'obligations.json',open_cases)
    return inputs


if __name__=='__main__':
    import argparse
    import json
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cases',type=Path,required=True)
    parser.add_argument('--out',type=Path,required=True)
    args = parser.parse_args()
    for tag,result in submit(json.loads(args.cases.read_text()),args.out).items():
        print(tag,result['status'])
