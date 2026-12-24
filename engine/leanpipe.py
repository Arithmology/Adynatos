"""Kernel-checked export. A Python verdict alone is never sufficient."""
from pathlib import Path
import gzip
import json
import hashlib
import os
import re
import shutil
import subprocess
import tempfile
import io
from contextlib import redirect_stdout
from concurrent.futures import ThreadPoolExecutor
from itertools import count
from gaps import blocks
from prove import run
from check import verify

ROOT=Path(__file__).resolve().parents[1]
AXIOMS=['propext','Classical.choice','Quot.sound']
LIB=['Reduction','Sieve','Zero','Orbit','Chunks','SquareCube','Rules','Gap','Spread','FactorRule','Balance','Allocation']


def write_json(path,x):
    path.write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')


def require(ok,why):
    if not ok:
        raise RuntimeError(why)


def checked_cmd(argv,cwd,env,**options):
    r=subprocess.run(argv,cwd=cwd,env=env,stderr=subprocess.PIPE,**options)
    msg=(r.stderr or b'').decode(errors='replace')
    s=(r.stdout or b'').decode(errors='replace')
    require(r.returncode==0,f'{argv[0]} failed ({r.returncode})\n'+(s+msg)[-3500:])
    return s+msg


def tool_env():
    env=os.environ.copy()
    # Optional machine-local pointers. The portable distribution needs only
    # a Lean/mathlib environment, e.g. via lake env.
    hints=ROOT/'local.json'
    if hints.exists():
        p=json.loads(hints.read_text())
        env['PATH']=p['bin']+os.pathsep+env.get('PATH','')
        env['LEAN_PATH']=p['LEAN_PATH']
    paths=env.get('LEAN_PATH','').split(os.pathsep)
    env['LEAN_PATH']=os.pathsep.join(['.']+[str(Path(p).resolve()) for p in paths if p and p!='.'])
    return env


def tool(name,env):
    # Prefer the binaries in the active toolchain to a global installation.
    path=shutil.which(name,path=env.get('PATH'))
    require(path is not None, f'Missing {name}. Activate the requested Lean toolchain.')
    return path


def printed_root(output,name):
    # Nanoda can render a theorem's fully quantified type or display binders first.
    return re.search(r'^theorem '+re.escape(name)+r'(?=\s*[:({\[])',output,re.M) is not None


def untrusted(source,log):
    """Return the first sign of sorry or native evaluation in a compiled module, or None."""
    # Lean warns about sorry (in backticks now, in single quotes before) but says
    # nothing about native evaluation, which is read from the code instead.
    found=re.search(r"declaration uses [`']sorry[`']|\bsorryAx\b",log)
    if found is None:
        code=re.sub(r'--[^\n]*','',re.sub(r'/-.*?-/','',source,flags=re.S))
        found=re.search(r'\bnative_decide\b|\bdecide\s*\+native\b|\bLean\.ofReduce(?:Bool|Nat)\b',code)
    return found and found[0]


def compile_module(src,module,env,lean):
    """Compile one module as the pipeline does and refuse sorry or native evaluation."""
    args=[lean,'-j','2','-s','131072','-o',module+'.olean',module+'.lean']
    msg=checked_cmd(args,src,env,stdout=subprocess.PIPE)
    found=untrusted((Path(src)/(module+'.lean')).read_text(),msg)
    require(found is None,f'untrusted Lean dependency in {module}: {found}')
    return msg


def replay(src,modules,names,nanoda=True,threads=2,libraries=LIB,*,prefix=()):
    """Compile from text and export optional target definitions before the proof roots."""
    env=tool_env()
    lean=tool('lean',env)
    if nanoda:
        exporter=tool('leanexport',env)
        checker=tool('nanoda_bin',env)
    version=checked_cmd([lean,'--version'],ROOT,env,stdout=subprocess.PIPE).strip()
    out=[version]
    def compile_one(module):
        msg=compile_module(src,module,env,lean)
        print('Lean checked',module,flush=True)
        return module+'\n'+msg
    for m in libraries:
        out.append(compile_one(m))
    with ThreadPoolExecutor(max_workers=threads) as pool:
        out.extend(pool.map(compile_one,modules))
    if (src/'Pair.lean').exists():
        out.append(compile_one('Pair'))
    roots=compile_one('Claims')
    out.append(roots)
    for name in names:
        match=re.search(r"'"+re.escape(name)+r"' depends on axioms: \[([^\]]*)\]",roots)
        if match:
            require(set(match[1].split(', '))<=set(AXIOMS),'unexpected axiom in '+name)
        else:
            require("'"+name+"' does not depend on any axioms" in roots,'missing Lean audit for '+name)
    (src/'lean.log').write_text('\n'.join(out))
    info=dict(toolchain=version,allowed_axioms=AXIOMS,roots=names,lean='PASS',nanoda='NOT_REQUESTED')
    if nanoda:
        cfg=dict(use_stdin=True,num_threads=2,stack_size_bytes=67108864,
            nat_extension=True,string_extension=True,permitted_axioms=AXIOMS,
            unpermitted_axiom_hard_error=True,print_success_message=True,
            pp_declars=names,pp_to_stdout=True)
        write_json(src/'nanoda.json',cfg)
        raw=src/'proof.ndjson'
        with raw.open('wb') as f:
            checked_cmd([exporter,'Claims','--',*prefix,*names],src,env,stdout=f)
        with raw.open('rb') as f:
            info['export']=json.loads(f.readline())['meta']
        with raw.open('rb', buffering=0) as f:
            print('Nanoda checking exported declarations',flush=True)
            result=checked_cmd([checker,'nanoda.json'],src,env,stdin=f,stdout=subprocess.PIPE)
        m=re.search(r'Checked (\d+) declarations with no errors',result)
        require(m and int(m[1])>=len(names),'no Nanoda completion')
        for name in names:
            require(printed_root(result,name),'missing Nanoda root '+name)
        (src/'nanoda.log').write_text(result)
        info.update(nanoda='PASS',declarations=int(m[1]),
                    nanoda_version=checked_cmd([checker,'--help'],src,env,stdout=subprocess.PIPE).splitlines()[0])
        with raw.open('rb') as f,gzip.open(src/'proof.ndjson.gz','wb') as z:
            shutil.copyfileobj(f,z)
        raw.unlink()
    return info


def ints(xs):
    if not all(type(v) is int for v in xs):
        raise ValueError('only integer coefficients are supported')
    return '['+', '.join(str(v) for v in xs)+']'


class Emitter:
    def __init__(self,src):
        self.src=src
        self.ids=count()
        self.modules=[]
        self.details=[]

    def emit(self,p,t):
        """Return a Lean proposition and proof term for a fully covered input."""
        rule=t['rule']
        if rule=='cover':
            parts=[self.emit(x,y) for x,y in zip(p['cases'],t['children'],strict=True)]
            prop,term='True','True.intro'
            for q,e in reversed(parts):
                prop=f'({q}) ∧ ({prop})'
                term=f'(And.intro ({e}) ({term}))'
            return prop,term
        if rule=='invariant':
            labels=sorted(p['states'])
            ids={k:i for i,k in enumerate(labels)}
            seq=lambda row:ints([ids[i] for i in row])
            edges='['+', '.join(f'({ids[x]}, {ids[y]})' for x,y in p['edges'])+']'
            self.details.append({'labels':labels})
            return (f"Separated {seq(p['start'])} {seq(p['goal'])} {edges}",
                    f"separation (closed:={seq(t['closed'])}) (by decide +kernel) (by decide +kernel) (by decide +kernel)")
        if rule=='balance':
            l,n=ints(p['offset']),ints(p['product'])
            m=t['modulus']
            self.details.append(dict(rule=rule,modulus=m))
            return (f'ExcludedBalance {l} {n}',
                f'balanceRule (m:={m}) (L:={l}) (N:={n}) (by decide) (by decide +kernel)')
        if rule=='assignment':
            l,r,m,h=p['offset'],p['divisor'],p['quotient'],t['limit']
            ints([l,r,m,h])
            self.details.append(dict(rule=rule,limit=h))
            return (f'¬ Assigned {l} {r} {m}',
                f'noAssignment_sound (L:={l}) (R:={r}) (M:={m}) (H:={h}) (by decide +kernel)')
        if rule=='spread':
            from factors import emit
            tag='ProductCase'+str(next(self.ids))
            prop,text=emit(p,t,tag)
            self.modules.append(tag)
            self.details.append(dict(module=tag,**t))
            (self.src/(tag+'.lean')).write_text(text)
            return prop,tag+'.excluded'
        if rule=='ray':
            from rays import emit
            tag='SquareRay'+str(next(self.ids))
            text=emit(p['B'],p['min'],t,tag)
            self.modules.append(tag)
            self.details.append(dict(module=tag,**t))
            (self.src/(tag+'.lean')).write_text(text)
            return f"PolyExcluded [1] {ints(p['B'])} {p['min']}",tag+'.excluded'
        if rule=='divisors':
            lo=p['min']
            ints([lo])
            if abs(p['B'][0])>100000:
                raise ValueError('polynomial replay budget exceeded')
            return (f"PolyExcluded {ints(p['A'])} {ints(p['B'])} {lo}",
                    'poly_sound (by decide +kernel) (by decide +kernel)')
        if p['kind']=='power':
            a,b,c,n=(p[key] for key in ('a','b','c','n'))
            ints([a,b,c,n])
            prop=f'∀ x y : ℤ, {a}*y^2+({b}) ≠ {c}*x^{n}'
            if rule=='residue':
                m=t['modulus']
                ints([m])
                return prop,f'direct_sound (a:={a}) (b:=({b})) (c:={c}) (n:={n}) (m:={m}) (by decide) (by decide +kernel)'
            if rule=='norm' and (c,n)==(4,3):
                tag='ReductionCase'+str(next(self.ids))
                text,info=blocks(a,b,tag)
                self.modules.append(tag)
                self.details.append(dict(module=tag,**info))
                (self.src/(tag+'.lean')).write_text(text)
                return prop,tag+'.excluded'
        raise ValueError('no Lean translation for this proof rule')


def export(problems,output,nanoda=False,application=None):
    """Only supported and fully verified denials are released as IMPOSSIBLE."""
    output=Path(output).resolve()
    require(not output.exists() or (output.is_dir() and not any(output.iterdir())),
            'Choose an empty directory for fresh evidence: '+str(output))
    output.parent.mkdir(exist_ok=True,parents=True)
    evidence={key:run(p) for key,p in problems.items()}
    with redirect_stdout(io.StringIO()):
        verify(problems,evidence)
    print("Preliminary certificate checks complete",flush=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        src=Path(tmp)
        emitter=Emitter(src)
        for lib in LIB:
            shutil.copyfile(ROOT/'lean'/(lib+'.lean'),src/(lib+'.lean'))
        rows={}
        names=[]
        claims=[]
        imports=['SquareCube','Rules','Balance','Allocation']
        if application is not None:
            imports+=application.setup(src)
        for i,(key,p) in enumerate(problems.items()):
            if evidence[key]['status']!='IMPOSSIBLE':
                rows[key]=dict(status='UNKNOWN',reason='open branch')
                continue
            start=len(emitter.modules)
            pos=len(emitter.details)
            try:
                prop,proof=emitter.emit(p,evidence[key]['tree'])
            except ValueError as exc:
                rows[key]=dict(status='UNKNOWN',reason=str(exc))
                for mod in emitter.modules[start:]:
                    (src/(mod+'.lean')).unlink()
                del emitter.modules[start:]
                del emitter.details[pos:]
                continue
            name='Certified.result'+str(i)
            if application is not None:
                name,prop,proof=application.bind(key,p,prop,proof)
            names.append(name)
            claims.append(f'theorem {name} : {prop} := by\n  exact {proof}\n#print axioms {name}\n')
            rows[key]=dict(status='IMPOSSIBLE',theorem=name,statement=prop,parts=emitter.details[pos:])
        if names:
            source=''.join('import '+x+'\n' for x in imports+emitter.modules)
            source+='\nopen Adynatos\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n'
            (src/'Claims.lean').write_text(source+'\n'.join(claims))
            audit=replay(src,emitter.modules,names,nanoda)
        else:
            audit=dict(lean='NO_PROOFS',nanoda='NO_PROOFS',roots=[])
        # Verification errors above abort this transaction without releasing results.
        audit['results']=rows
        audit['modules']=emitter.modules
        write_json(src/'inputs.json',problems)
        write_json(src/'audit.json',audit)
        publish(src,output)
    for key,row in rows.items():
        print(key,row['status'],row.get('theorem',row.get('reason','')))
    return rows

def publish(src,output):
    for f in list(src.iterdir()):
        if f.suffix not in {'.lean','.json','.gz','.log'}:
            f.unlink()
    (src/'SHA256SUMS').write_text(''.join(
        hashlib.sha256(f.read_bytes()).hexdigest()+'  '+f.name+'\n'
        for f in sorted(src.iterdir()) if f.is_file()))
    if output.exists():
        output.rmdir()
    src.rename(output)


def certify(inputs,output,libraries,claims,obligations,nanoda=True):
    """Prove necessary conditions without upgrading an open parent to an exclusion."""
    output=Path(output).resolve()
    require(not output.exists() or (output.is_dir() and not any(output.iterdir())),
            'Choose an empty directory for fresh evidence: '+str(output))
    output.parent.mkdir(exist_ok=True,parents=True)
    with tempfile.TemporaryDirectory(dir=output.parent) as tmp:
        src=Path(tmp)
        for mod,path in libraries.items():
            shutil.copyfile(path,src/(mod+'.lean'))
        rows={}
        names=[]
        modules=[]
        for i,(tag,(root,statement,proof)) in enumerate(claims.items()):
            require(root not in names,'duplicate theorem')
            names.append(root)
            mod='Case'+str(i)
            modules.append(mod)
            source=''.join('import '+m+'\n' for m in libraries)
            source+='set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
            source+=f'theorem {root} : {statement} := by\n  {proof}\n'
            (src/(mod+'.lean')).write_text(source)
            rows[tag]=dict(status='PROVED',theorem=root,statement=statement)
        source=''.join('import '+m+'\n' for m in [*libraries,*modules])
        source+=''.join('#print axioms '+n+'\n' for n in names)
        (src/'Claims.lean').write_text(source)
        audit=replay(src,modules,names,nanoda,libraries=list(libraries))
        audit.update(results=rows,modules=modules)
        write_json(src/'audit.json',audit)
        write_json(src/'inputs.json',inputs)
        write_json(src/'obligations.json',obligations)
        publish(src,output)
    return audit
