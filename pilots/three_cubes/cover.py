"""Check which tangent planes can still contain an exact integral move."""
import argparse
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'engine'))
from leanpipe import certify, require
import tangent_cover


def submit(ks, out):
    libs = {m:ROOT/'lean'/(m+'.lean') for m in ['AdynatosCatalogue','AdynatosResidues']}
    libs.update({m:ROOT/'lean'/(m+'.lean') for m in ['Jump','Tangent','TangentCover']})
    inputs, claims, goals = {}, {}, {}
    for k in ks:
        key = str(k)
        trial = tangent_cover.search(k)
        result = tangent_cover.claim(f'SignedCubes.cover_{k}',trial)
        require(result,f'no certified exclusions found for {k}')
        inputs[key],claims[key] = trial,result
        goals[key] = dict(status='UNKNOWN',theorem=result[0],
                          reason='restrictions on moves do not exclude solutions')
        print(k,'UNKNOWN',len(trial['blocked']),'excluded,',len(trial['remaining']),'left',flush=True)
    audit = certify(inputs,out,libs,claims,goals)
    print(audit['lean'],audit['nanoda'],audit['declarations'],'declarations')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    args = parser.parse_args()
    submit(json.loads((ROOT/'targets.json').read_text()),args.out)
