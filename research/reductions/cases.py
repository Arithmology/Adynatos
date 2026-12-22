"""Only expanded coefficients enter the reduction search."""
import argparse
import json
from pathlib import Path


def cases():
    targets = json.loads((Path(__file__).resolve().parents[2]/'targets.json').read_text())
    rows = {f'k{k}':[{'aaa':1,'bbb':1,'ccc':1,'':-k}] for k in targets+[3,4,5,6]}
    rows.update(
        growth=[{'abc':5,'a':-2,'b':-2,'c':-2,'':-3}],
        represented=[{'abc':5,'a':-2,'b':-2,'c':-2,'':1}],
        hiddenNorm=[{'ac':1,'':1,'bb':-34},{'c':1,'a':-1}],
        hiddenGap=[{'aac':1,'c':2,'aaaa':-1,'aa':-2,'':-1,'ab':1,'aaa':-1},{'b':1,'aa':-1}],
        hiddenProduct=[{'abc':5,'d':-2,'':-3},{'d':1,'a':-1,'b':-1,'c':-1}],
        mixed=[{'abc':5,'ab':10,'acc':5,'a':-22,'bbc':5,'bb':10,'bcc':5,
                'bc':5,'b':-14,'cc':5,'':-25,'c':-4}],
        translated=[{'aaa':1,'aab':3,'aa':3,'abb':3,'ab':6,'a':3,'bbb':2,'bb':-3,
                     'b':15,'':999999999879,'bbc':3,'bcc':3,'bc':-12,'ccc':2,
                     'cc':29994,'c':300000012}],
        solubleNorm=[{'ac':1,'':1,'bb':-2},{'c':1,'a':-1}])
    return rows


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--from-proof',type=Path,help='generate the native search batch from a checked reduction')
    args = parser.parse_args()
    batch = cases()
    if args.from_proof:
        goals = json.loads((args.from_proof/'obligations.json').read_text())
        raw = {}
        for key in batch:
            if key.startswith('k'):
                raw[key] = f'∀ x y z : ℤ, x^3+y^3+z^3={key[1:]} → False'
                if key in goals:
                    raw.update(goals[key]['branches'])
        batch = raw
    print(json.dumps(batch,indent=2))
