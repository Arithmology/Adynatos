"""Regression tests for the primitive tangent and binary factor certificates."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from theorems import ROOT, tool_env
from leanpipe import certify
import tangent
import tangent_cover as cover


class CoverTests(unittest.TestCase):
    def test_partition(self):
        for k,n in zip(json.loads((ROOT/'targets.json').read_text()),[0,0,9,6,0,10,1],strict=True):
            trial = cover.search(k)
            left,blocked = set(trial['remaining']),set(trial['blocked'])
            self.assertEqual(len(left),n,k)
            self.assertFalse(left & blocked)
            self.assertEqual(left|blocked,{h for h in tangent.axes(2) if sum(h)%3==0})
        self.assertEqual(left,{(1,1,1)})

    def test_primitive_pair(self):
        for r,s in [(0,1),(0,-2),(2,2),(2,-1)]:
            q,linear = cover.factor(r,s)
            elim = cover.eliminate(q,r,s)
            for u,v in [(3,-2),(0,1),(1,0),(-2,-5)]:
                w = r*u+s*v
                def evaluate(poly):
                    return sum(x*u**i*v**(len(poly)-1-i) for i,x in enumerate(poly))
                self.assertEqual(evaluate(q)*(linear[0]*u+linear[1]*v if linear else 1),
                                 u**3+v**3+w**3)
                for i,col in enumerate(zip(*elim['matrix'])):
                    self.assertEqual(evaluate(q)*evaluate(col[:3])+u*v*w*evaluate(col[3:]),
                                     elim['scale']*u**i*v**(len(col)-1-i))
        self.assertIsNone(cover.eliminate(cover.factor(-1,-1)[0],-1,-1))

    def test_real_moves(self):
        for k,x,y in [(750,(-5,-5,10),(7,7,4)),(867,(-11,1,13),(10,-5,-2)),
                      (190,(6,-3,1),(4,5,1))]:
            step = tangent.descend((1,1,1),x)
            self.assertEqual(tangent.form((1,1,1),x),k)
            self.assertEqual(step['image'],y)
            self.assertIn(step['normal'],cover.search(k)['remaining'])

    def test_incomplete_search(self):
        self.assertIsNone(cover.claim('NoCut',cover.search(114,moduli=())))
        self.assertTrue(cover.search(732,moduli=(27,))['remaining'])
        self.assertNotIn((1,1,1),cover.search(975)['blocked'])
        self.assertNotIn(6,cover.cube_project(13,975))
        self.assertEqual(cover.cube_project(13,13**3),[])
        with self.assertRaises(ValueError):
            cover.search(0)
        with self.assertRaises(ValueError):
            cover.search(114,moduli=(1,))


ENV = tool_env()
LIBS = {m:ROOT/'lean'/(m+'.lean') for m in ['AdynatosCatalogue','AdynatosResidues']}
LIBS.update({m:ROOT/'lean'/(m+'.lean') for m in ['Jump','Tangent','TangentCover']})


@unittest.skipUnless(all(shutil.which(x,path=ENV['PATH']) for x in
                         ('lean','leanexport','nanoda_bin')), 'requires both proof checkers')
class CoverProofTests(unittest.TestCase):
    def test_checked_cover(self):
        trial = cover.search(114)
        tag,prop,proof = cover.claim('Trial.no_moves',trial)
        self.assertTrue(prop.endswith(' 2 []'))
        with tempfile.TemporaryDirectory() as tmp:
            a = certify(trial,Path(tmp)/'proofs',LIBS,{'trial':(tag,prop,proof)},{})
            self.assertEqual((a['lean'],a['nanoda']),('PASS','PASS'))

    def test_changed_certificate(self):
        trial = cover.search(114)
        # One falsely excluded normal and one deliberately altered Bézout identity.
        with tempfile.TemporaryDirectory() as tmp:
            for mod,path in LIBS.items():
                shutil.copy(path,tmp)
                subprocess.run(['lean','-o',mod+'.olean',mod+'.lean'],cwd=tmp,env=ENV,check=True)
            def reject(data,expected):
                _,prop,proof = cover.claim('Trial.bad',data)
                src = ('import TangentCover\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
                       'example : '+prop+' := by\n  '+proof+'\n')
                result = subprocess.run(['lean','--stdin'],text=True,input=src,cwd=tmp,
                                        env=ENV,capture_output=True)
                self.assertNotEqual(result.returncode,0)
                self.assertIn(expected,result.stdout)
            reject(dict(trial,blocked=trial['blocked']+[(0,0,1)]),'decide')
            next(p for p in trial['plans'] if 'elim' in p)['elim']['matrix'][0][0] += 1
            reject(trial,'unsolved goals')


if __name__ == '__main__':
    unittest.main()
