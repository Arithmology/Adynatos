import json
from math import isqrt
import shutil
import subprocess
import tempfile
import unittest

from pilots.three_cubes.global_bound import ROOT, pilot
from heights import cancel, gap_proof, search
from leanpipe import tool_env


class HeightTests(unittest.TestCase):
    def test_exact_cancellation(self):
        for poly in ([0], [1, -3, 5], [0, 0, 0, 1], [1, 0, -2, 0, 3, 5]):
            for slope in (-3, 1, 2, 5):
                for power in (1, 2, 3):
                    f, q, r = cancel(poly, slope, power)
                    self.assertTrue(all(i < power for i, j in r))
                    for s, x in [(-3, 2), (0, 0), (1, 5), (7, -1)]:
                        def value(terms):
                            return sum(c*s**i*x**j for (i,j),c in terms.items())
                        lhs = f*sum(c*s**i for i,c in enumerate(poly))
                        self.assertEqual(lhs, (slope*s+x)**power*value(q) + value(r))

    def test_missing_gap(self):
        # At s=5, x=1, K=17 the remainder 3*s*x²+2*x³-K vanishes.
        self.assertIsNone(search([0,0,0,1], 1, 1, 17, 5, 1, 2, 4))
        self.assertIsNone(search([1,0,0,1], 1, 1, 17, 5, 1, 2, 4))

    def test_strict_improvement(self):
        # Isolate the cofactor comparison. Other rules can also reject these totals.
        cases = [(-1926,10), (-1740,10), (-1629,8), (-1407,8), (-5172,20),
                 (2451,10), (-1689,8)]
        targets = json.loads((ROOT/'targets.json').read_text())
        for k, (total, m) in zip(targets, cases, strict=True):
            s = abs(total)
            p, rem = divmod(abs(total**3-k), 3*m)
            self.assertEqual(rem, 0)
            self.assertTrue(p>m and all(p%d for d in range(2, isqrt(p)+1)))
            self.assertTrue(2<m and s<51*m*m)
            self.assertLessEqual(m*p, 2*m*(m+1)*(2*s+2*m)**2)
            self.assertGreater(s**3, pilot(k)['C']*m**4)

    @unittest.skipUnless(shutil.which('lean', path=tool_env()['PATH']), 'requires Lean')
    def test_unrelated_certificate(self):
        # The offset is 3*s and N=s³-K. This family includes s=3, a=1, b=2, K=3.
        cert = search([0,0,0,1], 3, 1, 3, 3, 1, 2, 4)
        head = f"""import Height
example : ∀ s N K x t : ℤ, 3≤s → s^3-K=N → (K=3 ∨ K= -3) →
    0<x → x≤s → t∣3*s+x → t^2∣N → t^2≤{cert['H']}*s*x^2 := by
"""
        with tempfile.TemporaryDirectory() as tmp:
            env = tool_env()
            for name in ['Reduction', 'Sieve', 'Rules', 'Spread', 'Height']:
                shutil.copy(ROOT/'lean'/(name+'.lean'), tmp)
                subprocess.run(['lean', '-o', name+'.olean', name+'.lean'], cwd=tmp,
                               env=env, check=True, stdout=subprocess.PIPE)
            for delta in [0, 1]:
                candidate = dict(cert, multiplier=cert['multiplier']+delta)
                source = head + '  ' + gap_proof(candidate, 3).replace('\n', '\n  ')
                proc = subprocess.run(['lean', '--stdin'], input=source, cwd=tmp, env=env,
                                      text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                self.assertEqual(proc.returncode == 0, delta == 0, proc.stdout)
                if delta:
                    self.assertIn('ring failed', proc.stdout)


if __name__ == '__main__':
    unittest.main()
