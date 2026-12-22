"""Finite discovery, false certificates and a second family of input fields."""
import json
import unittest

from research.known_cubics import filtration as f, surface_global
from local_filtration import ZERO, checks, scan
from norm_characters import discover


class LocalFiltration(unittest.TestCase):
    def test_from_local_constraints_alone(self):
        data,count = f.proposed()
        self.assertEqual(len(list(discover(2,6,9,3,([],[])))),104)
        self.assertEqual(count,4)
        self.assertEqual((data['prime'],data['depth'],len(data['pairs'])),(3,18,17))
        x,y = data['pairs'][1]
        self.assertEqual((f.characters.two(*x),f.characters.six(*y)),(1,2))
        self.assertIsNone(scan(f.FIRST,f.SECOND,9,17))
        self.assertEqual(scan(f.SECOND,f.FIRST,9,18)['pairs'],
                         [(b,a) for a,b in data['pairs']])

    def test_scope(self):
        data,_ = f.proposed()
        cases = json.loads((f.local.HERE/'cases.json').read_text())
        self.assertFalse(set(f.claims(data)) & cases.keys())
        roots = surface_global.claims(data)
        self.assertEqual(set(roots) & cases.keys(),{'casselsGuy'})
        self.assertEqual(roots['casselsGuy'][1],cases['casselsGuy'])
        self.assertEqual(len(roots),7)
        self.assertIn('pairedTable 6 2 six two 3 388',surface_global.tables())

    def test_wrong_rows_or_precision(self):
        data,_ = f.proposed()
        for pairs in (data['pairs'][:-1], data['pairs'][::-1], [data['pairs'][0]]*17):
            with self.assertRaises(ValueError):
                checks(f.FIRST,f.SECOND,dict(data,pairs=pairs))
        for depth in (17,19):
            with self.assertRaises(ValueError):
                checks(f.FIRST,f.SECOND,dict(data,depth=depth))

    def test_other_primes_and_orders(self):
        # T^9=p, with a=T^3 or b=-T^3. Coordinates change sign across the two orders.
        for p in (5,7,11):
            a = (p,ZERO,ZERO,(0,1,0))
            b = (-p,ZERO,ZERO,(0,-1,0))
            for e in (1,2,3):
                result = scan(a,b,p**e,30)
                self.assertEqual((result['prime'],result['depth']),(p,9*e))
                self.assertEqual(result['pairs'][0],((1,1,0),(1,-1,0)))
                self.assertIn(f'U.clears {p**e} {9*e}',checks(a,b,result))
            self.assertIsNone(scan(a,b,3,30))
            self.assertIsNone(scan(a,(p,ZERO,ZERO,(0,-1,0)),p,30))

    def test_invalid_or_uncovered(self):
        for q in (0,1,2,4,6,15,27.0):
            self.assertIsNone(scan(f.FIRST,f.SECOND,q,40))
        with self.assertRaises(ValueError):
            scan((2,ZERO,ZERO,(0,1)),f.SECOND,9,18)
        self.assertFalse(list(discover(2,6,9,3,([],[]),local_pairs=[(ZERO,ZERO)])))


if __name__ == '__main__':
    unittest.main()
