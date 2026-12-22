import unittest

from research.known_cubics import characters as audit
from norm_characters import coordinates, discover, kernel
from pure_order import norm, paired_lifts


class NormCharacters(unittest.TestCase):
    def test_linear_constraints(self):
        basis = list(kernel([(1,2,0),(2,1,0),(0,1,1)],3))
        self.assertEqual(basis,[[2,2,1]])
        with self.assertRaises(ValueError):
            coordinates(3,1)
        self.assertFalse(list(discover(6,2,2,2,paired_lifts(6,2,3,31))))

    def test_transfer(self):
        audit.check_discovery(2,10,15,5,3,599,audit.plane,audit.derivative)
        audit.check_discovery(6,2,3,3,9,388,audit.six,audit.two)
        audit.cassels_guy()

    def test_equal_norm_alone_is_insufficient(self):
        a,b = (25,-23,10),(31,0,0)
        self.assertEqual(norm(2,*a),31**3)
        self.assertEqual(norm(10,*b),31**3)
        self.assertNotEqual((audit.plane(*a)+audit.derivative(*b))%3,0)
        x,y,z = a
        adj = (x*x-2*y*z,2*z*z-x*y,y*y-x*z)
        self.assertTrue(all(v%31==0 for v in adj))
