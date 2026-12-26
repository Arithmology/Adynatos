"""The search methods in the order the engine tries them, and what each one reads.

A method reads the record of one claim: the polynomials of its integer equations, and for
some methods the divisibility hypotheses, the norm laws or a list that keeps its failed
attempts. It gives a seed: the polynomial it refutes, the binders the step applies to and
a plan that its `emit` turns into a Lean proof of `∀ variables, equation → False`.

A method whose search depends on one polynomial alone can say what it reads of it. `view`
returns that reading, or None for a polynomial the method does not take, and `key` gives
two readings the same name when the search treats them alike. The reductions in
compose.py are aimed at these types.
"""
from dataclasses import dataclass
from typing import Callable, Optional

import conic
import coupled
import cube_descent
import cubic
import dilation
import divisor_cover
import eliminate
import exhaustive
import forced
import integrality
import jump
import norm_factor
import paired_forms
import power_cover
import power_gap
import power_transport
import product_rules
import pure_order
import quadratic_divisor
import quadratic_gap
import quadratic_identity
import quotient
import reductions
import root_obstruction
import split_norm
import square_tail


@dataclass(frozen=True)
class Method:
    name: str
    module: object
    reads: str = ''                    # beyond the polynomials: 'trace', 'divides' or 'laws'
    view: Optional[Callable] = None    # polynomial -> what the search reads of it, or None
    key: Optional[Callable] = None     # reading -> a name shared by searches that are alike

    def find(self, record, traces=None, laws=None):
        """The seed of this method for one record, or None."""
        polynomials = record['polynomials']
        if self.reads == 'trace':
            trace = []
            seed = self.module.discover(polynomials, trace)
            if trace and traces is not None:
                traces.setdefault(self.name, {})[record['id']] = trace
            return seed
        if self.reads == 'divides':
            return self.module.discover(polynomials, record['divides'])
        if self.reads == 'laws':
            return self.module.discover(polynomials, laws)
        return self.module.discover(polynomials)


METHODS = (
    Method('jump', jump),
    Method('dilation', dilation, 'trace'),
    Method('quotient', quotient, 'divides'),
    Method('exhaustive', exhaustive, 'trace'),
    Method('forced', forced),
    Method('square_tail', square_tail),
    Method('power_gap', power_gap),
    Method('quadratic_divisor', quadratic_divisor),
    Method('norm_factor', norm_factor),
    Method('power_cover', power_cover),
    Method('quadratic_gap', quadratic_gap),
    Method('root_obstruction', root_obstruction),
    Method('cubic', cubic),
    Method('integrality', integrality, 'divides'),
    Method('cube_descent', cube_descent),
    Method('power_transport', power_transport),
    Method('split_norm', split_norm),
    Method('pure_order', pure_order),
    Method('product_rules', product_rules),
    Method('conic', conic),
    Method('reductions', reductions, 'trace'),
    Method('eliminate', eliminate),
    Method('divisor_cover', divisor_cover),
    Method('coupled', coupled),
    Method('paired_forms', paired_forms, 'laws'),
    Method('quadratic_identity', quadratic_identity,
           view=quadratic_identity.curve, key=lambda found: quadratic_identity.search_key(found[3])),
)
BY_NAME = {method.name: method for method in METHODS}
TYPED = tuple(method for method in METHODS if method.view)


def first(record, traces, laws):
    """The first method with a seed for this record, in order, and the seed.

    A power gap whose plan is marked `nonneg` gives way to a power cover when one exists.
    """
    for method in METHODS:
        seed = method.find(record, traces, laws)
        if seed is None:
            continue
        if method is BY_NAME['power_gap'] and seed['plan']['nonneg']:
            full = power_cover.discover(record['polynomials'])
            if full:
                return BY_NAME['power_cover'], full
        return method, seed
    return None, None
