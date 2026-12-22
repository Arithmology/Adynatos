"""Search only for refutations. Python proposes trees; Lean checks the supplied rules."""
from collections import deque
from dataclasses import dataclass


@dataclass(frozen=True)
class Leaf:
    reason: int


@dataclass(frozen=True)
class Split:
    key: int
    children: tuple


@dataclass(frozen=True)
class Attempt:
    tree: object
    probes: int
    reason: str
    reused: int
    pruned: int


class _Stop(Exception):
    pass


def discover(keys, choices, reject, *, budget=100000, support=None):
    """Split the observation with the fewest unrefuted children first.

    choices(context, key) supplies a finite ordered cover, or None when
    unavailable. reject(context) supplies a local contradiction index, or
    None. For fixed domains support(j) lists the observations used by
    contradiction j. Their union, minus the split key, is sufficient to
    reuse a subtree. Each reuse is fully replayed in the new context.
    Without this hint we keep every dependency, including dynamic domains.
    An open branch aborts the draft. No witness is returned.
    """
    if type(budget) is not int or budget<0:
        raise ValueError('expected a nonnegative probe budget')
    keys = tuple(keys)
    if any(type(k) is not int or k<0 for k in keys) or len(set(keys))!=len(keys):
        raise ValueError('expected distinct natural observation keys')
    probes = reused = pruned = 0
    learned = deque(maxlen=64)

    def probe(ctx):
        nonlocal probes
        if probes>=budget:
            raise _Stop('budget')
        probes += 1
        reason = reject(ctx)
        if reason is None:
            return None
        if type(reason) is not int or reason<0:
            raise ValueError('expected a natural contradiction index')
        return Leaf(reason),frozenset(ctx if support is None else support(reason))

    def visit(ctx,remaining):
        nonlocal reused,pruned
        for facts,proof in learned:
            if all(ctx.get(k)==v for k,v in facts):
                reused += 1
                return proof
        best = None
        for key in remaining:
            options = choices(ctx,key)
            if options is None:
                continue
            rows = []
            live = 0
            for value in options:
                if type(value) is not int:
                    raise ValueError('expected integer observations')
                child = probe({**ctx,key:value})
                rows.append((value,child))
                live += child is None
                if best and live>best[0]:
                    break
            else:
                if best is None or live<best[0]:
                    best = live,key,rows
                if live==0:
                    break
        if best is None:
            raise _Stop('uncovered branch')
        _,key,rows = best
        rest = tuple(k for k in remaining if k!=key)
        children = []
        needs = set(ctx) if support is None else set()
        for value,closed in rows:
            proof,used = closed or visit({**ctx,key:value},rest)
            if key not in used:
                pruned += 1
                return proof,used
            children.append(proof)
            needs.update(used)
        needs.discard(key)
        result = Split(key,tuple(children)),frozenset(needs)
        if support is not None and len(needs)<len(ctx):
            learned.appendleft((tuple((k,ctx[k]) for k in sorted(needs)),result))
        return result

    try:
        tree,_ = probe({}) or visit({},keys)
        return Attempt(tree,probes,'candidate',reused,pruned)
    except _Stop as e:
        return Attempt(None,probes,str(e),reused,pruned)


def render(tree):
    """Only proof structure and natural numbers cross the code boundary."""
    if isinstance(tree,Leaf) and type(tree.reason) is int and tree.reason>=0:
        return f'(.leaf {tree.reason})'
    if isinstance(tree,Split) and type(tree.key) is int and tree.key>=0:
        return f'(Adynatos.Refutation.split {tree.key} ['+','.join(map(render,tree.children))+'])'
    raise ValueError('no complete refutation')


def counts(tree):
    if isinstance(tree,Leaf):
        return 0,1
    if isinstance(tree,Split):
        parts = [counts(t) for t in tree.children]
        return 1+sum(s for s,_ in parts),sum(n for _,n in parts)
    return 0,0


def project(key,values,attempt):
    """Retain every unproved branch. The kernel recomputes the complement."""
    keep,children = [],[]
    for value in values:
        result = attempt(value)
        if result.tree is None:
            keep.append(value)
        else:
            children.append(result.tree)
    return keep,Split(key,tuple(children))
