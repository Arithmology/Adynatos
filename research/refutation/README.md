# Exhaustive refutation

Adynatos searches for a contradiction that covers every hypothetical witness. It returns no assignment. The new [Lean rule](../../lean/Refutation.lean) works for any witness type. Each application needs a proof that its observations cover that type and that its local contradictions are sound. Finding that mathematical reduction still takes work.

## Replay

From the repository root, after [installation](../../README.md#install), run

~~~sh
run=$(mktemp -d)
lake env python3 -BS research/refutation/replay.py --out "$run/proof"
lake env python3 -BS recheck.py "$run/proof"
lake env python3 -BS -m unittest -v test_refutation
~~~

The pilot exports 25 theorem roots. Check `audit.json` for their exact statements, `obligations.json` for open goals and `inputs.json` for search counts. The saved Lean sources and export allow inspection and independent Nanoda replay. No proof tool trusts Python's count of branches.

## How to use it

The [finite interface](../../engine/finite_rules.py) accepts a positive alphabet width and tests on lists of natural-number indices. Each index denotes one value from zero through width minus one. `mono` forbids a monochromatic list, `one` requires sum one, and `odd` and `even` check the sum's parity. Repeated indices preserve multiplicity. For example, a triangle cannot have a proper two-coloring.

~~~sh
run=$(mktemp -d)
echo '{"width":2,"tests":[["mono",[0,1]],["mono",[1,2]],["mono",[2,0]]]}' > "$run/triangle.json"
lake env python3 -BS engine/finite_rules.py "$run/triangle.json" --out "$run/proof"
lake env python3 -BS recheck.py "$run/proof"
~~~

The CLI returns `PROVED` after both checkers pass. With `--budget 1` the same input returns `UNKNOWN` without publishing a proof. Invalid input or a failed checker raises an error. For integer triples, the [batch search](../../theorems.py) recognizes fixed sums and products automatically. For a class of ternary cubics, [automatic reductions](../reductions/README.md) now derive the parameterized form directly from coefficients.

## What the proof checks

1. The [search](../../engine/refutation.py) probes the available observations and splits on the one with the fewest immediately open alternatives. With fixed domains it can reuse a contradiction under its sufficient assumptions. Each use is checked again on its actual path.
2. Lean recomputes the allowed choices from that path. Every choice needs a child, including choices that depend on previous decisions. An empty choice list needs the same proof of coverage as any other list. A missing child or an inapplicable contradiction invalidates the tree.
3. For a finite projection, every branch without a refutation stays in the remainder. A proof that every original witness must lie there makes refuting the remainder equivalent to refuting the original claim. Exhausting a budget provides no proof.

The tests include all 128 subsets of seven Boolean constraints, 343 represented signed triples, every residue modulo nine, an omitted child, an erased surviving residue and a contradiction deliberately reused outside its valid context.

## Complete results

The same search builds all six trees from [constraints](cases.py). The [Lean bridges](Bridges.lean) state what the constraints mean. The last column gives nearby controls left `UNKNOWN`.

| Impossibility proved | Splits | Rejection leaves | Control |
|---|---:|---:|---|
| Assign 0 or 1 to every integer four-vector with sum one on every orthogonal frame of four nonzero vectors | 553 | 554 | Only three frames imposed |
| Three-color 1 through 14 without a monochromatic $a+b=c$, allowing $a=b$ | 425 | 851 | Stop at 13 |
| Properly three-color the 11-vertex Grötzsch graph | 163 | 327 | Four colors |
| Label Petersen edges with bits so exactly one specified vertex has odd incident sum | 411 | 412 | All sums even |
| Tile a $5\times5$ board with dominoes after removing cell 7 in zero-based row-major order | 425 | 426 | Remove the center |
| Find signed integers with $a+b+c=42$ and $abc=367567200$ | 2 | 378 | Sum 30 and product 1000 |

The geometry proof checks 24 orthogonal frames from 24 generated integer directions. It suffices to contradict the restriction of any proposed assignment to those frames. For the last row, Lean derives $|a|\le716$ after permuting the least absolute factor into first position. No input bound is imposed on the three integers.

## Three cubes

Write $t=x+y+z$ and $(a,b,c)=(x+y,y+z,z+x)$. Every exact solution satisfies $a+b+c=2t$ and $3abc=t^3-k$. The [product rule](../../lean/ProductRules.lean) works with arbitrary functions $S,R$ and fixed scale $q$ in $a+b+c=S(t)$ and $qabc=R(t)$. A bound on $|R|$ bounds the least absolute factor. For each admissible signed divisor $a$, the following expression would have to be a square.

$$
(qa(S(t)-a))^2-4qaR(t)=(qa(b-c))^2
$$

Lean rules out negative values and strict gaps between consecutive squares. The pilot covers all 97 totals from $-48$ to $48$ for every target. Independently, the [projection rule](../../lean/ProjectionRules.lean) tests moduli 2 through 9 with no bound on $t$. It proves impossibility for every target congruent to 4 or 5 modulo 9. On the seven, each surviving total must satisfy $|t|>48$, $3\mid t$ and $t\equiv k\pmod 2$, along with the restrictions below.

| Target | Further necessary conditions on $t$ |
|---|---|
| 114 | $t\not\equiv2\pmod5$ and $7\nmid t$ |
| 390, 975 | $7\nmid t$ |
| 627, 732 | $t\not\equiv4\pmod5$ |
| 633 | $t\not\equiv1\pmod5$ |
| 921 | $t\not\equiv3\pmod5$ |

**All seven remain open.** Each `Checked.window…` theorem keeps the original equation in the remaining goal. The control $1^3+1^3+1^3=3$ is just outside its window $|t|\le2$. The control $(-1)^3+(-1)^3+2^3=6$ prevents exclusion even inside that window.

### Gödel and the limit of this method

For each of the seven, [`Checked.limit…`](Limit.lean) applies `survives` to the [simultaneous congruence proofs](../../pilots/three_cubes/verified/Claims.lean). **For any finite bound and any finite list of valid projection trees at positive moduli, arbitrarily large positive totals survive all those filters together.** The proof takes one common modular triple. Every checked projection must accept its total because that projection is valid for every target in the same congruence class. The total is three times the large parameter in `ThreeCubes.Passes`.

This rules out finishing by increasing those bounds or adding fixed projections alone. The survivor need only satisfy the filters. An argument using exact unbounded divisibility or another global condition remains possible. There is no inference of axiomatic independence.

## Research context

[Tseitin's Russian paper, p. 235](https://www.mathnet.ru/links/b1450a717f858d2e261c6f515ade6ac4/znsl2268.pdf#page=2) illustrates preserving the relation to the original formula through auxiliary variables. [Heule's Schur proof](https://arxiv.org/pdf/1711.08076#page=6) separates encoding, contradiction under the common assumptions for each case, and coverage. The geometry test is related to the [18-vector construction](https://arxiv.org/abs/quant-ph/9706009) and generates its own set. The graph uses the [Mycielski construction](https://mathworld.wolfram.com/MycielskiGraph.html) on a five-cycle. These are benchmarks for transfer. Their proofs do not establish completeness for arbitrary mathematical inputs.
