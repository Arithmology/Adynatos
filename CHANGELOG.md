# Adynatos changelog

What changed, newest first. Dates are those of the merge.

[README](README.md) · [Documentation](docs/README.md) · [Contributing](CONTRIBUTING.md)

## Unreleased

### 2026-12-26

- The engine now [composes reductions with its methods](docs/reference.md#composing-reductions-with-methods). A method can say what it reads of one polynomial. When no method has a step for an equation as written, the engine looks for a chain of at most two reductions to an equation that such a method takes and has not searched, and Lean checks each reduction with `linear_combination`. There are two reductions, the mirror y ↦ −y and the scaling Y = by that makes a·yⁿ monic, and the quadratic identity search is the first method to state its input. In development runs the engine proves 21 of the 30 known curves as the certificates repository of Grechuk and Go writes them, where the search alone proves 16. It proves 30 of the 61 curves of the first batch of the [second held-out test](https://github.com/Porismo/Adynatos-research/blob/main/heldout/size35-length12/README.md), where it proved 12. That batch had already been run, so the 30 are not a held-out result.
- The methods sit in a [registry](engine/registry.py), in the order the engine tries them and with what each one reads. The steps the engine found before are unchanged.

### 2026-12-25

- The [quadratic identity search](docs/reference.md#quadratic-identities-on-cubic-curves) also takes the sign of a linear H from the discriminant of the cubic in y, where no cut works because the remainder is negative on a whole side. That lets H = y − 1 settle half of y³ + xy = x⁴ + x + 4, as in the paper. Lean now reads the residue groups of H off its residues by evaluation, not `omega`, which took minutes when many residues remain.

### 2026-12-24

- The [quadratic identity search](docs/reference.md#quadratic-identities-on-cubic-curves) now proves that a linear H is positive even when completing the square leaves a remainder that is negative for some x, by showing that the curve has no integer point over those x. It also combines two identities that each settle only some residue classes modulo a power of one prime. Rerun as a [second known set](https://github.com/Porismo/Adynatos-research/blob/main/known/open34-pairs/README.md), it proves 21 of the 30 curves of the held-out test and none of their controls.
- The [quadratic identity search](docs/reference.md#quadratic-identities-on-cubic-curves) settles curves y³ + a(x)y² + b(x)y + c(x) = 0 with c of degree four by the argument of Grechuk and Go. It finds the identity HT = U² + dV² from the equation alone, and Lean checks the symbol, the residue classes and the excluded primes. Rerun as a [known set](https://github.com/Porismo/Adynatos-research/blob/main/known/open34/README.md), it proves 15 of the 30 curves of the held-out test and none of their controls.
- The project now lives at [github.com/Porismo/Adynatos](https://github.com/Porismo/Adynatos). GitHub redirects the old address.
- The README, the documentation and this changelog follow the structure shared by every Porismo project.
- The README now opens with the arguments the search finds and how to check a result without trusting the search.
- [`recheck.py --rebuild`](docs/reference.md#verify-or-rebuild) binds a saved export to its sources and to the statements in `audit.json`. Without the flag, theorem search results must also match `inputs.json`.
- Replay now refuses modules that use `sorry` or native evaluation. The previous check looked for text that Lean 4.37 never prints, so it could not fire.
- The install command fetches three more mathlib modules that the catalogue imports.
- Every pull request now runs the tests and replays every committed proof in [continuous integration](.github/workflows/ci.yml).
- Other Lake packages can now require Adynatos and `import Adynatos` to use [the tactic](docs/reference.md#use-the-tactic-in-lean). Its Lean modules moved into `lean/`, and the module once named `Adynatos` is now `SquareCube`.
- The research, the three-cubes pilot and their saved proofs moved to [Adynatos-research](https://github.com/Porismo/Adynatos-research), which pins the Adynatos commit they ran on. This repository keeps the engine, its tests, the benchmarks and two [saved proofs](examples/README.md). Its tracked files shrink from 77 MB to under 5 MB.
- Theorem search finds the Lean prerequisites of its two norm laws in `lean/`, so it no longer imports research code.
- `recheck.py` and `catalogue.py --replay` now need the folder to check. Their defaults pointed at evidence that moved.
- `pip install git+https://github.com/Porismo/Adynatos.git` installs the `adynatos` command, which runs the engine from any Lake package that requires Adynatos. See [Run the engine from your own package](docs/reference.md#run-the-engine-from-your-own-package).
- The [benchmarks](benchmarks/README.md#held-out-test-on-thirty-open-curves) report a held-out test on 30 curves that were open until 2026, frozen before its one run. Adynatos proved none of them, and neither did `grind` or `aesop`.

### 2026-12-22

- [Paired norm reductions](https://github.com/Porismo/Adynatos-research/blob/main/research/known_cubics/transfer.md) add three automatic exclusions using supplied field laws. The [one-place repair](https://github.com/Porismo/Adynatos-research/blob/main/research/known_cubics/arguments.md#a-direct-test-of-the-affine-claim-at-71) only tests the scope of an obstruction.

- [Norm descent and power substitutions](https://github.com/Porismo/Adynatos-research/blob/main/research/known_cubics/arguments.md) give five additional certified exclusions on the frozen cubic benchmark. [Paired characters](https://github.com/Porismo/Adynatos-research/blob/main/research/known_cubics/README.md#what-the-remaining-cases-taught-us) also produce necessary prime conditions. A conditional result cannot close the parent claim.

- [Polynomial reductions](https://github.com/Porismo/Adynatos-research/blob/main/research/reductions/README.md) add automatic discovery, checked open cases and recomposition. A separate theorem covers both signs of all seven modular relaxations.

- [Exhaustive refutation](https://github.com/Porismo/Adynatos-research/blob/main/research/refutation/README.md) adds a common proof tree, a finite constraint interface and signed sum-product search. The [limit theorem](https://github.com/Porismo/Adynatos-research/blob/main/research/refutation/Limit.lean) checks why finite parameter windows and fixed residue projections together leave all seven cube targets open.

### 2026-12-20

- [Exhaustive arithmetic cases](benchmarks/README.md#exhaustive-arithmetic-cases) adds checked case discovery, intersection and reuse of exclusions. The [cube pilot](https://github.com/Porismo/Adynatos-research/blob/main/pilots/three_cubes/README.md#what-must-every-solution-satisfy) derives a coprime factorization for at least one pair in every solution.
- [Eliminating tangent directions](https://github.com/Porismo/Adynatos-research/blob/main/pilots/three_cubes/README.md#which-tangent-moves-survive) uses exact division to derive a finite divisor test. It excludes all 49 tested normals on three levels and leaves the seven representation problems open.
- [Descent with variable divisors](benchmarks/README.md#descent-with-variable-divisors) proved six of nine selected claims. The [tangent pilot](https://github.com/Porismo/Adynatos-research/blob/main/pilots/three_cubes/README.md#integral-tangent-moves) checks exact nonlinear moves and a necessary displacement condition.

### 2026-12-19

- [Forced substitutions](benchmarks/README.md#integral-descent-by-substitution) added integer descent for higher-degree equations. The [cubic pilot](https://github.com/Porismo/Adynatos-research/blob/main/pilots/three_cubes/README.md#global-descent) checks two limits of descent.
- [Cooperative search](https://github.com/Porismo/Adynatos/pull/5) added checked quadratic descent, case splits and proof reuse.
- [Equality propagation and premise ranking](https://github.com/Porismo/Adynatos/pull/4) added shared residue assignments and a [held-out comparison](docs/reference.md#compare-proof-coverage).
- [Global cofactor bounds](https://github.com/Porismo/Adynatos/pull/3) strengthened a necessary condition in the three-cubes pilot. [The pilot results](https://github.com/Porismo/Adynatos-research/blob/main/pilots/three_cubes/README.md#global-cofactor-test) show what the new test rules out and where it falls short.
- [Intermediate premises and modular contradictions](https://github.com/Porismo/Adynatos/pull/1) added backward search for missing premises and a Lean checker for disjoint integer residues.
- [Initial import](https://github.com/Porismo/Adynatos/commit/d78a5e1f7a1572540343c5f673f85773e4c71a33) included the theorem engine, proof catalogue, structured arithmetic certificates and three-cubes pilot.

[Full commit history](https://github.com/Porismo/Adynatos/commits/main/)
