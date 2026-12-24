# Adynatos

Adynatos proves that an equation has no integer solutions, or that some other situation can never occur, and leaves a proof that two independent checkers accept and anyone can rebuild.

## Why Adynatos?

Suppose you believe an equation has no integer solution. Testing values never settles it. The proof usually rests on one idea: a congruence that always fails, a descent that could never stop, a factorization in a number field, or a finite set of cases that each collapse. Adynatos searches for that idea and for the mathlib lemmas that make it formal. You state the claim, not the method.

The search finds the arguments these problems need:

- **Congruences and finite case splits.** Lean checks that the cases cover every possible solution. [Exhaustive refutation](https://github.com/Porismo/Adynatos-research/blob/main/research/refutation/README.md) applies the same rule to graph colorings and orthogonal frames.
- **Descent.** [Vieta descent](benchmarks/README.md#exhaustive-arithmetic-cases), [quotient cycles](benchmarks/README.md#descent-with-variable-divisors) for negative Pell equations, [cube descent](benchmarks/README.md#descent-on-sums-of-cubes) and [forced substitutions](benchmarks/README.md#integral-descent-by-substitution).
- **Norm forms and reductions.** [Norm descents](https://github.com/Porismo/Adynatos-research/blob/main/research/known_cubics/arguments.md) and, given two supplied cancellation theorems, [paired norm search](https://github.com/Porismo/Adynatos-research/blob/main/research/known_cubics/transfer.md) bring the search to [16 of 17 cubic targets](https://github.com/Porismo/Adynatos-research/blob/main/research/known_cubics/README.md#results). [Polynomial reductions](https://github.com/Porismo/Adynatos-research/blob/main/research/reductions/README.md) are found from the coefficients alone.
- **Quadratic identities.** On a curve $y^3+a(x)y^2+b(x)y+c(x)=0$, [the identity search](docs/reference.md#quadratic-identities-on-cubic-curves) finds $HT=U^2+dV^2$ from the equation alone. It settles [21 of the 30 curves](https://github.com/Porismo/Adynatos-research/blob/main/known/open34-pairs/README.md) of the held-out test below, rerun as a known set.
- **Known theorems.** When a claim follows from mathlib, the search chains [15,627 theorems](docs/reference.md#coverage) and reports the lemmas it used.

You can check every result without trusting the search. Lean compiles each proof, and [Nanoda](https://github.com/ammkrn/nanoda_lib), a separately written kernel, replays its export. `recheck.py --rebuild` recompiles a saved proof from its sources, requires the same export byte for byte and has Lean derive each recorded statement from it. The search runs locally, with no language model or network.

Lean's [`grind` tactic](https://lean-lang.org/doc/reference/latest/The--grind--tactic/) is the natural first step for one goal in an editor, and hammers suit goals that follow from the library by first-order reasoning. Adynatos is for claims whose missing step is a number-theoretic idea, when the proof must convince someone who will not rerun your search.

**What it leaves out.** Adynatos does not look for counterexamples. **`UNKNOWN` means only that no proof was found within the limits.** The claim could be true or false. The [benchmarks](benchmarks/README.md) report what the search settles and what it leaves open, with false controls that must stay unproved. On [a held-out test](benchmarks/README.md#held-out-test-on-thirty-open-curves) of 30 curves that were open until 2026, it proved none, and neither did `grind` or `aesop`. The quadratic identity search came after that test, so its [rerun on the same curves](https://github.com/Porismo/Adynatos-research/blob/main/known/open34/README.md) is a known set, not held out.

## Demonstration

Can $x^2 + y^2$ ever be three more than a multiple of four? Every such circle misses the integer grid, however large it is. [This declaration](benchmarks/circle.json) says so in one line: `x^2+y^2=4*n+3`.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/figures/demonstration-night.svg">
  <img src="docs/figures/demonstration-paper.svg" width="480" alt="Circles whose squared radius is three more than a multiple of four. None passes through a point of the integer grid.">
</picture>

```console
$ lake env python3 -BS manifest.py verify benchmarks/circle.json --out circle-proof
{
  "valid": true,
  "binding": "against_input",
  "proved": 1,
  "unknown": 0
}
```

One proof covers all integers $x$, $y$ and $n$, not only the circles drawn. `against_input` confirms that it is about the equation you wrote. The [quickstart](#quickstart) produces it.

## Status

- **Version.** [0.1.0](lakefile.toml), no tagged release yet.
- **Maturity.** Experimental research software, actively developed.
- **Platforms.** Tested on macOS (Apple silicon) with Python 3.15.2, Lean 4.37.0, leanexport 3.1.0 and nanoda_bin 0.4.31. [Continuous integration](.github/workflows/ci.yml) runs the tests and replays every committed proof on Ubuntu 24.04. Others are unverified.
- **Maintainer.** [Mikko Kotila](https://github.com/mikkokotila), as part of [Porismo](https://github.com/Porismo).
- **Changes.** See the [changelog](CHANGELOG.md).

## Install

You need Git, Python 3.10 or later and [elan](https://lean-lang.org/install/). The checkout pins Lean, which includes leanexport and Nanoda. The last command fetches only the parts of mathlib used here.

```sh
git clone https://github.com/Porismo/Adynatos.git
cd Adynatos
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Data.Int.GCD Mathlib.Data.Int.ModEq \
  Mathlib.Data.Nat.Prime.Basic Mathlib.Data.Nat.Sqrt Mathlib.FieldTheory.Finite.Basic \
  Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.RingTheory.Int.Basic \
  Mathlib.NumberTheory.FLT.Three Mathlib.NumberTheory.FLT.Four \
  Mathlib.NumberTheory.JacobiSum.Basic Mathlib.NumberTheory.MulChar.Lemmas \
  Mathlib.Tactic.NormNum.LegendreSymbol Mathlib.Tactic.Linarith \
  Mathlib.Tactic.LinearCombination Mathlib.Tactic.Positivity Mathlib.Tactic.Ring \
  Mathlib.Algebra.Order.Ring.Abs Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.LinearAlgebra.FiniteDimensional.Basic \
  Mathlib.Algebra.Polynomial.SpecificDegree Mathlib.Combinatorics.Additive.CauchyDavenport \
  Mathlib.NumberTheory.Padics.Hensel
```

To run the engine from your own Lake package instead, require Adynatos as for [the tactic](docs/reference.md#use-the-tactic-in-lean) and install the `adynatos` command:

```sh
pip install git+https://github.com/Porismo/Adynatos.git
```

## Quickstart

Prove the claim above, then replay the saved proof. `--out` needs a new or empty directory. **Use only trusted input**, because Lean runs what it is given.

```sh
lake env python3 -BS manifest.py manifest benchmarks/circle.json --out circle-proof
lake env python3 -BS manifest.py verify benchmarks/circle.json --out circle-proof
```

The first command takes a minute or two and reports `"problem": "PROVED"`. The proof is in `circle-proof/Claims.lean`, and `audit.json` beside it lists the lemmas and the verdicts of both checkers.

## Usage

| To | Use |
| --- | --- |
| Rule out an equation or a system | `manifest.py manifest FILE --out DIR` |
| See the exact Lean statement before searching | `manifest.py compile_manifest FILE` |
| Search a batch of Lean propositions | `theorems.py --cases FILE --depth 3 --out DIR` |
| Check a saved proof again without searching | `recheck.py DIR` |
| Rebuild a saved proof from its sources and check its statements | `recheck.py --rebuild DIR` |
| Call the search from a Lean proof | [`by adynatos`](docs/reference.md#use-the-tactic-in-lean) |

Run each script with `lake env python3 -BS` from the repository root. With the package installed, `lake env adynatos manifest FILE --out DIR` runs the same script from your own Lake package, and likewise for the others. See [the reference](docs/reference.md#run-the-engine-from-your-own-package).

**Full documentation:** [Guide](docs/guide.md) · [Reference](docs/reference.md) · [All pages](docs/README.md)

## Help

- **Questions.** Ask in [GitHub Issues](https://github.com/Porismo/Adynatos/issues).
- **Bugs.** [Open an issue](https://github.com/Porismo/Adynatos/issues/new) with a minimal input, the command, your tool versions and what you expected.
- **Security.** [Write to the maintainer privately](https://mikkokotila.com/contact/). Keep sensitive details out of public issues.

## Contributing

Contributions are welcome. Missed proofs and tests that catch a wrong result are especially useful. The [contribution guide](CONTRIBUTING.md) covers the checks to run before you open a pull request.

## License

[MIT License](LICENSE) © 2026 Mikko Kotila.

## Citation

If you use Adynatos in your research, please cite it. Both forms mirror [CITATION.cff](CITATION.cff), which also feeds **Cite this repository** on GitHub. There is no DOI yet.

Kotila, M. (2026). Adynatos (Version 0.1.0) [Computer software]. https://github.com/Porismo/Adynatos

```bibtex
@software{Kotila_Adynatos_2026,
  author = {Kotila, Mikko},
  license = {MIT},
  month = dec,
  title = {{Adynatos}},
  url = {https://github.com/Porismo/Adynatos},
  version = {0.1.0},
  year = {2026}
}
```
