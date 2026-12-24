# Adynatos

Adynatos proves that a set of conditions can never hold together, by chaining mathlib theorems into a contradiction that Lean and Nanoda check, for people who can say what should be impossible but not why.

## Why Adynatos?

Suppose you believe an equation has no solution. Testing values never settles it, and a proof needs the right lemmas in the right order. Adynatos is for Lean users and researchers who can state the impossible situation and want the search for those lemmas done for them.

Lean's [`grind` tactic](https://lean-lang.org/doc/reference/latest/The--grind--tactic/) is the natural first step for one goal in an editor. Adynatos takes a batch of claims or a plain equation, searches [15,627 mathlib theorems](docs/reference.md#coverage), reports which lemmas it used and saves each proof so that a second checker can replay it.

**What it leaves out.** Adynatos does not look for counterexamples, and it uses no language model or network while it searches. **`UNKNOWN` means only that no proof was found within the limits.** The claim could be true or false.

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

Run each script with `lake env python3 -BS` from the repository root.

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
