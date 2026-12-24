# Adynatos

Adynatos helps Lean users prove that hypotheses contradict one another by chaining theorems from mathlib.

## Why Adynatos?

Use Adynatos when you can state what should be impossible but don’t know which lemmas will prove it. Lean’s [`grind` tactic](https://lean-lang.org/doc/reference/latest/The--grind--tactic/) is a natural first step for a single goal in the editor. Adynatos can search a batch of claims against [15,627 mathlib theorems](REFERENCE.md#coverage), report which lemmas it used and save proofs for independent checking with Nanoda.

Search runs locally without a language model or network access. It does not look for counterexamples. **`UNKNOWN` means the search found no proof within its limits.** The claim could be true or false.

Adynatos can also [build an exhaustive refutation](research/refutation/README.md). Lean checks that the cases cover every hypothetical witness and that each case ends in a contradiction. The same proof rule handles graph coloring, orthogonal frames and signed integer equations.

For polynomial equations, Adynatos can [discover a reduction](research/reductions/README.md) directly from coefficients. It checks which cases remain and can pass those cases back to theorem search. It can also [combine exact division and a square test](research/coupled/README.md) using the same unknown divisor.

Adynatos can also [discover norm descents and transport power equations](research/known_cubics/arguments.md). The search supplies a candidate change of variables, finite tables and bounds. Lean checks the implication from the original equation and the coverage of the finite checks.

[Paired norm search](research/known_cubics/transfer.md) discovers integral changes of variables using two supplied cancellation theorems. This brings automatic search to [16 of 17 cubic targets](research/known_cubics/README.md#results). All seven represented controls remain UNKNOWN. The [equation at 71](research/known_cubics/arguments.md#a-direct-test-of-the-affine-claim-at-71) remains undecided here.

## Demonstration

Can two even natural numbers have an odd sum? `Even.add` proves the sum is even. Given the assumption that the sum is odd, `Nat.not_even_iff_odd.mpr` proves it cannot be even. The [quickstart](#quickstart) produces this proof in `Claims.lean`.

```lean
theorem AdynatosClaim_even_odd : ∀ a b : ℕ, Even a → Even b → Odd (a+b) → False :=
  fun a b a_1 a_2 a_3 => Nat.not_even_iff_odd.mpr a_3 (Even.add a_1 a_2)
```

## Status

Adynatos is experimental research software maintained by [Mikko Kotila](https://github.com/mikkokotila). The [package version](lakefile.toml) is 0.1.0. There are no tagged releases. See the [changelog](REFERENCE.md#changelog).

The commands below were tested on macOS (Apple silicon) with Python 3.15.2, Lean 4.37.0, leanexport 3.1.0 and nanoda_bin 0.4.31. Other platforms are unverified.

## Install

You need Git, access to this repository, Python 3.10 or later and [Elan](https://lean-lang.org/install/) on your `PATH`. Lake uses the [pinned Lean toolchain](lean-toolchain), which includes leanexport and Nanoda. These commands fetch the pinned mathlib revision and cache just the imports used here and their dependencies.

```sh
git clone https://github.com/Arithmology/Adynatos.git
cd Adynatos
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get Mathlib.Data.Int.GCD Mathlib.Data.Int.ModEq \
  Mathlib.Data.Nat.Prime.Basic Mathlib.Data.Nat.Sqrt Mathlib.FieldTheory.Finite.Basic \
  Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.RingTheory.Int.Basic \
  Mathlib.NumberTheory.FLT.Three Mathlib.NumberTheory.FLT.Four \
  Mathlib.NumberTheory.JacobiSum.Basic Mathlib.NumberTheory.MulChar.Lemmas \
  Mathlib.Tactic.NormNum.LegendreSymbol \
  Mathlib.Tactic.Linarith \
  Mathlib.Tactic.LinearCombination Mathlib.Tactic.Positivity Mathlib.Tactic.Ring \
  Mathlib.Algebra.Order.Ring.Abs Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.LinearAlgebra.FiniteDimensional.Basic \
  Mathlib.Algebra.Polynomial.SpecificDegree Mathlib.Combinatorics.Additive.CauchyDavenport \
  Mathlib.NumberTheory.Padics.Hensel
```

## Declare a problem

Write a [version 1 manifest](REFERENCE.md#problem-manifests) in JSON or YAML. For example, can $x^2-34y^2=-1$ hold for integers? Give Adynatos the equation and ask it to rule out every solution.

```sh
run=$(mktemp -d)
cat > "$run/pell.json" <<'JSON'
{
  "version": 1,
  "unknowns": {"x": "integer", "y": "integer"},
  "constraints": ["x^2-34*y^2=-1"],
  "goal": {"impossible": true}
}
JSON
python3 -BS manifest.py compile_manifest "$run/pell.json"
lake env python3 -BS manifest.py manifest "$run/pell.json" --out "$run/proof"
lake env python3 -BS manifest.py verify "$run/pell.json" --out "$run/proof"
```

The first command shows the variable mapping and the exact Lean statement. Check it against your question. Search returns `PROVED` or `UNKNOWN`. Successful replay reports `valid: true` and `binding: against_input`. For a positive assertion, use the [even sum example](benchmarks/even.yaml). See the [100 previously solved problems](benchmarks/README.md#one-hundred-impossibility-problems) for the limits of the search.

## Quickstart

Run from the repository root. **Use only trusted input.** Lean elaborates the strings in the JSON file as code.

```sh
run=$(mktemp -d)
printf '%s\n' '{"even_odd":"∀ a b : ℕ, Even a → Even b → Odd (a+b) → False"}' > "$run/cases.json"
lake env python3 -BS theorems.py --cases "$run/cases.json" --depth 3 --out "$run/proof"
```

```text
Searching 1 claims
Lean checked Claims
Nanoda checking exported declarations
1 PROVED, 0 UNKNOWN.
```

Run `cat "$run/proof/Claims.lean"` to read the proof. The adjacent `audit.json` lists the lemmas, search depth and both checkers’ verdicts.

## Usage

Run the [24 example claims](theorem_cases.json), then ask Nanoda to check the saved export again without repeating the search. Expect `20 PROVED, 4 UNKNOWN.` The [four counterexamples](counterexamples/Claims.lean) were proved separately.

```sh
run=$(mktemp -d)
lake env python3 -BS theorems.py --cases theorem_cases.json --depth 3 --out "$run/batch"
lake env python3 -BS recheck.py "$run/batch"
```

- `--cases` takes a JSON object mapping names to Lean propositions. To prove an implication, supply the premises and the negation of the conclusion as hypotheses leading to `False`.
- `--facts` accepts a trusted local structured proof bundle. Adynatos rechecks the export and recompiles its proofs before using them.
- `--depth` sets the maximum number of rounds. The default is three. Each round can use facts derived in earlier rounds.
- `--out` needs a new or empty directory. If every result is `UNKNOWN`, there is no proof to replay.

The [cooperative search examples](benchmarks/README.md) include [integer descent beyond quadratics](benchmarks/README.md#integral-descent-by-substitution), case splits and the reuse of verified arithmetic proofs. Search runs locally with Lean’s `grind` tactic. The [reference](REFERENCE.md) covers the Lean tactic, search limits, certificate checks and catalogue. The [sum of three cubes pilot](pilots/three_cubes/README.md) is one application. It rules out a class of modular arguments and leaves all seven unrestricted cases open. A [separate benchmark](research/known_cubics/README.md) tests the same engine on weighted cubics, classical impossibility theorems and represented controls. Its [source audit](research/known_cubics/arguments.md#three-equations-with-a-prime-parameter) explains why one published family needs further scrutiny.

## Help

- **Questions** — Ask in [GitHub Issues](https://github.com/Arithmology/Adynatos/issues).
- **Bugs** — [Open an issue](https://github.com/Arithmology/Adynatos/issues/new) with a minimal input, the command, tool versions and the result you expected and observed.
- **Security** — [Open an issue](https://github.com/Arithmology/Adynatos/issues/new) asking for private contact. Include no sensitive details. Share the report only once a private channel is established.

## Contributing

Contributions are welcome, especially small examples of missed proofs and tests that catch incorrect results. See the [contribution guide](CONTRIBUTING.md).

## License

[MIT License](LICENSE)

## Citation

If you use Adynatos in your research, please cite the software. The reference and BibTeX below come from [CITATION.cff](CITATION.cff). No DOI is listed for this version.

Kotila, M. (2026). Adynatos (Version 0.1.0) [Computer software]. https://github.com/Arithmology/Adynatos

```bibtex
@software{Kotila_Adynatos_2026,
author = {Kotila, Mikko},
license = {MIT},
month = dec,
title = {{Adynatos}},
url = {https://github.com/Arithmology/Adynatos},
version = {0.1.0},
year = {2026}
}
```
