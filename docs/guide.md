# Adynatos guide

State a claim, read a result and choose between the kinds of search.

[README](../README.md) · [Documentation](README.md) · [Guide](guide.md) · [Reference](reference.md)

## Find a task

| To | See |
| --- | --- |
| Rule out an equation or a system | [Declare a problem](#declare-a-problem) |
| Prove an implication | [Prove a statement](#prove-a-statement) |
| Search many Lean propositions at once | [Search a batch of claims](#search-a-batch-of-claims) |
| Know what a result means | [Read a result](#read-a-result) |
| Check a proof without searching again | [Replay a saved proof](#replay-a-saved-proof) |
| Pick a method for a polynomial equation | [Choose a kind of search](#choose-a-kind-of-search) |
| Use the search inside a Lean proof | [The tactic](reference.md#use-the-tactic-in-lean) |

Run every command from the repository root. **Use only trusted input.** Lean elaborates the strings it is given as code.

## Declare a problem

Write a [version 1 declaration](reference.md#problem-manifests) in JSON or YAML. Can $x^2 - 34y^2 = -1$ hold for integers? Give the equation and ask Adynatos to rule out every solution.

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

The first command shows how each variable was read and the exact Lean statement. Check it against your question before you search. The second reports `PROVED` or `UNKNOWN`. The third replays the proof and reports `valid: true` and `binding: against_input`.

## Prove a statement

A positive claim is refuted in reverse: Adynatos assumes the conclusion fails and looks for a contradiction. Use `goal: {prove: "formula"}` with the premises as constraints. The [even sum example](../benchmarks/even.yaml) proves that the sum of two even numbers is even.

## Search a batch of claims

`theorems.py` reads a JSON object that maps names to Lean propositions. State each claim as hypotheses leading to `False`. To prove an implication, supply its premises and the negation of its conclusion.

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

The repository holds [24 example claims](../theorem_cases.json). Expect `20 PROVED, 4 UNKNOWN.` The [four counterexamples](https://github.com/Porismo/Adynatos-research/blob/main/counterexamples/Claims.lean) were proved separately.

```sh
run=$(mktemp -d)
lake env python3 -BS theorems.py --cases theorem_cases.json --depth 3 --out "$run/batch"
```

| Option | Meaning |
| --- | --- |
| `--cases FILE` | The claims, as a JSON object of names and propositions |
| `--depth N` | The most rounds of search, three by default. Each round can use facts derived in earlier ones |
| `--facts DIR` | A trusted local proof bundle to build on. Its export is rechecked and its proofs recompiled first |
| `--out DIR` | A new or empty directory for the proof and the audit |

## Read a result

| Result | Meaning |
| --- | --- |
| `PROVED` | Lean and Nanoda both accepted the proof |
| `UNKNOWN` | No proof was found within the limits. The claim could be true or false |

`Claims.lean` holds the proofs, `audit.json` the lemmas, the search depth and both verdicts. The [reference](reference.md#theorem-search) describes the other files. If every result is `UNKNOWN` there is no proof to replay.

## Replay a saved proof

```sh
lake env python3 -BS recheck.py "$run/batch"
lake env python3 -BS recheck.py --rebuild "$run/batch"
```

Nanoda checks the saved export again without Lean and without repeating the search. `--rebuild` also recompiles the saved Lean sources. They must reproduce the export byte for byte, and Lean must prove each statement in `audit.json` from its root theorem.

## Choose a kind of search

| If you have | Use |
| --- | --- |
| Hypotheses that known theorems should contradict | The batch search above |
| A finite set of cases that covers every witness | [Exhaustive refutation](https://github.com/Porismo/Adynatos-research/blob/main/research/refutation/README.md), which also handles graph coloring, orthogonal frames and signed integer equations |
| A polynomial equation in integers | [Polynomial reductions](https://github.com/Porismo/Adynatos-research/blob/main/research/reductions/README.md), which find a reduction from the coefficients and hand open cases back to the search |
| A divisibility and a square with the same unknown | [Coupled obstructions](https://github.com/Porismo/Adynatos-research/blob/main/research/coupled/README.md) |
| A curve $y^3+a(x)y^2+b(x)y+c(x)=0$ with $c$ of degree four | [Quadratic identities](reference.md#quadratic-identities-on-cubic-curves), found from the equation alone |
| A curve that takes that form after $y\mapsto-y$ or $Y=by$ | [A reduction](reference.md#composing-reductions-with-methods), which the engine finds and Lean checks |
| A quadratic or cubic norm form | [Norm descents](https://github.com/Porismo/Adynatos-research/blob/main/research/known_cubics/arguments.md) and [paired norm search](https://github.com/Porismo/Adynatos-research/blob/main/research/known_cubics/transfer.md) |
| An equation with descent beyond quadratics | [Forced substitutions](../benchmarks/README.md#integral-descent-by-substitution) |

[Paired norm search](https://github.com/Porismo/Adynatos-research/blob/main/research/known_cubics/transfer.md) uses two supplied cancellation theorems and settles [16 of 17 cubic targets](https://github.com/Porismo/Adynatos-research/blob/main/research/known_cubics/README.md#results). All seven controls that do have solutions stay `UNKNOWN`, and so does the [equation at 71](https://github.com/Porismo/Adynatos-research/blob/main/research/known_cubics/arguments.md#a-direct-test-of-the-affine-claim-at-71). The [source audit](https://github.com/Porismo/Adynatos-research/blob/main/research/known_cubics/arguments.md#three-equations-with-a-prime-parameter) explains why one published family needs further scrutiny.

The [one hundred solved problems](../benchmarks/README.md#one-hundred-impossibility-problems) show how far the search reaches on known results.
