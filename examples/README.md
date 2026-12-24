# Saved proofs

Two results kept with the engine, so you can check a saved proof without running a search. The tests tamper with copies of them.

[README](../README.md) · [Documentation](../docs/README.md) · [Reference](../docs/reference.md#verify-or-rebuild)

- [`lemmas`](lemmas): a [theorem search](../docs/reference.md#theorem-search) on six lemmas about coprimality and congruences. It proves five and leaves `power_mod` `UNKNOWN`.
- [`structured`](structured): a run of [`engine/prove.py`](../engine/prove.py) on eight structured problems. It proves five impossible and leaves three `UNKNOWN`. Theorem search can load its results with `--facts`.

Replay either export with Nanoda, or rebuild it from its Lean sources:

```sh
lake env python3 -BS recheck.py examples/lemmas
lake env python3 -BS recheck.py --rebuild examples/structured
```

Every other saved proof is in [Adynatos-research](https://github.com/Porismo/Adynatos-research).
