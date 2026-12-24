# Contributing to Adynatos

The most useful reports are the smallest claim that should have been proved and was not, and any claim that was proved and should not have been.

[README](README.md) · [Documentation](docs/README.md) · [Changelog](CHANGELOG.md)

## Report a problem

[Open an issue](https://github.com/Porismo/Adynatos/issues/new) with a minimal input, the command, your tool versions and what you expected. Report security issues [privately](https://mikkokotila.com/contact/).

## Propose a change

1. Follow the [installation instructions](README.md#install) and create a branch from the latest `main`.
2. Keep the change focused on one result. For a new search rule, include a case it should prove and a nearby false claim it must leave unresolved. [test_discovery.py](test_discovery.py) shows how to check both.
3. Run the [checks](#checks) and note which ones you ran.
4. Open a pull request with a [Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/) title. Say what changed and how you checked it. Add a line to the [changelog](CHANGELOG.md) if a reader would notice the change.

## Checks

```sh
lake env python3 -BS -m unittest discover
```

The live tests skip if `lean`, `leanexport` or `nanoda_bin` is missing, so check the summary for skips. For a documentation change, run the commands you edited.

On every pull request, [CI](.github/workflows/ci.yml) runs the same tests in eight shards, fails on any skip and replays every committed proof with Nanoda. To run one shard locally:

```sh
lake env python3 -BS .github/scripts/run_tests.py --shard 0 --shards 8
```
