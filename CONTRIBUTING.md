# Contributing to Adynatos

For a missed proof, [open an issue](https://github.com/Arithmology/Adynatos/issues/new) with the smallest trusted Lean proposition that reproduces it, the round limit and any proof you know. For security reports, follow the [private contact instructions](README.md#help).

## Submit a change

1. Follow the [installation instructions](README.md#install) and create a branch from the latest `main`.
2. Keep the change focused. For a new search rule, include a case it should prove and a nearby false claim it must leave unresolved. [test_discovery.py](test_discovery.py) shows how to check both.
3. Run the tests from the repository root.

   ```sh
   lake env python3 -BS -m unittest discover
   ```

   The live tests skip if `lean`, `leanexport` or `nanoda_bin` is missing. Check the test summary for skips. For documentation changes, run the commands you edited.

4. Open a pull request ready for review. Use a [Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/) title and describe the result and how you checked it.
