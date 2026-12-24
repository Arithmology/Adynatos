"""The `adynatos` command: run the engine's scripts from an installed package.

`adynatos COMMAND ARGS...` does what `python3 -BS SCRIPT ARGS...` does in a
checkout. Run it under `lake env` in a Lake package that requires Adynatos.
That environment provides Lean, its checkers and mathlib.
"""
import os
import runpy
import shutil
import sys
from pathlib import Path

from adynatos import __version__

PACKAGE = Path(__file__).resolve().parent
# A wheel carries the engine inside the package. In a checkout it runs in place.
ROOT = PACKAGE/'_engine' if (PACKAGE/'_engine').is_dir() else PACKAGE.parent

# Each command names a script, any leading arguments, and a summary.
COMMANDS = {
    'manifest': ('manifest.py', ['manifest'], 'rule out an equation or a system'),
    'compile_manifest': ('manifest.py', ['compile_manifest'], 'print the exact Lean statement before searching'),
    'verify': ('manifest.py', ['verify'], 'check a saved proof against its declaration again'),
    'theorems': ('theorems.py', [], 'search a batch of Lean propositions'),
    'recheck': ('recheck.py', [], 'replay a saved proof, or rebuild it with --rebuild'),
    'catalogue': ('catalogue.py', [], 'build or replay the theorem inventory'),
    'benchmark': ('benchmark.py', [], 'compare proof coverage on frozen claims'),
    'reduce_claims': ('reduce_claims.py', [], 'certify reductions of integer polynomial systems'),
    'prove': ('engine/prove.py', [], 'prove a disjunction impossible from certificates'),
    'check': ('engine/check.py', [], 'replay certificates'),
    'exact_partition': ('engine/exact_partition.py', [], 'find a divisor and a bounded quotient'),
    'family_cover': ('engine/family_cover.py', [], 'audit unions of quadratic families'),
    'root_spacing': ('engine/root_spacing.py', [], 'separate clustered integral roots'),
    'finite_rules': ('engine/finite_rules.py', [], 'check local constraints over a finite alphabet'),
}
CHECKERS = ('lean', 'leanexport', 'nanoda_bin')


def usage():
    width = max(map(len, COMMANDS))
    rows = '\n'.join(f'  {name:<{width}}  {summary}' for name, (_, _, summary) in COMMANDS.items())
    return (f'usage: adynatos COMMAND [ARGS...]\n\n'
            f'Run under `lake env` in a Lake package that requires Adynatos.\n'
            f'`adynatos COMMAND --help` describes a command.\n\ncommands:\n{rows}\n')


def main(argv=None):
    argv = sys.argv[1:] if argv is None else list(argv)
    if not argv or argv[0] in ('-h', '--help'):
        print(usage(), end='')
        return 0
    if argv[0] == '--version':
        print(f'adynatos {__version__}')
        return 0
    name, *rest = argv
    if name not in COMMANDS:
        print(usage(), end='', file=sys.stderr)
        print(f'adynatos: unknown command {name!r}', file=sys.stderr)
        return 2
    script, leading, _ = COMMANDS[name]
    missing = [tool for tool in CHECKERS if not shutil.which(tool)]
    if missing and not {'-h', '--help'} & set(rest):
        print(f'adynatos: {", ".join(missing)} not on PATH. Run it under `lake env` '
              'in a Lake package that requires Adynatos.', file=sys.stderr)
    path = ROOT/script
    # The scripts import each other and the engine's modules by name, as in a checkout.
    sys.path[:0] = [str(path.parent), str(ROOT), str(ROOT/'engine')]
    sys.argv = [f'adynatos {name}', *leading, *rest]
    runpy.run_path(str(path), run_name='__main__')
    return 0
