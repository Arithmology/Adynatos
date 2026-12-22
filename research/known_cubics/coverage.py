"""Certify conditional coverage, without assuming the field data or the ideal witnesses."""
import argparse
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'engine'))
from class_coverage import claim, cutoff
from leanpipe import certify

# Degree, complex pairs, upper bound on the absolute discriminant.
FIELDS = {'cube2':(3,1,108), 'cube10':(3,1,300), 'cube6':(3,1,972),
          'pair2_10':(9,4,243000**2), 'pair2_6':(9,4,157464**2)}


def run(output):
    claims = {tag:claim(*data) for tag,data in FIELDS.items()}
    bounds = {tag:cutoff(*data) for tag,data in FIELDS.items()}
    return certify(FIELDS,output,{'ClassCoverage':ROOT/'lean/ClassCoverage.lean'},claims,
                   {'conditional':True,'prime_norm_cutoffs':bounds})


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out',type=Path,required=True)
    run(parser.parse_args().out)
