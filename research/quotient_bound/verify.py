"""Export the signed three-cube quotient bounds through the Adynatos proof pipeline."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "engine"))
from leanpipe import certify

MODULES = ("Base", "Interp", "Weights", "Nodes", "Integral", "Estimate", "Series", "Cover", "Bound")
PREMISES = (
    "∀ (x y z k : ℤ) (a b : ℕ), x^3+y^3+z^3=k → |k| ≤ 1000 → "
    "(k%9=3 ∨ k%9=6) → 0 < b → a.Coprime b → "
    "a*z.natAbs=b*(x-y).natAbs → "
)
CLAIMS = {
    "analytic": (
        "Seven.series_bound",
        "∀ (a b : ℝ), 1 ≤ b → 69*b^4 ≤ a → "
        "Summable (Seven.weighted a b) ∧ (∑' j, Seven.weighted a b j) ≤ 3/7",
        "intro a b hb ab; exact Seven.analytic hb ab",
    ),
    "numerator": ("Seven.numerator", PREMISES + "a < 69*b^4", "exact Seven.numerator_lt"),
    "strong": ("Seven.strong", PREMISES + "a^2 < 4761*b^8", "exact Seven.bound_eight"),
    "original": ("Seven.original", PREMISES + "a^2 < 4761*b^11", "exact Seven.bound_eleven"),
}


def verify(output):
    return certify(
        {"scope": "Necessary conditions on the reduced difference quotient"},
        output, {"Seven"+m: HERE / ("Seven"+m+".lean") for m in MODULES}, CLAIMS,
        {"representation": {"status": "UNKNOWN", "remaining": "Existence of integer representations"}},
    )


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 verify.py EMPTY_OUTPUT_DIRECTORY")
    audit = verify(sys.argv[1])
    print(audit["lean"], audit["nanoda"], audit["declarations"])
