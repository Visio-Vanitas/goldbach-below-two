"""Regenerate the constants of GoldbachBelowTwo/Certificates/Data.lean from sieve-170.

Usage (from lean/):  python3 scripts/export_certificate.py ../supplements/sieve-170.zip
Prints the exact fractions and checks prelog = (R - P - M)/18 - 1/25000.
"""
import json, sys, zipfile
from fractions import Fraction as F

z = zipfile.ZipFile(sys.argv[1] if len(sys.argv) > 1 else "../supplements/sieve-170.zip")
d = json.loads(z.read("work/below170/weights/advance-eight-left.json"))["separate_bad_price"]
R, P, M, fee, pre, bad = (F(d[k]) for k in ("R", "positive_cost", "micro_charge", "finite_fee", "prelog", "bad_price"))
assert pre == (R - P - M) / 18 - fee, "prelog identity"
assert fee == F(1, 25000)
for name, v in [("rowsLower", R), ("positiveCost", P), ("microCharge", M), ("prelog", pre), ("badPrice", bad)]:
    print(f"noncomputable def {name} : ℝ := {v.numerator} / {v.denominator}")
