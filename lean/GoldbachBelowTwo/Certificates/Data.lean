import Mathlib

/-!
# Exact constants from the `sieve-170` certificate

Values copied from `supplements/sieve-170.zip`,
`work/below170/weights/advance-eight-left.json` (key `separate_bad_price`) and
`work/below170/weights/proof-1700.json`; `python verify.py` replays them
(regenerate with `scripts/export_certificate.py`).

* `rowsLower`     (`R`)               : lower bound for the 190 signed rows incl. the eight
                                         Buchstab replacements (Table 1), units `H_N`, before `/18`.
* `positiveCost`  (`positive_cost`)   : upper bound for the positive part on remainders with
                                         `≥ 3` prime factors, before `/18`.
* `microCharge`   (`micro_charge`)    : twenty band-15 subinterval deductions, before `/18`.
* `finiteFee`     (`finite_fee`)      : total finite error `1/25000`.
* `prelog`        (`prelog`)          : `(R - P - M)/18 - 1/25000`.
* `badPrice`      (`bad_price`)       : upper-sieve coefficient of the excluded pairs.
-/

namespace GoldbachBelowTwo.Cert

noncomputable def rowsLower : ℝ :=
  66042479488916429880849833 / 700000000000000000000000

noncomputable def positiveCost : ℝ :=
  6326261122411904740243015076585264978411 / 125000000000000000000000000000000000000

noncomputable def microCharge : ℝ :=
  1145352555484476613653 / 1000000000000000000000

noncomputable def finiteFee : ℝ := 1 / 25000

noncomputable def prelog : ℝ :=
  37266458018213287132414810713903145151123 / 15750000000000000000000000000000000000000

noncomputable def badPrice : ℝ := 6633776680679 / 1000000000000

/-- The certificate's pre-logarithm coefficient is `(R - P - M)/18 - 1/25000`. -/
theorem prelog_eq : prelog = (rowsLower - positiveCost - microCharge) / 18 - finiteFee := by
  unfold prelog rowsLower positiveCost microCharge finiteFee; norm_num

end GoldbachBelowTwo.Cert
