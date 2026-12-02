import GoldbachBelowTwo.Certificates.Data

/-!
# The excluded-pair coefficient `6.633776680679` (paper `signed-threshold.tex`, §3.5)

Exact replay of the integer arithmetic of `work/below170/upper-recut/advance-bad-combined.py`
(stage `independently replayed exterior sectors with ordered G7 and G8`), in units of
`10^{-15}`. The integer receipts themselves (cell totals read from the `.out` files) are
inputs; only their combination and the final outward rounding are checked here.

* base coefficient `6.634649736931880 = 6.700540048 - g3 - g4 - g5 - g6 - g7`;
* savings: outer regions `689989129550` (itself `467199831323 +` four replayed sector
  credits `+` clipped fourth `+` rejected fourth), ordered seventh layer
  `880630758098 - 699451324537`, eighth layer `2551067488`; total `873719630599`;
* ideal coefficient `6.633776017301281`;
* `⌈10^12 [6.633776017301281 (1+10^{-99})/(1-10^{-7}) + 3·10^{-90}]⌉ / 10^12 = 6.633776680679`.
-/

namespace GoldbachBelowTwo.Bad170

/-- The script's outward rounding `rounded`, on an ideal numerator over `10^15`. -/
def rounded (ideal : ℕ) : ℤ :=
  ⌈((ideal : ℚ) / 10 ^ 15 * (1 + 1 / 10 ^ 99) / (1 - 1 / 10 ^ 7) + 3 / 10 ^ 90) * 10 ^ 12⌉

/-- First six layers: `base = 6700540048000000 - g3 - g4 - g5 - g6 - g7_booked`. -/
theorem base_eq :
    6700540048000000 - 4984907939553 - 31487676681817 - 21645737492627 - 7072537629586
      - 699451324537 = (6634649736931880 : ℕ) := by norm_num

/-- The clipped fourth-mark residual `⌊19641511383 · 160500/1913197⌋ = 1647745933`. -/
theorem residual_fourth :
    ⌊(19641511383 : ℚ) * ((391 / 2000 - 2000 / 10231) / (187 / 10 ^ 6))⌋ = 1647745933 := by
  rw [Int.floor_eq_iff]; norm_num

theorem residual_ratio : ((391 / 2000 - 2000 / 10231) / (187 / 10 ^ 6) : ℚ) = 160500 / 1913197 := by
  norm_num

/-- The outer regions save `689989129550`. -/
theorem outer_saving :
    467199831323 + 120098516700 + 56390442180 + 30528444423 + 9453088081 + 1647745933
      + 4671060910 = (689989129550 : ℕ) := by norm_num

/-- The ordered seventh layer: `g7_raw = 880641667925`, `g7 = 880630758098`. -/
theorem g7_raw_eq :
    699451324537 + (51546902705 + 3462634342 + 102888101 + 0) + 1757854
      + (18135477471 + 1624588847) + 99320643930 + 6995450138 = (880641667925 : ℕ) := by norm_num

theorem g7_eq : 880641667925 - 99320643930 + 99309734103 = (880630758098 : ℕ) := by norm_num

/-- The three savings add to `873719630599` (units `10^{-15}`). -/
theorem savings_eq :
    (689989129550 : ℤ) + (880630758098 - 699451324537) + 2551067488 = 873719630599 := by norm_num

/-- `6.634649736931880 - 873719630599/10^15 = 6.633776017301281`. -/
theorem ideal_eq :
    (6634649736931880 / 10 ^ 15 : ℚ) - 873719630599 / 10 ^ 15 = 6633776017301281 / 10 ^ 15 := by
  norm_num

/-- The upper-sieve adjustment, applied once to the ideal coefficient. -/
theorem rounded_ideal : rounded 6633776017301281 = 6633776680679 := by
  unfold rounded; rw [Int.ceil_eq_iff]; norm_num

/-- The same rounding on the base coefficient (an intermediate check of the script). -/
theorem rounded_base : rounded 6634649736931880 = 6634650400397 := by
  unfold rounded; rw [Int.ceil_eq_iff]; norm_num

/-- The paper's display: `⌈10^12[6.633776017301281·(1+10^{-99})/(1-10^{-7}) + 3·10^{-90}]⌉/10^12
= 6.633776680679`. -/
theorem bad_price_display :
    (⌈(10 : ℚ) ^ 12 * ((6633776017301281 / 10 ^ 15 : ℚ) * (1 + 1 / 10 ^ 99) / (1 - 1 / 10 ^ 7)
        + 3 / 10 ^ 90)⌉ : ℚ) / 10 ^ 12 = 6633776680679 / 10 ^ 12 := by
  have h : ⌈(10 : ℚ) ^ 12 * ((6633776017301281 / 10 ^ 15 : ℚ) * (1 + 1 / 10 ^ 99) / (1 - 1 / 10 ^ 7)
        + 3 / 10 ^ 90)⌉ = 6633776680679 := by
    rw [Int.ceil_eq_iff]; norm_num
  rw [h]; norm_num

/-- The whole chain from the base and the three savings to `Cert.badPrice`. -/
theorem badPrice_eq :
    Cert.badPrice = ((rounded (6634649736931880 - (689989129550 + (880630758098 - 699451324537)
      + 2551067488)) : ℚ) : ℝ) / 10 ^ 12 := by
  have h : (6634649736931880 - (689989129550 + (880630758098 - 699451324537) + 2551067488) : ℕ)
      = 6633776017301281 := by norm_num
  rw [h, rounded_ideal]; unfold Cert.badPrice; norm_num

end GoldbachBelowTwo.Bad170
