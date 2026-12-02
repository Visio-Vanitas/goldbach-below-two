import Mathlib

/-!
# The finite error budget of §3 (signed threshold)

`2·10^{-5} + 10^{-6} + (3·10^{-7}/18)·739.3281823 < 1/25000`.
-/

namespace GoldbachBelowTwo

/-- Row error per unit `H_N` (ordinary root/angular `10^{-5}`, truncations `10^{-6}`,
cutoff error `3·10^{-7}` per unit absolute coefficient `739.3281823`, divided by 18). -/
noncomputable def eRowBudget : ℝ := 1 / 100000 + 1 / 1000000 + 3 / 10 ^ 7 / 18 * (7393281823 / 10 ^ 7)

/-- Positive part and excluded pairs together cost `10^{-5}`. -/
noncomputable def ePosBadBudget : ℝ := 1 / 100000

theorem error_budget : eRowBudget + ePosBadBudget < 1 / 25000 := by
  unfold eRowBudget ePosBadBudget; norm_num

end GoldbachBelowTwo
