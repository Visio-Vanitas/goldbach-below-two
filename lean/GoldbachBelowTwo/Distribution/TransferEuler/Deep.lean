import GoldbachBelowTwo.Distribution.TransferEuler.Reduction

/-!
# `TransferEulerDeepPremise` from the analytic inputs (deep column)
-/

namespace GoldbachBelowTwo.Distribution.TransferEuler

open GoldbachBelowTwo GoldbachBelowTwo.Distribution

/-- The analytic inputs at the deep-column parameters `N ≥ E_7(14000)`, `v ≥ 10^{-320}`,
`ε = 10^{-9000}`. -/
def TransferEulerDeepInputsPremise : Prop :=
  TransferEulerInputsPremise (E 7 14000) (1 / 10 ^ 320) (1 / 10 ^ 9000)

theorem one_le_E (j t : ℕ) (ht : 1 ≤ t) : 1 ≤ E j t := by
  induction j with
  | zero => simpa [E] using ht
  | succ j _ => exact Nat.one_le_pow _ _ (by norm_num)

/-- **`TransferEulerDeepPremise` is discharged by the analytic inputs.** -/
theorem transferEulerDeepPremise_of_inputs (h : TransferEulerDeepInputsPremise) :
    TransferEulerDeepPremise :=
  transferEuler_of_inputs (one_le_E 7 14000 (by norm_num)) h

end GoldbachBelowTwo.Distribution.TransferEuler
