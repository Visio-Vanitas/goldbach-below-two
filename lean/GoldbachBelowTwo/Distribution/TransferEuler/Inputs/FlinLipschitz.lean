import GoldbachBelowTwo.Distribution.Statements
import GoldbachBelowTwo.Sieve.BuchstabFunctions.Monotonicity

/-!
# One-sided Lipschitz bounds for the linear sieve functions `F, f`

From the delay-equation sandwich (`buchstabF_sandwich`, `buchstabf_sandwich`) and monotonicity:
for `2 ≤ a ≤ s`,
* `0 ≤ F(a) - F(s) ≤ (s - a) * F(a) / a`,
* `0 ≤ f(s) - f(a) ≤ (s - a) * F(a - 1) / a`.
-/

namespace GoldbachBelowTwo.Distribution.TransferEuler.Inputs

open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Distribution

theorem Flin_lipschitz {a s : ℝ} (ha : 2 ≤ a) (has : a ≤ s) :
    0 ≤ Flin a - Flin s ∧ Flin a - Flin s ≤ (s - a) * Flin a / a := by
  unfold Flin
  have hc := cBuchstab_pos
  have hanti := (buchstabF_antitoneOn hc) (Set.mem_Ioi.mpr (by linarith : (0:ℝ) < a))
    (Set.mem_Ioi.mpr (by linarith : (0:ℝ) < s)) has
  have hsw := (buchstabF_sandwich hc ha has).1
  have hf0 := buchstabf_nonneg hc.le (a - 1)
  have hFa := buchstabF_pos hc (show (0:ℝ) < a by linarith)
  refine ⟨by linarith, ?_⟩
  have ha0 : 0 < a := by linarith
  rw [le_div_iff₀ ha0]
  -- a(F a - F s) ≤ s(F a - F s) = sF a - sF s ≤ sF a - aF a - (s-a) f(a-1) ≤ (s-a) F a
  have h1 : a * (buchstabF cBuchstab a - buchstabF cBuchstab s) ≤
      s * (buchstabF cBuchstab a - buchstabF cBuchstab s) :=
    mul_le_mul_of_nonneg_right has (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr has) hf0]

theorem flin_lipschitz {a s : ℝ} (ha : 2 ≤ a) (has : a ≤ s) :
    0 ≤ flin s - flin a ∧ flin s - flin a ≤ (s - a) * Flin (a - 1) / a := by
  unfold flin Flin
  have hc := cBuchstab_pos
  have hmono := (buchstabf_monotoneOn hc) (Set.mem_Ioi.mpr (by linarith : (0:ℝ) < a))
    (Set.mem_Ioi.mpr (by linarith : (0:ℝ) < s)) has
  have hsw := (buchstabf_sandwich hc ha has).2
  have hfa := buchstabf_nonneg hc.le a
  refine ⟨by linarith, ?_⟩
  have ha0 : 0 < a := by linarith
  rw [le_div_iff₀ ha0]
  have h1 : a * (buchstabf cBuchstab s - buchstabf cBuchstab a) ≤
      s * (buchstabf cBuchstab s - buchstabf cBuchstab a) :=
    mul_le_mul_of_nonneg_right has (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr has) hfa]

/-- `F(s) ≤ F(2) = e^γ` for `s ≥ 2`. -/
theorem Flin_le_two {s : ℝ} (hs : 2 ≤ s) : Flin s ≤ Real.exp Real.eulerMascheroniConstant := by
  rw [← Flin_two]; unfold Flin
  exact (buchstabF_antitoneOn cBuchstab_pos) (Set.mem_Ioi.mpr (by norm_num : (0:ℝ) < 2))
    (Set.mem_Ioi.mpr (by linarith : (0:ℝ) < s)) hs

end GoldbachBelowTwo.Distribution.TransferEuler.Inputs
