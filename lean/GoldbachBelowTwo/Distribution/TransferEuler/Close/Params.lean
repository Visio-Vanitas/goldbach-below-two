import GoldbachBelowTwo.Distribution.TransferEuler.Inputs.Assembly
import Mathlib.NumberTheory.Primorial

/-!
# Parameter lemmas for closing `TransferEulerInputsPremise` from `MertensRSPremise`

* `mertensK_le` : `mertensK w₀ ≤ 1 + 4η` once `1/(w₀-2) ≤ η` and `1/(2 log² w₀) ≤ η ≤ 1/10`.
* `siftQ_prod_le_four_pow` : `∏_{p ∈ siftQ} p ≤ 4^{w₀}`.
* `siftQ_prod_mul_div` : with `D = N^ℓ / Q`, the level condition `Q · D ≤ N^ℓ` holds.
-/

open Finset

namespace GoldbachBelowTwo.Distribution.TransferEuler.Close

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.TransferEuler
  GoldbachBelowTwo.Distribution.TransferEuler.Inputs

theorem mertensK_le {w₀ : ℕ} {η : ℝ} (hw : (3 : ℝ) ≤ w₀) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10)
    (h1 : 1 / ((w₀ : ℝ) - 2) ≤ η) (h2 : 1 / (2 * Real.log w₀ ^ 2) ≤ η) :
    mertensK w₀ ≤ 1 + 4 * η := by
  unfold mertensK
  set a := 1 / ((w₀ : ℝ) - 2) with ha
  set b := 1 / (2 * Real.log w₀ ^ 2) with hb
  have ha0 : 0 ≤ a := by rw [ha]; apply div_nonneg <;> linarith
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hpos : 0 < (1 - a) * (1 - b) := mul_pos (by linarith) (by linarith)
  rw [div_le_iff₀ hpos]
  have hab : (1 - η) * (1 - η) ≤ (1 - a) * (1 - b) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hfac : 0 ≤ 1 + 4 * η := by linarith
  calc 1 + b ≤ 1 + η := by linarith
    _ ≤ (1 + 4 * η) * ((1 - η) * (1 - η)) := by nlinarith [mul_nonneg hη0 hη0]
    _ ≤ (1 + 4 * η) * ((1 - a) * (1 - b)) := mul_le_mul_of_nonneg_left hab hfac

theorem siftQ_prod_le_primorial (B N : ℕ) (z : ℝ) (w₀ : ℕ) :
    ∏ p ∈ siftQ B N z w₀, p ≤ primorial w₀ := by
  unfold primorial
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro p hp
    unfold siftQ at hp
    rw [mem_filter] at hp
    have := (mem_siftP.mp hp.1).1
    rw [mem_filter, mem_range]
    exact ⟨by omega, this⟩
  · intro p hp _
    exact (mem_filter.mp hp).2.one_lt.le

theorem siftQ_prod_le_four_pow (B N : ℕ) (z : ℝ) (w₀ : ℕ) :
    (∏ p ∈ siftQ B N z w₀, (p : ℝ)) ≤ (4 : ℝ) ^ w₀ := by
  have h := le_trans (siftQ_prod_le_primorial B N z w₀) (primorial_le_four_pow w₀)
  have : ((∏ p ∈ siftQ B N z w₀, p : ℕ) : ℝ) ≤ ((4 ^ w₀ : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  exact this

theorem siftQ_prod_pos (B N : ℕ) (z : ℝ) (w₀ : ℕ) :
    0 < ∏ p ∈ siftQ B N z w₀, (p : ℝ) :=
  Finset.prod_pos fun p hp => by
    unfold siftQ at hp
    have := (mem_siftP.mp (mem_filter.mp hp).1).1.pos
    exact_mod_cast this

theorem siftQ_prod_mul_div (B N : ℕ) (z : ℝ) (w₀ : ℕ) (X : ℝ) :
    (∏ p ∈ siftQ B N z w₀, (p : ℝ)) * (X / ∏ p ∈ siftQ B N z w₀, (p : ℝ)) ≤ X := by
  rw [mul_div_cancel₀ _ (siftQ_prod_pos B N z w₀).ne']

/-- `log Q ≤ w₀ log 4`. -/
theorem log_siftQ_prod_le (B N : ℕ) (z : ℝ) (w₀ : ℕ) :
    Real.log (∏ p ∈ siftQ B N z w₀, (p : ℝ)) ≤ w₀ * Real.log 4 := by
  rw [← Real.log_pow]
  exact Real.log_le_log (siftQ_prod_pos B N z w₀) (siftQ_prod_le_four_pow B N z w₀)

end GoldbachBelowTwo.Distribution.TransferEuler.Close
