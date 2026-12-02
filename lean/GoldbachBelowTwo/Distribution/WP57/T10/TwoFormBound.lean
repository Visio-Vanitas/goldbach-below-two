import GoldbachBelowTwo.Distribution.WP57.T10.SelbergApply
import GoldbachBelowTwo.Distribution.WP57.T10.EulerCN
import GoldbachBelowTwo.Distribution.WP57.SelbergJTwoFifths

/-!
# T10 (two-form Selberg bound with explicit main term)

For `z, ξ ∈ ℕ` with `log z ≥ 7`, `z⁴ ≤ ξ`, `N ≠ 0`, and no odd prime `≤ z` dividing `D₁`:
`#{m'} ≤ (5/2)(N/D₁)(∏_{2<p≤z}(1 − 1/p))² C_N/(1 − 1/(z−1)) + 2ξ²∏_{2<p≤z}(1 + 6/p)`.
-/

namespace GoldbachBelowTwo.Distribution.WP57.T10

open Finset GoldbachBelowTwo GoldbachBelowTwo.Sieve

theorem twoForm_bound (N D₁ z xi : ℕ) (hN : N ≠ 0) (hz : 7 ≤ Real.log z)
    (hxi : (z : ℝ) ^ 4 ≤ xi) (hD : ∀ p ∈ oddPrimesLE z, ¬ p ∣ D₁) :
    (twoFormCount N D₁ z : ℝ) ≤
      (5 / 2) * ((N / D₁ : ℕ) : ℝ) *
          ((∏ p ∈ oddPrimesLE z, (1 - 1 / (p : ℝ))) ^ 2 *
            (CN N / (1 - 1 / (((z + 1 : ℕ) : ℝ) - 2)))) +
        2 * ((xi ^ 2 : ℕ) : ℝ) * ∏ p ∈ oddPrimesLE z, (1 + 6 / (p : ℝ)) := by
  set P := oddPrimesLE z with hPdef
  have hPeq : P = (range (z + 1)).filter (fun n => n.Prime ∧ 2 < n) := by
    rw [hPdef, oddPrimesLE, Nat.floor_natCast]
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.1 hp).2.1
  have hP2 : ∀ p ∈ P, 2 < p := fun p hp => (mem_filter.1 hp).2.2
  have hz1 : 1 ≤ z := by
    by_contra h; push_neg at h; interval_cases z; simp at hz; linarith
  have hxi1 : 1 ≤ xi := by
    have : (1 : ℝ) ≤ (z : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast hz1)
    exact_mod_cast this.trans hxi
  have hsel := twoForm_selberg N D₁ (z : ℝ) xi hxi1 hD
  have hPz : P ⊆ Nat.primesLE z := by
    intro p hp
    rw [hPeq] at hp
    simp only [mem_filter, mem_range] at hp
    simp only [Nat.primesLE, Nat.mem_primesBelow]
    exact ⟨hp.1, hp.2.1⟩
  have hgm : ∀ p ∈ P, 0 < gTwoForm N D₁ p ∧ gTwoForm N D₁ p < 1 := fun p hp =>
    let h := gTwoForm_mem N D₁ p (hPp p hp) (hP2 p hp) (hD p hp); ⟨h.1, h.2.1⟩
  have hg2 : ∀ p ∈ P, gTwoForm N D₁ p ≤ 2 / p := fun p hp =>
    (gTwoForm_mem N D₁ p (hPp p hp) (hP2 p hp) (hD p hp)).2.2
  have hJ := selbergJ_ge_two_fifths hPz hgm hg2 hz hxi
  have hE : ∏ p ∈ P, (1 - gTwoForm N D₁ p) =
      ∏ p ∈ P, (1 - (if p ∣ N then (1 : ℝ) else 2) / p) := by
    refine prod_congr rfl fun p hp => ?_
    haveI : NeZero p := ⟨(hPp p hp).ne_zero⟩
    unfold gTwoForm
    rw [rhoTot_eq, rhoTwoForm_prime N D₁ p (hPp p hp) (hD p hp)]
    split_ifs <;> norm_num
  have hpos : 0 < ∏ p ∈ P, (1 - gTwoForm N D₁ p) :=
    prod_pos fun p hp => by linarith [(hgm p hp).2]
  have hJpos : 0 < (2 / 5) * ∏ p ∈ P, (1 - gTwoForm N D₁ p)⁻¹ := by
    rw [prod_inv_distrib]; positivity
  have hX : (0 : ℝ) ≤ ((N / D₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmain : ((N / D₁ : ℕ) : ℝ) / selbergJ (gTwoForm N D₁) P xi ≤
      (5 / 2) * ((N / D₁ : ℕ) : ℝ) * ∏ p ∈ P, (1 - gTwoForm N D₁ p) := by
    calc ((N / D₁ : ℕ) : ℝ) / selbergJ (gTwoForm N D₁) P xi
        ≤ ((N / D₁ : ℕ) : ℝ) / ((2 / 5) * ∏ p ∈ P, (1 - gTwoForm N D₁ p)⁻¹) :=
          div_le_div_of_nonneg_left hX hJpos hJ
      _ = (5 / 2) * ((N / D₁ : ℕ) : ℝ) * ∏ p ∈ P, (1 - gTwoForm N D₁ p) := by
          rw [prod_inv_distrib]; field_simp
  have hK : 4 ≤ z + 1 := by
    by_contra h; push_neg at h
    have : (z : ℝ) ≤ 3 := by exact_mod_cast (by omega : z ≤ 3)
    have := Real.log_le_log (by exact_mod_cast hz1) this
    have h3 : Real.log 3 < 7 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    linarith
  have hEu := euler_prod_le_CN N (z + 1) hN hK
  rw [← hPeq, ← hE] at hEu
  refine hsel.trans ?_
  have := mul_le_mul_of_nonneg_left hEu (by positivity : (0 : ℝ) ≤ (5 / 2) * ((N / D₁ : ℕ) : ℝ))
  linarith

end GoldbachBelowTwo.Distribution.WP57.T10
