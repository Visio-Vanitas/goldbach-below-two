import GoldbachBelowTwo.Distribution.WP57.SelbergJMarkov
import GoldbachBelowTwo.Distribution.WP57.MertensElementary

/-!
# WP-7 (T10): "Markov's inequality retains more than `0.4` of this product"

For sieving primes `P ⊆ {p ≤ z}` with densities `0 < g(p) ≤ 2/p`, `g(p) < 1`, and Selberg
support level `ξ ≥ z^4` (`ξ = N^{α/4}`, `z = N^{α/16}`), `log z ≥ 7`:
`selbergJ g P ξ ≥ (2/5) ∏_{p∈P}(1 − g(p))^{-1}`.
-/

namespace GoldbachBelowTwo.Distribution.WP57

open GoldbachBelowTwo.Sieve

theorem selbergJ_ge_two_fifths {P : Finset ℕ} {z xi : ℕ} (hPz : P ⊆ Nat.primesLE z)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 < g p ∧ g p < 1) (hg2 : ∀ p ∈ P, g p ≤ 2 / p)
    (hz : 7 ≤ Real.log z) (hxi : (z : ℝ) ^ 4 ≤ xi) :
    (2 / 5) * ∏ p ∈ P, (1 - g p)⁻¹ ≤ selbergJ g P xi := by
  have hP : ∀ p ∈ P, p.Prime := fun p hp => by
    have := hPz hp; simp only [Nat.primesLE, Nat.mem_primesBelow] at this; exact this.2
  have hz1 : 1 ≤ z := by
    by_contra h; push Not at h; interval_cases z; simp at hz; linarith
  have hzpos : (0 : ℝ) < z := by exact_mod_cast hz1
  have hlogxi : 4 * Real.log z ≤ Real.log xi := by
    have := Real.log_le_log (by positivity) hxi
    rwa [Real.log_pow] at this
  have hxi2 : 2 ≤ xi := by
    have : (2 : ℝ) ≤ xi := by
      have h1 : Real.log 2 < Real.log xi := by
        have := Real.log_two_lt_d9; linarith
      by_contra h; push Not at h
      have hx0 : (0 : ℝ) < xi := by
        by_contra h0; push Not at h0
        have : (xi : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
        rw [this, Real.log_zero] at h1; linarith [Real.log_pos (by norm_num : (1:ℝ) < 2)]
      linarith [Real.log_le_log hx0 h.le]
    exact_mod_cast this
  have hJ := selbergJ_ge_markov hP hg hxi2
  -- the first moment
  have hsum : ∑ p ∈ P, Real.log p * g p ≤ 2 * (Real.log z + Real.log 4) := by
    calc ∑ p ∈ P, Real.log p * g p ≤ ∑ p ∈ P, 2 * (Real.log p / p) :=
          Finset.sum_le_sum fun p hp => by
            have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le)
            have : Real.log p * g p ≤ Real.log p * (2 / p) := mul_le_mul_of_nonneg_left (hg2 p hp) hl
            calc _ ≤ Real.log p * (2 / p) := this
              _ = _ := by ring
      _ = 2 * ∑ p ∈ P, Real.log p / p := by rw [Finset.mul_sum]
      _ ≤ 2 * ∑ p ∈ Nat.primesLE z, Real.log p / p := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Finset.sum_le_sum_of_subset_of_nonneg hPz fun p hp _ => by
            simp only [Nat.primesLE, Nat.mem_primesBelow] at hp
            have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
            positivity
      _ ≤ _ := by gcongr; exact sum_log_div_le z hz1
  have hlog4 : Real.log 4 < 1.4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9; push_cast; linarith
  have hratio : (∑ p ∈ P, Real.log p * g p) / Real.log xi ≤ 3 / 5 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hprod : 0 ≤ ∏ p ∈ P, (1 - g p)⁻¹ :=
    Finset.prod_nonneg fun p hp => inv_nonneg.mpr (by linarith [(hg p hp).2])
  calc (2 / 5) * ∏ p ∈ P, (1 - g p)⁻¹ ≤
        (∏ p ∈ P, (1 - g p)⁻¹) * (1 - (∑ p ∈ P, Real.log p * g p) / Real.log xi) := by
        nlinarith
    _ ≤ _ := hJ

end GoldbachBelowTwo.Distribution.WP57
