import GoldbachBelowTwo.Distribution.WP57.T10.Numerics.Remainder

/-! Odd-prime Mertens product upper bound from `DusartMertensUpperPremise`. -/

namespace GoldbachBelowTwo.Distribution.WP57.T10

open Finset GoldbachBelowTwo GoldbachBelowTwo.Distribution.WP57

theorem oddPrimes_prod_eq_half (z : ℕ) (hz : 2 ≤ z) :
    ∏ p ∈ (range (z + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) =
      (1 / 2) * ∏ p ∈ oddPrimesLE (z : ℝ), (1 - 1 / (p : ℝ)) := by
  have hset : (range (z + 1)).filter Nat.Prime = insert 2 (oddPrimesLE (z : ℝ)) := by
    ext p
    simp only [oddPrimesLE, mem_filter, mem_range, mem_insert, Nat.floor_natCast]
    constructor
    · rintro ⟨h1, h2⟩
      rcases (h2.two_le).eq_or_lt with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h1, h2, h⟩
    · rintro (h | ⟨h1, h2, _⟩)
      · subst h; exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨h1, h2⟩
  have h2 : 2 ∉ oddPrimesLE (z : ℝ) := by
    simp [oddPrimesLE]
  rw [hset, prod_insert h2]
  norm_num

theorem exp_neg_gamma_le : Real.exp (-Real.eulerMascheroniConstant) ≤ 2 / 3 := by
  have h1 : Real.exp (-Real.eulerMascheroniConstant) ≤ Real.exp (-(1 / 2)) :=
    Real.exp_le_exp.2 (by linarith [Real.one_half_lt_eulerMascheroniConstant])
  have h2 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h1' : Real.exp (-(1 / 2)) = (Real.exp (1 / 2))⁻¹ := Real.exp_neg _
  have h3 : (Real.exp (1 / 2))⁻¹ ≤ 2 / 3 := by
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith
  linarith

/-- `∏_{3≤p≤z}(1−1/p) ≤ 2·(2/3)·(1 + 1/1715)/log z` for `z ≥ 2973`. -/
theorem oddMertens_upper (hD : DusartMertensUpperPremise) (z : ℕ) (hz : (2973 : ℝ) ≤ z) :
    ∏ p ∈ oddPrimesLE (z : ℝ), (1 - 1 / (p : ℝ)) ≤
      (4 / 3) * (1 + 1 / 1715) / Real.log z := by
  have h := hD z hz
  rw [Nat.floor_natCast] at h
  have hz2 : 2 ≤ z := by exact_mod_cast (show (2 : ℝ) ≤ z by linarith)
  rw [oddPrimes_prod_eq_half z hz2] at h
  have hlog : 7 ≤ Real.log z := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have : Real.exp 7 ≤ 2973 := by
      have := Real.exp_one_lt_d9
      calc Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 2.7182818286 ^ 7 := by gcongr
        _ ≤ 2973 := by norm_num
    linarith
  have hl0 : 0 < Real.log z := by linarith
  have hc : 1 / (5 * Real.log z ^ 3) ≤ 1 / 1715 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_le_pow_left₀ (by norm_num) hlog 3]
  have hE := exp_neg_gamma_le
  have hE0 := Real.exp_pos (-Real.eulerMascheroniConstant)
  have : Real.exp (-Real.eulerMascheroniConstant) / Real.log z * (1 + 1 / (5 * Real.log z ^ 3))
      ≤ (2 / 3) * (1 + 1 / 1715) / Real.log z := by
    rw [div_mul_eq_mul_div]
    gcongr
  have hfin : (1 / 2) * ∏ p ∈ oddPrimesLE (z : ℝ), (1 - 1 / (p : ℝ)) ≤
      (2 / 3) * (1 + 1 / 1715) / Real.log z := h.trans this
  have : (4 / 3) * (1 + 1 / 1715) / Real.log z = 2 * ((2 / 3) * (1 + 1 / 1715) / Real.log z) := by
    ring
  rw [this]; linarith

end GoldbachBelowTwo.Distribution.WP57.T10
