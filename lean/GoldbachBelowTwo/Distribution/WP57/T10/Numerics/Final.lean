import GoldbachBelowTwo.Distribution.WP57.T10.Numerics.Mertens

/-! T10 numerics `TwoFormNumericsStatement (1/10^320) (E 7 14000)` from Dusart's upper bound. -/

namespace GoldbachBelowTwo.Distribution.WP57.T10

open Finset GoldbachBelowTwo GoldbachBelowTwo.Distribution.WP57

theorem sq_le_exp_div_eight (x : ℝ) (hx : 3072 ≤ x) : x ^ 2 ≤ Real.exp (x / 8) := by
  have h := Real.pow_div_factorial_le_exp (x := x / 8) (by linarith) 3
  have h6 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h6] at h
  have : x ^ 2 ≤ (x / 8) ^ 3 / 6 := by
    have : (x / 8) ^ 3 / 6 = x ^ 2 * (x / 3072) := by ring
    rw [this]
    have : 1 ≤ x / 3072 := by rw [le_div_iff₀ (by norm_num)]; linarith
    nlinarith [sq_nonneg x]
  linarith

theorem twoFormNumerics_gen (hD : DusartMertensUpperPremise) (α : ℝ) (N₀ : ℕ)
    (hlarge : ∀ N : ℕ, N₀ ≤ N → (1000000 : ℝ) ≤ α * Real.log N) :
    TwoFormNumericsStatement α N₀ := by
  intro N D₁ _ hN hD₁ hα
  have hx6 := hlarge N hN
  set x : ℝ := α * Real.log N with hx
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp [hx] at hx6
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hy : (N : ℝ) ^ (α / 16) = Real.exp (x / 16) := by
    rw [Real.rpow_def_of_pos hNpos, hx]; congr 1; ring
  have hNa : (N : ℝ) ^ α = Real.exp x := by
    rw [Real.rpow_def_of_pos hNpos, hx]; congr 1; ring
  rw [hNa] at hα
  rw [hy]
  set y := Real.exp (x / 16) with hydef
  have hy1 : x / 16 + 1 ≤ y := Real.add_one_le_exp _
  have hy0 : 0 ≤ y := by positivity
  set z := ⌊y⌋₊ with hzdef
  have hzle : (z : ℝ) ≤ y := Nat.floor_le hy0
  have hzge : y - 1 ≤ z := by linarith [Nat.lt_floor_add_one y]
  have hz2973 : (2973 : ℝ) ≤ z := by linarith
  have hlogz : x / 16 * (99 / 100) ≤ Real.log z := by
    have h1 : y / 2 ≤ z := by linarith
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by norm_num), hydef, Real.log_exp] at this
    have := Real.log_two_lt_d9
    linarith
  have hlog7 : 7 ≤ Real.log z := by linarith
  refine ⟨hN0, hlog7, ?_⟩
  -- Mertens
  have hP0 : 0 ≤ ∏ p ∈ oddPrimesLE (z : ℝ), (1 - 1 / (p : ℝ)) := prod_nonneg fun p hp => by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.1.one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  have hxpos : 0 < x := by linarith
  have hP : ∏ p ∈ oddPrimesLE (z : ℝ), (1 - 1 / (p : ℝ)) ≤ 22 / x := by
    have h1 := oddMertens_upper hD z hz2973
    have h2 : (4 / 3) * (1 + 1 / 1715) / Real.log z ≤ (4 / 3) * (1 + 1 / 1715) / (x / 16 * (99 / 100)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogz
    have h3 : (4 / 3) * (1 + 1 / 1715) / (x / 16 * (99 / 100)) ≤ 22 / x := by
      rw [div_le_div_iff₀ (by positivity) hxpos]; nlinarith
    linarith
  -- factor
  have hc : (((z + 1 : ℕ) : ℝ) - 2) = (z : ℝ) - 1 := by push_cast; ring
  have hinv : 1 / (((z + 1 : ℕ) : ℝ) - 2) ≤ 1 / 101 := by
    rw [hc]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hFpos : (100 / 101 : ℝ) ≤ 1 - 1 / (((z + 1 : ℕ) : ℝ) - 2) := by linarith
  have hCN0 := CN_pos N
  have hF : CN N / (1 - 1 / (((z + 1 : ℕ) : ℝ) - 2)) ≤ CN N * (101 / 100) :=
    (div_le_div_of_nonneg_left hCN0.le (by norm_num) hFpos).trans (le_of_eq (by ring))
  have hfl : ((N / D₁ : ℕ) : ℝ) ≤ (N : ℝ) / D₁ := Nat.cast_div_le
  have hA : (∏ p ∈ oddPrimesLE (z : ℝ), (1 - 1 / (p : ℝ))) ^ 2 * (CN N / (1 - 1 / (((z + 1 : ℕ) : ℝ) - 2))) ≤ (22 / x) ^ 2 * (CN N * (101 / 100)) :=
    mul_le_mul (pow_le_pow_left₀ hP0 hP 2) hF (div_nonneg hCN0.le (by linarith)) (by positivity)
  have hB : (5 / 2) * ((N / D₁ : ℕ) : ℝ) * ((∏ p ∈ oddPrimesLE (z : ℝ), (1 - 1 / (p : ℝ))) ^ 2 * (CN N / (1 - 1 / (((z + 1 : ℕ) : ℝ) - 2)))) ≤
      (5 / 2) * ((N : ℝ) / D₁) * ((22 / x) ^ 2 * (CN N * (101 / 100))) :=
    mul_le_mul (by gcongr) hA (mul_nonneg (sq_nonneg _) (div_nonneg hCN0.le (by linarith)))
      (by positivity)
  -- remainder
  have hQ := prod_one_add_six_le z
  have hQ0 : 0 ≤ ∏ p ∈ oddPrimesLE (z : ℝ), (1 + 6 / (p : ℝ)) := prod_nonneg fun p _ => by positivity
  have hR : 2 * ((((z ^ 4) ^ 2 : ℕ)) : ℝ) * ∏ p ∈ oddPrimesLE (z : ℝ), (1 + 6 / (p : ℝ)) ≤
      128 * Real.exp (14 * (x / 16)) := by
    have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
    have e1 : (((z ^ 4) ^ 2 : ℕ) : ℝ) ≤ (y ^ 4) ^ 2 := by push_cast; gcongr
    have e2 : ((z : ℝ) + 1) ^ 6 ≤ (2 * y) ^ 6 := by gcongr; linarith
    have e3 : Real.exp (14 * (x / 16)) = y ^ 14 := by rw [hydef, ← Real.exp_nat_mul]; norm_num
    rw [e3]
    calc 2 * ((((z ^ 4) ^ 2 : ℕ)) : ℝ) * ∏ p ∈ oddPrimesLE (z : ℝ), (1 + 6 / (p : ℝ))
        ≤ 2 * (y ^ 4) ^ 2 * (2 * y) ^ 6 := by
          apply mul_le_mul (by linarith) (hQ.trans e2) hQ0 (by positivity)
      _ = 128 * y ^ 14 := by ring
  -- combine
  set M := CN N * N / (D₁ * x ^ 2) with hM
  have hD0 : (0 : ℝ) < D₁ := by exact_mod_cast hD₁
  have hmain : (5 / 2) * ((N : ℝ) / D₁) * ((22 / x) ^ 2 * (CN N * (101 / 100))) =
      (122210 / 100) * M := by
    rw [hM]; field_simp; ring
  have hMlow : Real.exp x / 2 / x ^ 2 ≤ M := by
    have hMe : M = CN N * ((N : ℝ) / D₁) / x ^ 2 := by rw [hM]; ring
    rw [hMe]
    apply div_le_div_of_nonneg_right _ (sq_nonneg x)
    have h1 : Real.exp x ≤ N / D₁ := hα
    have hC2 := (half_le_C2).trans (C2_le_CN N)
    nlinarith [Real.exp_pos x]
  have hrem : 128 * Real.exp (14 * (x / 16)) ≤ 778 * M := by
    have hsq := sq_le_exp_div_eight x (by linarith)
    have hsplit : Real.exp x = Real.exp (14 * (x / 16)) * Real.exp (x / 8) := by
      rw [← Real.exp_add]; congr 1; ring
    have h7 := Real.exp_pos (14 * (x / 16))
    have : 128 * Real.exp (14 * (x / 16)) ≤ 389 * Real.exp x / x ^ 2 := by
      rw [le_div_iff₀ (by positivity), hsplit]
      nlinarith [mul_le_mul_of_nonneg_left hsq h7.le]
    have h' : 389 * Real.exp x / x ^ 2 = 778 * (Real.exp x / 2 / x ^ 2) := by ring
    rw [h'] at this
    linarith
  have hgoal : 2001 * CN N * N / (D₁ * x ^ 2) = 2001 * M := by rw [hM]; ring
  rw [hgoal]
  refine (add_le_add (hB.trans hmain.le) hR).trans ?_
  have hM0 : 0 ≤ Real.exp x / 2 / x ^ 2 := by positivity
  linarith

theorem large_of_E (N : ℕ) (hN : E 7 14000 ≤ N) :
    (1000000 : ℝ) ≤ 1 / 10 ^ 320 * Real.log N := by
  have hL : (10 : ℝ) ^ 14000 ≤ Real.log N := log_ge_of_E 14000 N hN
  have hL' : (10 : ℝ) ^ 6 * 10 ^ 320 ≤ Real.log N := by
    rw [← pow_add]; exact (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hL
  have h6 : (1000000 : ℝ) = 10 ^ 6 := by norm_num
  rw [h6, one_div_mul_eq_div, le_div_iff₀ (by positivity)]
  exact hL'

theorem twoFormNumerics_of_dusart (hD : DusartMertensUpperPremise) :
    TwoFormNumericsStatement (1 / 10 ^ 320) (E 7 14000) :=
  twoFormNumerics_gen hD _ _ large_of_E

/-- **T10 from Dusart's upper Mertens bound.** -/
theorem twoFormSelbergDeep_of_dusart : TwoFormSelbergDeepPremise :=
  twoFormSelbergDeep_of_numerics twoFormNumerics_of_dusart

end GoldbachBelowTwo.Distribution.WP57.T10
