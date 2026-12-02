import GoldbachBelowTwo.Distribution.RoughSW

/-!
# Numerics of Lemma `dist-rough-sw` for small moduli (WP-2)

Paper: "For `j < 64(log x)^{2b}` use … `h := 1/(384(log x)^b)`. The displayed bound for `t`
gives `δt³/2 ≥ (37b+19)t + 100 log 10 + 25 log 2`, which pays for the integral and both
endpoint errors."

* `key_numeric` : with `P = (log x)^b`, `h = 1/(384P)`,
  `8·10^22 j^6 (1+log w)^19 h^{-24} exp(-log U/log w) ≤ 1/P`.
* `eight_logpow_le_of_threshold` : `8 (log x)^b ≤ U`.
No premise.
-/

open Real

namespace GoldbachBelowTwo.Distribution.RoughSWProof

open GoldbachBelowTwo.Distribution

theorem exp_K_eq :
    Real.exp (100 * Real.log 10 + 25 * Real.log 2) = (10 : ℝ) ^ 100 * 2 ^ 25 := by
  rw [Real.exp_add, show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num,
    show (25 : ℝ) = ((25 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (by norm_num), Real.exp_log (by norm_num)]

theorem key_numeric {δ b x U w : ℝ} {A B : ℕ} (H : RoughSWHyp δ b x U w A B) {j : ℕ}
    (hj : SmallModulus x b j) :
    8 * (10 : ℝ) ^ 22 * (j : ℝ) ^ 6 * (1 + Real.log w) ^ 19 /
      (1 / (384 * Real.log x ^ b)) ^ 24 * Real.exp (-Real.log U / Real.log w)
      ≤ 1 / Real.log x ^ b := by
  unfold SmallModulus at hj
  set L := Real.log x with hLdef
  set t := Real.log L with htdef
  have hL : 0 < L := Real.log_pos H.hx
  have hLt : L = Real.exp t := (Real.exp_log hL).symm
  have ht8 : 8 ≤ t := H.ht8
  have ht0 : 0 < t := by linarith
  set P := L ^ b with hPdef
  have hP : P = Real.exp (b * t) := by
    rw [hPdef, Real.rpow_def_of_pos hL, ← htdef]; ring_nf
  have hPpos : 0 < P := by rw [hP]; exact Real.exp_pos _
  have hU1 : 1 < U := lt_of_lt_of_le (Real.one_lt_rpow H.hx H.hδ) H.hU
  have hUpos : 0 < U := by linarith
  -- `log U ≥ δ L`
  have hlogU : δ * L ≤ Real.log U := by
    have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith [H.hx]) δ) H.hU
    rwa [Real.log_rpow (by linarith [H.hx])] at this
  -- `4 ≤ log w ≤ 2L/t³`
  have hw4 : 4 ≤ Real.log w := by
    have := Real.log_le_log (Real.exp_pos 4) H.hw4
    rwa [Real.log_exp] at this
  have hwpos : 0 < w := lt_of_lt_of_le (Real.exp_pos 4) H.hw4
  have hwle : Real.log w ≤ 2 * L / t ^ 3 := by
    have := Real.log_le_log hwpos H.hw
    rwa [Real.log_exp] at this
  have hlw : 0 < Real.log w := by linarith
  -- `1 + log w ≤ L`
  have ht3 : (512 : ℝ) ≤ t ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) ht8 3
    norm_num at this; linarith
  have hL9 : 9 ≤ L := by
    rw [hLt]; have := Real.add_one_le_exp t; linarith
  have h1w : 1 + Real.log w ≤ L := by
    have : 2 * L / t ^ 3 ≤ 2 * L / 512 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) ht3
    linarith
  -- `log U / log w ≥ δ t³/2`
  have hratio : δ * t ^ 3 / 2 ≤ Real.log U / Real.log w := by
    rw [le_div_iff₀ hlw]
    have h1 : δ * t ^ 3 / 2 * Real.log w ≤ δ * t ^ 3 / 2 * (2 * L / t ^ 3) :=
      mul_le_mul_of_nonneg_left hwle (by have := H.hδ; positivity)
    have h2 : δ * t ^ 3 / 2 * (2 * L / t ^ 3) = δ * L := by
      field_simp
    linarith
  have hexpU : Real.exp (-Real.log U / Real.log w) ≤ Real.exp (-(δ * t ^ 3 / 2)) := by
    apply Real.exp_le_exp.2
    rw [neg_div]; linarith
  -- threshold: `δ t³/2 ≥ (37b+19)t + K`
  have hK2 : (37 * b + 19) * t ≤ δ * t ^ 3 / 4 := by
    have h : 4 * (37 * b + 19) / δ ≤ t ^ 2 := H.ht2
    rw [div_le_iff₀ H.hδ] at h
    nlinarith
  have hK3 : 100 * Real.log 10 + 25 * Real.log 2 ≤ δ * t ^ 3 / 4 := by
    have h : 4 * (100 * Real.log 10 + 25 * Real.log 2) / δ ≤ t ^ 3 := H.ht3
    rw [div_le_iff₀ H.hδ] at h
    nlinarith
  -- bound the pieces
  have hj6 : (j : ℝ) ^ 6 ≤ 64 ^ 6 * Real.exp (12 * b * t) := by
    have : (j : ℝ) ^ 6 ≤ (64 * P ^ 2) ^ 6 := pow_le_pow_left₀ (by positivity) hj.le 6
    rw [mul_pow, ← pow_mul, hP, ← Real.exp_nat_mul] at this
    convert this using 3; push_cast; ring
  have hw19 : (1 + Real.log w) ^ 19 ≤ Real.exp (19 * t) := by
    have : (1 + Real.log w) ^ 19 ≤ L ^ 19 := pow_le_pow_left₀ (by linarith) h1w 19
    rw [hLt, ← Real.exp_nat_mul] at this
    convert this using 2 <;> (push_cast; ring)
  have hh24 : 1 / (1 / (384 * P)) ^ 24 = 384 ^ 24 * Real.exp (24 * b * t) := by
    rw [one_div_pow, one_div_one_div, mul_pow, hP, ← Real.exp_nat_mul,
      show ((24 : ℕ) : ℝ) * (b * t) = 24 * b * t by push_cast; ring]
  have hinvP : 1 / P = Real.exp (-(b * t)) := by rw [hP, Real.exp_neg, one_div]
  have hbig : 8 * (10 : ℝ) ^ 22 * 64 ^ 6 * 384 ^ 24 ≤ (10 : ℝ) ^ 100 * 2 ^ 25 := by norm_num
  have hexpsum : Real.exp (12 * b * t) * Real.exp (19 * t) * Real.exp (24 * b * t) *
      Real.exp (-(δ * t ^ 3 / 2)) * Real.exp (100 * Real.log 10 + 25 * Real.log 2)
      ≤ Real.exp (-(b * t)) := by
    simp only [← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  rw [exp_K_eq] at hexpsum
  have hE := Real.exp_pos (12 * b * t)
  have hE2 := Real.exp_pos (19 * t)
  have hE3 := Real.exp_pos (24 * b * t)
  have hE4 := Real.exp_pos (-(δ * t ^ 3 / 2))
  have hE5 := Real.exp_pos (-Real.log U / Real.log w)
  calc 8 * (10 : ℝ) ^ 22 * (j : ℝ) ^ 6 * (1 + Real.log w) ^ 19 /
      (1 / (384 * P)) ^ 24 * Real.exp (-Real.log U / Real.log w)
      = 8 * (10 : ℝ) ^ 22 * (j : ℝ) ^ 6 * (1 + Real.log w) ^ 19 *
        (1 / (1 / (384 * P)) ^ 24) * Real.exp (-Real.log U / Real.log w) := by ring
    _ ≤ 8 * (10 : ℝ) ^ 22 * (64 ^ 6 * Real.exp (12 * b * t)) * Real.exp (19 * t) *
        (384 ^ 24 * Real.exp (24 * b * t)) * Real.exp (-(δ * t ^ 3 / 2)) := by
        rw [hh24]
        gcongr
    _ = (8 * (10 : ℝ) ^ 22 * 64 ^ 6 * 384 ^ 24) * (Real.exp (12 * b * t) * Real.exp (19 * t) *
        Real.exp (24 * b * t) * Real.exp (-(δ * t ^ 3 / 2))) := by ring
    _ ≤ ((10 : ℝ) ^ 100 * 2 ^ 25) * (Real.exp (12 * b * t) * Real.exp (19 * t) *
        Real.exp (24 * b * t) * Real.exp (-(δ * t ^ 3 / 2))) := by gcongr
    _ ≤ Real.exp (-(b * t)) := by linarith
    _ = 1 / P := hinvP.symm

/-- From the threshold: `8 (log x)^b ≤ U`. -/
theorem eight_logpow_le_of_threshold {δ b x U w : ℝ} {A B : ℕ} (H : RoughSWHyp δ b x U w A B) :
    8 * Real.log x ^ b ≤ U := by
  set ℓ := Real.log x with hℓ
  set t := Real.log ℓ with ht
  have hℓpos : 0 < ℓ := Real.log_pos H.hx
  have hℓt : ℓ = Real.exp t := (Real.exp_log hℓpos).symm
  have ht8 : 8 ≤ t := H.ht8
  have ht0 : 0 ≤ t := by linarith
  have hδt : 4 * (37 * b + 19) ≤ δ * t ^ 2 := by
    have h : 4 * (37 * b + 19) / δ ≤ t ^ 2 := H.ht2
    rw [div_le_iff₀ H.hδ] at h
    linarith
  have hexp := cube_div_four_le_exp ht0
  have hlog8 : Real.log 8 < 3 := by
    have : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  have hb := H.hb
  have key : Real.log 8 + b * t ≤ δ * ℓ := by
    rw [hℓt]
    have h1 : δ * (t ^ 3 / 4) ≤ δ * Real.exp t := mul_le_mul_of_nonneg_left hexp H.hδ.le
    have h2 : t * (37 * b + 19) ≤ δ * (t ^ 3 / 4) := by nlinarith
    nlinarith
  have hpow : 8 * ℓ ^ b = Real.exp (Real.log 8 + b * t) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hℓpos, ← ht]
    ring_nf
  have hxδ : x ^ δ = Real.exp (δ * ℓ) := by
    rw [Real.rpow_def_of_pos (by linarith [H.hx]), hℓ]; ring_nf
  calc 8 * ℓ ^ b = Real.exp (Real.log 8 + b * t) := hpow
    _ ≤ Real.exp (δ * ℓ) := Real.exp_le_exp.2 key
    _ = x ^ δ := hxδ.symm
    _ ≤ U := H.hU

end GoldbachBelowTwo.Distribution.RoughSWProof
