import Mathlib

/-!
# Numerical error summations of §3.1–3.2 (proved, exact rational arithmetic)

Every inequality below is a displayed numerical claim of `transfer.tex` / `distribution.tex`
whose proof is pure arithmetic once the analytic estimates are granted. Labels refer to the
paragraph of `transfer.tex` in which the claim appears.

* `ordinary_density_total`   : `2·10^1900·750^900·10^-9000 < 10^-4500`
* `deep_parents_total`       : `10^1900·750^900·(8/α) < 10^4820`, `α = 10^-320`
* `external_coeff_total`     : `100·10^169·32·5^440·(1600^441-1)/1599 < 10^1900`
* `deep_cutoff`, `shallow_cutoff`, `deep_prime_exponent` : terminal cutoffs exceed
  `10^-310`, `9·10^-21`, and the depth-440 prime exponent is `≥ 10^-320`
* `truncation_term`, `truncation_total` : rough-quotient truncation `< 10^-16000`, `< 10^-14000`
* `common_errors_total`      : Prop. `transfer-count`, common errors `< 10^-4499`
* `shallow_density_total`, `shallow_geometric_weight`
* `tensor_norm_bound`        : `4(J+901){3(5·10^30000+1)}^{J+900}((J+900)!)^3(1+10^13000)^900
                                < 10^{10^13007}` with `J = 10^13001`
* `table_*`                  : internal consistency of the table of Lemma `transfer-pp`
-/

namespace GoldbachBelowTwo.Distribution

set_option exponentiation.threshold 2000000
set_option maxRecDepth 200000

/-- Total ordinary density error (deep column). -/
theorem ordinary_density_total :
    (2 : ℚ) * 10 ^ 1900 * 750 ^ 900 * (1 / 10 ^ 9000) < 1 / 10 ^ 4500 := by norm_num

/-- Absolute weights of all normalised deep parents: `< 10^4820` (with `α = 10^-320`). -/
theorem deep_parents_total :
    (10 : ℚ) ^ 1900 * 750 ^ 900 * (8 / (1 / 10 ^ 320)) < 10 ^ 4820 := by norm_num

/-- Absolute external coefficient of all histories: `< 10^1900`. -/
theorem external_coeff_total :
    (100 : ℚ) * 10 ^ 169 * 32 * 5 ^ 440 * (1600 ^ 441 - 1) / 1599 < 10 ^ 1900 := by norm_num

/-- Deep effective terminal cutoff `(417/5000)/(6·5^440) > 10^-310`. -/
theorem deep_cutoff : (1 : ℚ) / 10 ^ 310 < (417 / 5000) / (6 * 5 ^ 440) := by norm_num

/-- Shallow effective terminal cutoff `(417/5000)/(6·5^26) > 9·10^-21`. -/
theorem shallow_cutoff : (9 : ℚ) / 10 ^ 21 < (417 / 5000) / (6 * 5 ^ 26) := by norm_num

/-- Original prime exponent at depth `d ≤ 440`: `(417/5000)/(24·4^d) ≥ 10^-320`. -/
theorem deep_prime_exponent {d : ℕ} (hd : d ≤ 440) :
    (1 : ℚ) / 10 ^ 320 ≤ (417 / 5000) / (24 * 4 ^ d) := by
  have h : (4 : ℚ) ^ d ≤ 4 ^ 440 := pow_le_pow_right₀ (by norm_num) hd
  have h0 : (0 : ℚ) < 4 ^ d := by positivity
  calc (1 : ℚ) / 10 ^ 320 ≤ (417 / 5000) / (24 * 4 ^ 440) := by norm_num
    _ ≤ (417 / 5000) / (24 * 4 ^ d) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

/-- Marks along a depth-`440` path: `4 + 2·440 + 6 < 900`. -/
theorem deep_marks : 4 + 2 * 440 + 6 < 900 := by norm_num

/-- Rough-quotient truncation, first term (`α = 10^-320`), using `e < 2.7182818286`:
`4000 α^{-2} 750^900 (750e/19999)^19999 < 10^-16000`. -/
theorem truncation_term :
    4000 * (10 : ℝ) ^ 640 * 750 ^ 900 * (750 * Real.exp 1 / 19999) ^ 19999 < 1 / 10 ^ 16000 := by
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have hq : 750 * Real.exp 1 / 19999 ≤ 51 / 500 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
  have hpow : (750 * Real.exp 1 / 19999) ^ 19999 ≤ ((51 : ℝ) / 500) ^ 19999 :=
    pow_le_pow_left₀ (by positivity) hq _
  have hnum : 4000 * (10 : ℝ) ^ 640 * 750 ^ 900 * ((51 : ℝ) / 500) ^ 19999 < 1 / 10 ^ 16000 := by
    norm_num
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpow (by positivity)) hnum

/-- Truncation summed over coarse histories: `10^1900 · 2 · 10^-16000 < 10^-14000`. -/
theorem truncation_total : (10 : ℚ) ^ 1900 * (2 * (1 / 10 ^ 16000)) < 1 / 10 ^ 14000 := by
  norm_num

/-- **Prop. `transfer-count`, common errors.** Progression (`10^-9000`, §3.1 and
Lemma `transfer-pp` outer weights), marked integration (`10^-9000`), ordinary terminal
density (`10^-4500`), rough-quotient truncation (`10^-14000`) and square/unit exceptions
(`10^-9000`) total less than `10^-4499` (in units `H_N`). -/
theorem common_errors_total {eProg eMark eDens eTrunc eSq : ℝ}
    (h1 : eProg < 1 / 10 ^ 9000) (h2 : eMark < 1 / 10 ^ 9000) (h3 : eDens < 1 / 10 ^ 4500)
    (h4 : eTrunc < 1 / 10 ^ 14000) (h5 : eSq < 1 / 10 ^ 9000) :
    eProg + eMark + eDens + eTrunc + eSq < 1 / 10 ^ 4499 := by
  have key : (1 : ℝ) / 10 ^ 9000 + 1 / 10 ^ 9000 + 1 / 10 ^ 4500 + 1 / 10 ^ 14000 + 1 / 10 ^ 9000
      < 1 / 10 ^ 4499 := by norm_num
  generalize (1 : ℝ) / 10 ^ 9000 = a at *
  generalize (1 : ℝ) / 10 ^ 4500 = b at *
  generalize (1 : ℝ) / 10 ^ 14000 = c at *
  generalize (1 : ℝ) / 10 ^ 4499 = e at *
  linarith

/-- Shallow column ordinary density: `2·10^279·52^60·10^-400 < 2·10^-18`. -/
theorem shallow_density_total :
    (2 : ℚ) * 10 ^ 279 * 52 ^ 60 * (1 / 10 ^ 400) < 2 / 10 ^ 18 := by norm_num

/-- Shallow geometric weight: `10^300 (2/h₁)^573 10^10 < 10^1800000`,
`h₁ = 10^-2500 (1+10^300)^-2`. -/
theorem shallow_geometric_weight :
    (10 : ℕ) ^ 300 * (2 * 10 ^ 2500 * (1 + 10 ^ 300) ^ 2) ^ 573 * 10 ^ 10 < 10 ^ 1800000 := by
  decide +kernel

/-! ### The tensor-coefficient norm `F < 10^{10^13007}` (never evaluated) -/

/-- Generic form: if `M ≤ 10^a`, `4(M+1) ≤ 10^c`, `3(Q+1) ≤ 10^q`, `1 + T ≤ 10^s`, then
`4(M+1)·(3(Q+1))^M·(M!)^3·(1+T)^r ≤ 10^(c + q M + 3 a M + s r)`. -/
theorem tensor_norm_generic {M Q T r a c q s : ℕ} (hM : M ≤ 10 ^ a) (hc : 4 * (M + 1) ≤ 10 ^ c)
    (hq : 3 * (Q + 1) ≤ 10 ^ q) (hs : 1 + T ≤ 10 ^ s) :
    4 * (M + 1) * (3 * (Q + 1)) ^ M * (M.factorial) ^ 3 * (1 + T) ^ r
      ≤ 10 ^ (c + q * M + 3 * a * M + s * r) := by
  have h1 : (3 * (Q + 1)) ^ M ≤ 10 ^ (q * M) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hq M
  have h2 : (M.factorial) ^ 3 ≤ 10 ^ (3 * a * M) := by
    calc (M.factorial) ^ 3 ≤ (M ^ M) ^ 3 := Nat.pow_le_pow_left (Nat.factorial_le_pow M) 3
      _ ≤ ((10 ^ a) ^ M) ^ 3 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hM M) 3
      _ = 10 ^ (3 * a * M) := by rw [← pow_mul, ← pow_mul]; ring_nf
  have h3 : (1 + T) ^ r ≤ 10 ^ (s * r) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hs r
  calc 4 * (M + 1) * (3 * (Q + 1)) ^ M * (M.factorial) ^ 3 * (1 + T) ^ r
      ≤ 10 ^ c * 10 ^ (q * M) * 10 ^ (3 * a * M) * 10 ^ (s * r) := by
        gcongr
    _ = 10 ^ (c + q * M + 3 * a * M + s * r) := by rw [← pow_add, ← pow_add, ← pow_add]

/-- Instantiable form (all huge numbers kept abstract). -/
theorem tensor_norm_of (J Q T K W : ℕ) (hJle : J + 900 ≤ W) (hW : W = 10 ^ 13002)
    (hc : 4 * (J + 900 + 1) ≤ 10 ^ 13003) (hq : 3 * (Q + 1) ≤ 10 ^ 30002)
    (hs : 1 + T ≤ 10 ^ 13001) (hK : 13003 + 30002 * W + 3 * 13002 * W + 13001 * 900 < K) :
    4 * (J + 901) * (3 * (Q + 1)) ^ (J + 900) * ((J + 900).factorial) ^ 3 * (1 + T) ^ 900
      < 10 ^ K := by
  have key := tensor_norm_generic (r := 900) (hW ▸ hJle) hc hq hs
  have hM : J + 901 = J + 900 + 1 := rfl
  rw [hM]
  refine lt_of_le_of_lt key (Nat.pow_lt_pow_right (by norm_num) ?_)

  calc 13003 + 30002 * (J + 900) + 3 * 13002 * (J + 900) + 13001 * 900
      ≤ 13003 + 30002 * W + 3 * 13002 * W + 13001 * 900 := by gcongr
    _ < K := hK

/-- **Tensor coefficient norm of the deep modulus** (`transfer.tex`, after Lemma
`transfer-pp`): with `J = 10^13001`,
`4(J+901){3(5·10^30000+1)}^{J+900}((J+900)!)^3(1+10^13000)^900 < 10^{10^13007}`. -/
theorem tensor_norm_bound :
    4 * (10 ^ 13001 + 901) * (3 * (5 * 10 ^ 30000 + 1)) ^ (10 ^ 13001 + 900)
      * ((10 ^ 13001 + 900).factorial) ^ 3 * (1 + 10 ^ 13000) ^ 900 < 10 ^ (10 ^ 13007) :=
  tensor_norm_of (10 ^ 13001) (5 * 10 ^ 30000) (10 ^ 13000) (10 ^ 13007) (10 ^ 13002)
    (by norm_num) rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### Internal consistency of the table of Lemma `transfer-pp` -/

/-- `m = 6k` (Heath–Brown factors), divisor exponent `m - 2`, `K = 2^{m+14}`,
`A' = 10 + 4m + 24`, in both columns. -/
theorem table_deep : 125400 = 6 * 20900 ∧ 125398 = 125400 - 2 ∧ 125414 = 125400 + 14 ∧
    501634 = 10 + 4 * 125400 + 24 := by norm_num

theorem table_shallow : 3438 = 6 * 573 ∧ 3436 = 3438 - 2 ∧ 3452 = 3438 + 14 ∧
    13786 = 10 + 4 * 3438 + 24 := by norm_num

/-- `distribution.tex`: "The second exponent is `376200+125400+3−501634 = −31`". -/
theorem second_exponent : (376200 : ℤ) + 125400 + 3 - 501634 = -31 := by norm_num

/-- Original prime variables after truncation: `900 + 19999 < 20900`. -/
theorem truncation_prime_count : 900 + 19999 < 20900 := by norm_num

/-- `(k!)^3 ≤ 20900^62700` for `k ≤ 20900`. -/
theorem factorial_cube_le {k : ℕ} (hk : k ≤ 20900) : (k.factorial) ^ 3 ≤ 20900 ^ 62700 := by
  calc (k.factorial) ^ 3 ≤ (k ^ k) ^ 3 := Nat.pow_le_pow_left (Nat.factorial_le_pow k) 3
    _ ≤ (20900 ^ k) ^ 3 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hk k) 3
    _ ≤ (20900 ^ 20900) ^ 3 := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) hk) 3
    _ = 20900 ^ 62700 := by rw [← pow_mul]

/-- `e₀ = min(10^-320/32, 10^-13000/8, .001) = 10^-13000/8` (deep column). -/
theorem e0_deep : min (min ((1 : ℚ) / 10 ^ 320 / 32) (1 / 10 ^ 13000 / 8)) (1 / 1000)
    = 1 / 10 ^ 13000 / 8 := by
  have h1 : (1 : ℚ) / 10 ^ 13000 / 8 ≤ 1 / 10 ^ 320 / 32 := by norm_num
  have h2 : (1 : ℚ) / 10 ^ 13000 / 8 ≤ 1 / 1000 := by norm_num
  rw [min_eq_right h1, min_eq_left h2]

/-- Square/unit check of Prop. `transfer-count` (eight-band weight): `(10+3·C(11,2))/10 < 18`. -/
theorem eight_band_pointwise : ((10 : ℚ) + 3 * (Nat.choose 11 2)) / 10 < 18 := by
  norm_num [Nat.choose]

/-- Positive two-mark families: `12a > 1` for `a = 417/5000`. -/
theorem twelve_a : (1 : ℚ) < 12 * (417 / 5000) := by norm_num

end GoldbachBelowTwo.Distribution
