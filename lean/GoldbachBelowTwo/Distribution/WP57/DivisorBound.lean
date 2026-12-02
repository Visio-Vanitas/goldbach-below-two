import GoldbachBelowTwo.Distribution.RoughSW

/-!
# WP-5: the explicit divisor bound `τ(n)^c ≤ D(c,e) n^e`

`distribution.tex` §3.1 and `transfer.tex` (proof of Lemma `transfer-pp`):
`D(c,e) := (1 - 2^{-e/c})^{-c⌊2^{c/e}⌋}` (`c > 0`), and `τ(n)^c ≤ D(c,e) n^e`, "by treating
primes `p ≤ 2^{c/e}` by geometric series and using `(j+1)^c ≤ p^{je}` at the other primes".
`τ` is `Distribution.tau` (as in `DistSequences.β_bound`).
-/

open Real

namespace GoldbachBelowTwo.Distribution.WP57

open GoldbachBelowTwo.Distribution

/-- `D(c,e) = (1 - 2^{-e/c})^{-c⌊2^{c/e}⌋}`. -/
noncomputable def divD (c e : ℝ) : ℝ :=
  (1 - (2 : ℝ) ^ (-e / c)) ^ (-(c * (⌊(2 : ℝ) ^ (c / e)⌋₊ : ℝ)))

/-- `(j+1) x^j ≤ 1/(1-x)` for `0 ≤ x < 1`. -/
theorem succ_mul_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (j : ℕ) :
    ((j : ℝ) + 1) * x ^ j ≤ 1 / (1 - x) := by
  have h1 : ((j : ℝ) + 1) * x ^ j ≤ ∑ i ∈ Finset.range (j + 1), x ^ i := by
    have : ∑ i ∈ Finset.range (j + 1), x ^ j ≤ ∑ i ∈ Finset.range (j + 1), x ^ i :=
      Finset.sum_le_sum fun i hi =>
        pow_le_pow_of_le_one hx0 hx1.le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    simpa [Finset.sum_const, nsmul_eq_mul] using this
  have h2 : ∑ i ∈ Finset.range (j + 1), x ^ i ≤ 1 / (1 - x) := by
    rw [geom_sum_eq hx1.ne, le_div_iff₀ (by linarith)]
    have : 0 ≤ x ^ (j + 1) := pow_nonneg hx0 _
    rw [div_mul_eq_mul_div, div_le_iff_of_neg (by linarith)]
    nlinarith
  linarith

/-- Small primes: `(j+1)^c ≤ (1-2^{-e/c})^{-c} p^{ej}` for every `p ≥ 2`. -/
theorem local_small {c e p : ℝ} (hc : 0 < c) (he : 0 < e) (hp : 2 ≤ p) (j : ℕ) :
    ((j : ℝ) + 1) ^ c ≤ (1 - (2 : ℝ) ^ (-e / c)) ^ (-c) * p ^ (e * j) := by
  set x : ℝ := (2 : ℝ) ^ (-e / c)
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    have : 0 < e / c := div_pos he hc
    rw [neg_div]; linarith)
  have hg := succ_mul_pow_le hx0.le hx1 j
  have hpow : (((j : ℝ) + 1) * x ^ j) ^ c ≤ (1 / (1 - x)) ^ c :=
    Real.rpow_le_rpow (by positivity) hg hc.le
  have hxj : (x ^ j) ^ c = (2 : ℝ) ^ (-(e * j)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num)]
    congr 1; field_simp
  rw [Real.mul_rpow (by positivity) (by positivity), hxj,
    Real.div_rpow (by norm_num) (by linarith), Real.one_rpow] at hpow
  have h2 : (2 : ℝ) ^ (e * j) ≤ p ^ (e * j) :=
    Real.rpow_le_rpow (by norm_num) hp (by positivity)
  have hneg : (1 - x) ^ (-c) = 1 / (1 - x) ^ c := by
    rw [Real.rpow_neg (by linarith), one_div]
  rw [hneg]
  have h2pos : 0 < (2 : ℝ) ^ (e * j) := by positivity
  have hmul : ((j : ℝ) + 1) ^ c ≤ 1 / (1 - x) ^ c * (2 : ℝ) ^ (e * j) := by
    have := mul_le_mul_of_nonneg_right hpow h2pos.le
    rw [mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero,
      mul_one] at this
    exact this
  calc _ ≤ 1 / (1 - x) ^ c * (2 : ℝ) ^ (e * j) := hmul
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by
        have : 0 < (1 - x) ^ c := Real.rpow_pos_of_pos (by linarith) c
        positivity)

/-- Large primes: `(j+1)^c ≤ p^{ej}` when `p > 2^{c/e}`. -/
theorem local_large {c e p : ℝ} (hc : 0 < c) (he : 0 < e) (hp : (2 : ℝ) ^ (c / e) < p)
    (j : ℕ) : ((j : ℝ) + 1) ^ c ≤ p ^ (e * j) := by
  have hp0 : 0 < p := lt_trans (by positivity) hp
  have hpe : (2 : ℝ) ^ c ≤ p ^ e := by
    have := Real.rpow_le_rpow (by positivity) hp.le he.le
    rwa [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ he.ne'] at this
  have hj : (j : ℝ) + 1 ≤ 2 ^ j := by
    have := Nat.lt_two_pow_self (n := j)
    exact_mod_cast this
  calc ((j : ℝ) + 1) ^ c ≤ ((2 : ℝ) ^ j) ^ c := Real.rpow_le_rpow (by positivity) hj hc.le
    _ = ((2 : ℝ) ^ c) ^ j := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul (by norm_num), mul_comm]
    _ ≤ (p ^ e) ^ j := pow_le_pow_left₀ (by positivity) hpe j
    _ = p ^ (e * j) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]

/-- **Divisor bound (proved).** `τ(n)^c ≤ D(c,e) n^e` for `n ≥ 1`, `c, e > 0`. -/
theorem tau_rpow_le {c e : ℝ} (hc : 0 < c) (he : 0 < e) {n : ℕ} (hn : n ≠ 0) :
    tau n ^ c ≤ divD c e * (n : ℝ) ^ e := by
  classical
  set y : ℝ := (1 - (2 : ℝ) ^ (-e / c)) ^ (-c)
  set T : ℝ := (2 : ℝ) ^ (c / e)
  have hx1 : (2 : ℝ) ^ (-e / c) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by
    have : 0 < e / c := div_pos he hc
    rw [neg_div]; linarith)
  have hx0 : 0 < (2 : ℝ) ^ (-e / c) := by positivity
  have hy1 : 1 ≤ y := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith)
    (by linarith)
  set P := n.primeFactors
  set f := n.factorization
  set B : ℕ → ℝ := fun p => if (p : ℝ) ≤ T then y else 1
  have htau : tau n = ∏ p ∈ P, ((f p : ℝ) + 1) := by
    unfold tau; rw [Nat.card_divisors hn]; push_cast; rfl
  have hn' : (n : ℝ) ^ e = ∏ p ∈ P, (p : ℝ) ^ (e * f p) := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    rw [← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
  have hloc : ∀ p ∈ P, ((f p : ℝ) + 1) ^ c ≤ B p * (p : ℝ) ^ (e * f p) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases h : (p : ℝ) ≤ T
    · simp only [B, h, ite_true]; exact local_small hc he hp2 _
    · simp only [B, h, ite_false, one_mul]; exact local_large hc he (not_le.mp h) _
  have hprod : tau n ^ c ≤ (∏ p ∈ P, B p) * (n : ℝ) ^ e := by
    rw [htau, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity), hn',
      ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun p _ => by positivity) hloc
  have hB : ∏ p ∈ P, B p = y ^ (P.filter (fun p : ℕ => (p : ℝ) ≤ T)).card := by
    simp only [B]; rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hcard : (P.filter (fun p : ℕ => (p : ℝ) ≤ T)).card ≤ ⌊T⌋₊ := by
    calc _ ≤ (Finset.Icc 1 ⌊T⌋₊).card := Finset.card_le_card (by
          intro p hp
          simp only [Finset.mem_filter, P] at hp
          simp only [Finset.mem_Icc]
          exact ⟨(Nat.prime_of_mem_primeFactors hp.1).one_le, Nat.le_floor hp.2⟩)
      _ = ⌊T⌋₊ := by simp
  have hD : divD c e = y ^ ⌊T⌋₊ := by
    unfold divD
    rw [show -(c * (⌊T⌋₊ : ℝ)) = (-c) * (⌊T⌋₊ : ℝ) by ring,
      Real.rpow_mul (by linarith), Real.rpow_natCast]
  rw [hD]
  calc tau n ^ c ≤ (∏ p ∈ P, B p) * (n : ℝ) ^ e := hprod
    _ ≤ y ^ ⌊T⌋₊ * (n : ℝ) ^ e := by
        rw [hB]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hy1 hcard) (by positivity)

end GoldbachBelowTwo.Distribution.WP57
