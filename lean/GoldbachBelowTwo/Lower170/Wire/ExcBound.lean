import GoldbachBelowTwo.Lower170.Decomp.RowSetup

/-!
# Wire (1): the exceptional term `excSum key N ≤ ηx·H_N`, `ηx = 10^{-100}`

`excSum key N` runs over the primes `p ∣ N` (at most `log N / log 2` of them); for each, the
rough cofactor `N - p < N` has at most `11` prime factors (each `≥ N^{100/1149}`), so the row
value is at most `2^11`. Hence `excSum ≤ 2^11 · log N / log 2`, which is `≤ 10^{-100}·H_N`
since `H_N ≥ N/(2 log² N)` and `log N ≥ 10^{200}` on the range (`N ≥ E 7 14000`).
-/

namespace GoldbachBelowTwo.Lower170.Wire

open GoldbachBelowTwo SignedWeight Finset GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp

/-- `|s|·a ≤ log m` when `∏ s ∣ m` and each `ℓ ∈ s` has `a ≤ log ℓ`. -/
theorem card_mul_le_log {s : Finset ℕ} {m : ℕ} (hm : m ≠ 0) (hs : (∏ ℓ ∈ s, ℓ) ∣ m) {a : ℝ}
    (ha : ∀ ℓ ∈ s, a ≤ Real.log ℓ) (hpos : ∀ ℓ ∈ s, 0 < ℓ) :
    (s.card : ℝ) * a ≤ Real.log m := by
  have h1 : (s.card : ℝ) * a ≤ ∑ ℓ ∈ s, Real.log ℓ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum ha
  have h2 : ∑ ℓ ∈ s, Real.log ℓ = Real.log (∏ ℓ ∈ s, ℓ : ℕ) := by
    push_cast
    rw [Real.log_prod]
    intro ℓ hℓ; exact_mod_cast (hpos ℓ hℓ).ne'
  have hP0 : 0 < ∏ ℓ ∈ s, ℓ := Finset.prod_pos hpos
  have h3 : Real.log (∏ ℓ ∈ s, ℓ : ℕ) ≤ Real.log m :=
    Real.log_le_log (by exact_mod_cast hP0) (by exact_mod_cast Nat.le_of_dvd (by omega) hs)
  linarith

/-- A rough `m < N` has at most `11` distinct prime factors. -/
theorem card_primeFactors_rough {N m : ℕ} (hN : 1 < N) (hmN : m < N) (hr : IsRough N m) :
    m.primeFactors.card ≤ 11 := by
  have hm0 : m ≠ 0 := by have := hr.1; omega
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have h := card_mul_le_log (s := m.primeFactors) hm0 (Nat.prod_primeFactors_dvd m)
    (a := (100 / 1149 : ℝ) * Real.log N)
    (fun ℓ hℓ => by
      have := hr.2 ℓ hℓ
      rw [roughExp_cast] at this
      unfold logRatio at this
      rwa [le_div_iff₀ hlN] at this)
    (fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).pos)
  have hm : Real.log m < Real.log N :=
    Real.log_lt_log (by exact_mod_cast Nat.pos_of_ne_zero hm0) (by exact_mod_cast hmN)
  by_contra hc
  push Not at hc
  have : (12 : ℝ) ≤ m.primeFactors.card := by exact_mod_cast hc
  nlinarith

theorem rowValueAt_le_rough {key : List ℕ} (hk : MarkedKey key) {N m : ℕ} (hN : 1 < N)
    (hmN : m < N) (hr : IsRough N m) : (rowValueAt key (labels N m) : ℝ) ≤ 2048 := by
  rw [rowValueAt_labels hk]
  have h1 := Multiset.card_le_card (Multiset.filter_le
      (fun S => (key : Multiset ℕ) = S.map (bandLabel N))
      (Multiset.powersetCard key.length
        (m.primeFactors.val.filter (fun p => bandLabel N p < 16))))
  rw [Multiset.card_powersetCard] at h1
  have h2 := Nat.choose_le_two_pow (Multiset.card
    (m.primeFactors.val.filter (fun p => bandLabel N p < 16))) key.length
  have h3 : Multiset.card (m.primeFactors.val.filter (fun p => bandLabel N p < 16))
      ≤ m.primeFactors.card := Multiset.card_le_card (Multiset.filter_le _ _)
  have h4 := card_primeFactors_rough hN hmN hr
  have h5 : 2 ^ Multiset.card (m.primeFactors.val.filter (fun p => bandLabel N p < 16))
      ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : (Multiset.card (Multiset.filter
      (fun S => (key : Multiset ℕ) = S.map (bandLabel N))
      (Multiset.powersetCard key.length
        (m.primeFactors.val.filter (fun p => bandLabel N p < 16))))) ≤ 2048 := by
    have := le_trans h1 (le_trans h2 h5); simpa using this
  push_cast
  exact_mod_cast this

/-- `excSum key N ≤ 2^11 · log N / log 2`. -/
theorem excSum_le_log {key : List ℕ} (hk : MarkedKey key) {N : ℕ} (hN : 1 < N) :
    excSum key N ≤ 2048 * (Real.log N / Real.log 2) := by
  classical
  set s := (range N).filter (fun p => p.Prime ∧ p ∣ N)
  have hterm : ∀ p ∈ s, (if IsRough N (N - p) then (rowValueAt key (labels N (N - p)) : ℝ)
      else 0) ≤ 2048 := by
    intro p hp
    have hp' := Finset.mem_filter.1 hp
    have hp2 := hp'.2.1.two_le
    split_ifs with hr
    · exact rowValueAt_le_rough hk hN (by omega) hr
    · norm_num
  have hsum : excSum key N ≤ s.card * 2048 := by
    unfold excSum
    have := Finset.sum_le_sum hterm
    simpa [mul_comm] using this
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (s.card : ℝ) * Real.log 2 ≤ Real.log N := by
    have hsd : (∏ ℓ ∈ s, ℓ) ∣ N := by
      refine (Finset.prod_dvd_prod_of_subset s N.primeFactors id ?_).trans
        (Nat.prod_primeFactors_dvd N)
      intro p hp
      have hp' := Finset.mem_filter.1 hp
      exact Nat.mem_primeFactors.2 ⟨hp'.2.1, hp'.2.2, by omega⟩
    refine card_mul_le_log (by omega) hsd (fun ℓ hℓ => ?_) (fun ℓ hℓ =>
      (Finset.mem_filter.1 hℓ).2.1.pos)
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (Finset.mem_filter.1 hℓ).2.1.two_le)
  have : (s.card : ℝ) ≤ Real.log N / Real.log 2 := by rw [le_div_iff₀ hlog2]; exact hcard
  nlinarith

theorem le_E (j t : ℕ) : t ≤ E j t := by
  induction j with
  | zero => rw [E.eq_1]
  | succ j ih => rw [E.eq_2]; exact le_trans ih (Nat.lt_pow_self (by norm_num)).le

theorem log_ge_of_pow {N K : ℕ} (hN : 10 ^ K ≤ N) (hK : 10 ^ 200 ≤ K) :
    (10 : ℝ) ^ 200 ≤ Real.log N := by
  have hK2' : (10 : ℝ) ^ 200 ≤ (K : ℝ) := by exact_mod_cast hK
  have hE' : ((10 : ℝ) ^ K) ≤ N := by exact_mod_cast hN
  have h1 := Real.log_le_log (by positivity) hE'
  rw [Real.log_pow] at h1
  have h3 : (1 : ℝ) ≤ Real.log 10 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  have hK0 : (0 : ℝ) ≤ K := by positivity
  calc (10 : ℝ) ^ 200 ≤ K := hK2'
    _ ≤ K * Real.log 10 := le_mul_of_one_le_right hK0 h3
    _ ≤ _ := h1

theorem E_succ_ge {a j t : ℕ} (h : a ≤ E j t) : 10 ^ a ≤ E (j + 1) t := by
  rw [E.eq_2]; exact Nat.pow_le_pow_right (by norm_num) h

theorem log_ge_of_E {N j t : ℕ} (ht : 200 ≤ t) (hN : E (j + 2) t ≤ N) :
    (10 : ℝ) ^ 200 ≤ Real.log N := by
  rw [E.eq_2] at hN
  exact log_ge_of_pow hN (E_succ_ge (le_trans ht (le_E j t)))

/-- On the range, `log N ≥ 10^{200}`. -/
theorem log_ge_of_range {N : ℕ} (hN : E 7 14000 ≤ N) : (10 : ℝ) ^ 200 ≤ Real.log N :=
  log_ge_of_E (j := 5) (by norm_num) hN

/-- The explicit exceptional cost. -/
noncomputable def ηx : ℝ := 1 / 10 ^ 100

set_option maxRecDepth 100000 in
/-- **Wire (1)**: `excSum key N ≤ 10^{-100}·H_N` on the range. -/
theorem excSum_le_ηx_H {key : List ℕ} (hk : MarkedKey key) {N : ℕ} (hN : InRange N) :
    excSum key N ≤ ηx * H N := by
  have hN1 : 1 < N := lt_of_lt_of_le (by norm_num) (le_trans E7_ge hN.2)
  have hL := log_ge_of_range hN.2
  set L := Real.log N with hLdef
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  -- `L^4/24 ≤ N`
  have hexp : L ^ 4 / (Nat.factorial 4 : ℝ) ≤ N := by
    have := Real.pow_div_factorial_le_exp (x := L) hL0.le 4
    rwa [hLdef, Real.exp_log hN0] at this
  have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac, div_le_iff₀ (by norm_num)] at hexp
  have hC : (1 / 2 : ℝ) ≤ CN N := le_trans half_le_C2 (C2_le_CN N)
  have h1 := excSum_le_log hk hN1
  have h2 : 2048 * (L / Real.log 2) ≤ 4096 * L := by
    rw [mul_div_assoc']; rw [div_le_iff₀ (by linarith)]; nlinarith
  -- `4096 L ≤ ηx · N/(2 L²) ≤ ηx · H N`
  have hH : ηx * (N / (2 * L ^ 2)) ≤ ηx * H N := by
    unfold H
    apply mul_le_mul_of_nonneg_left _ (by unfold ηx; positivity)
    rw [← hLdef, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hC (by positivity : (0 : ℝ) ≤ N * L ^ 2)
    nlinarith
  have h3 : 4096 * L ≤ ηx * (N / (2 * L ^ 2)) := by
    unfold ηx
    rw [show (1 : ℝ) / 10 ^ 100 * (N / (2 * L ^ 2)) = N / (2 * 10 ^ 100 * L ^ 2) by ring,
      le_div_iff₀ (by positivity)]
    -- `4096 L · 2·10^100 L² ≤ L^4/24 · ... `: use `L ≥ 10^200`
    have hL3 : 0 < L ^ 3 := by positivity
    have : 4096 * (2 * 10 ^ 100) * 24 * L ^ 3 ≤ L ^ 4 := by
      have : 4096 * (2 * 10 ^ 100) * 24 ≤ L := le_trans (by norm_num) hL
      nlinarith
    nlinarith
  linarith

end GoldbachBelowTwo.Lower170.Wire
