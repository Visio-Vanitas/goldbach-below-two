import GoldbachBelowTwo.Distribution.R2.KernelReduction.ShortAPDivisor

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# KernelReduction, module 2: Smooth/rough factorization and Rankin's trick (`divisor.md` (3))

Provides:
1. `SmoothAt z n`, `smPart z n`, `rgPart z n`: unique factorization `n = smPart z n * rgPart z n`
   into `z`-smooth (`p ≤ z`) and `z`-rough (`p > z`) parts, multiplicativity, coprimality, and
   `gcd`/`lcm` compatibility.
2. `sum_primeFactors_gt_inv_le`: `∑_{p ∣ q, p > z} 1/p ≤ 2 (1 + log q) / z`.
3. `sum_prime_inv_le`: `∑_{p ≤ N, p prime} 1/p ≤ e * log (1 + log N)` for `N ≥ 3`, proved via the
   finite Euler product at `s = 1 + 1 / log N`.
4. `sum_inv_smooth_tail_le` (`divisor.md` (3)): for `t = log (log x) ≥ 8`, `z = x^(1/t^3)`,
   `y = x^(1/t)`, `1 ≤ N ≤ 4 x`:
   `∑_{n ∈ Icc 1 N, y ≤ smPart z n} 1 / n ≤ exp (-t^2) * (1 + log (4 x))^(1 + 3 * e^2)`.
-/

open Finset Real

namespace GoldbachBelowTwo.Distribution.R2.KernelReduction

open GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.R2

/-! ### Part 1: Smooth/rough factorization -/

/-- `n` is `z`-smooth: every prime factor of `n` is `≤ z`. -/
def SmoothAt (z : ℝ) (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, (p : ℝ) ≤ z

/-- The `z`-smooth part of `n`: product of `p^{v_p(n)}` over primes `p ∣ n` with `p ≤ z`. -/
noncomputable def smPart (z : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ z), p ^ (n.factorization p)

/-- The `z`-rough part of `n`: product of `p^{v_p(n)}` over primes `p ∣ n` with `p > z`. -/
noncomputable def rgPart (z : ℝ) (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p : ℕ => z < (p : ℝ)), p ^ (n.factorization p)

theorem smPart_mul_rgPart (z : ℝ) {n : ℕ} (hn : n ≠ 0) :
    smPart z n * rgPart z n = n := by
  classical
  unfold smPart rgPart
  have hcompl : n.primeFactors.filter (fun p : ℕ => z < (p : ℝ)) =
      n.primeFactors.filter (fun p : ℕ => ¬ ((p : ℝ) ≤ z)) := by
    congr 1; ext p; simp [not_le]
  rw [hcompl, Finset.prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

theorem smPart_pos (z : ℝ) (n : ℕ) : 0 < smPart z n := by
  unfold smPart
  refine Finset.prod_pos fun p hp => ?_
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
  exact pow_pos hpr.pos _

theorem rgPart_pos (z : ℝ) (n : ℕ) : 0 < rgPart z n := by
  unfold rgPart
  refine Finset.prod_pos fun p hp => ?_
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
  exact pow_pos hpr.pos _

theorem smPart_dvd (z : ℝ) (n : ℕ) : smPart z n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · exact ⟨rgPart z n, (smPart_mul_rgPart z hn).symm⟩

theorem rgPart_dvd (z : ℝ) (n : ℕ) : rgPart z n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero _
  · exact ⟨smPart z n, by rw [mul_comm]; exact (smPart_mul_rgPart z hn).symm⟩

theorem smPart_le (z : ℝ) {n : ℕ} (hn : 0 < n) : smPart z n ≤ n :=
  Nat.le_of_dvd hn (smPart_dvd z n)

theorem rgPart_le (z : ℝ) {n : ℕ} (hn : 0 < n) : rgPart z n ≤ n :=
  Nat.le_of_dvd hn (rgPart_dvd z n)

private lemma prime_dvd_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ) {p : ℕ}
    (hp : p.Prime) (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty] at h
    exact absurd h hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.1 h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hid⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hid⟩

theorem smoothAt_smPart (z : ℝ) (n : ℕ) : SmoothAt z (smPart z n) := by
  intro p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ ∏ q ∈ n.primeFactors.filter (fun q : ℕ => (q : ℝ) ≤ z), q ^ (n.factorization q) :=
    Nat.dvd_of_mem_primeFactors hp
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod _ _ hpr hdvd
  have hq' := Finset.mem_filter.1 hq
  have hqpr : q.Prime := Nat.prime_of_mem_primeFactors hq'.1
  have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hqpr).1 (hpr.dvd_of_dvd_pow hpq)
  rw [hpeq]; exact hq'.2

theorem roughAbove_rgPart (z : ℝ) (n : ℕ) : RoughAbove z (rgPart z n) := by
  intro p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ ∏ q ∈ n.primeFactors.filter (fun q : ℕ => z < (q : ℝ)), q ^ (n.factorization q) :=
    Nat.dvd_of_mem_primeFactors hp
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod _ _ hpr hdvd
  have hq' := Finset.mem_filter.1 hq
  have hqpr : q.Prime := Nat.prime_of_mem_primeFactors hq'.1
  have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hqpr).1 (hpr.dvd_of_dvd_pow hpq)
  rw [hpeq]; exact hq'.2

theorem coprime_of_smoothAt_roughAbove {z : ℝ} {a b : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (ha : SmoothAt z a) (hb : RoughAbove z b) : a.Coprime b := by
  refine Nat.coprime_of_dvd fun p hp hpa hpb => ?_
  have h1 : (p : ℝ) ≤ z := ha p (Nat.mem_primeFactors.2 ⟨hp, hpa, ha0⟩)
  have h2 : z < (p : ℝ) := hb p (Nat.mem_primeFactors.2 ⟨hp, hpb, hb0⟩)
  linarith

theorem smPart_coprime_rgPart (z : ℝ) (a b : ℕ) : (smPart z a).Coprime (rgPart z b) :=
  coprime_of_smoothAt_roughAbove (smPart_pos z a).ne' (rgPart_pos z b).ne'
    (smoothAt_smPart z a) (roughAbove_rgPart z b)

theorem smoothAt_mul {z : ℝ} {a b : ℕ} (ha : SmoothAt z a) (hb : SmoothAt z b) :
    SmoothAt z (a * b) := by
  intro p hp
  rcases eq_or_ne a 0 with rfl | ha0
  · simp at hp
  rcases eq_or_ne b 0 with rfl | hb0
  · simp at hp
  rw [Nat.primeFactors_mul ha0 hb0, Finset.mem_union] at hp
  rcases hp with h | h
  · exact ha p h
  · exact hb p h

theorem roughAbove_mul {z : ℝ} {a b : ℕ} (ha : RoughAbove z a) (hb : RoughAbove z b) :
    RoughAbove z (a * b) := by
  intro p hp
  rcases eq_or_ne a 0 with rfl | ha0
  · simp at hp
  rcases eq_or_ne b 0 with rfl | hb0
  · simp at hp
  rw [Nat.primeFactors_mul ha0 hb0, Finset.mem_union] at hp
  rcases hp with h | h
  · exact ha p h
  · exact hb p h

theorem smoothAt_of_dvd {z : ℝ} {a b : ℕ} (hb0 : b ≠ 0) (hdvd : a ∣ b) (hb : SmoothAt z b) :
    SmoothAt z a := fun p hp =>
  hb p (Nat.primeFactors_mono hdvd hb0 hp)

theorem roughAbove_of_dvd {z : ℝ} {a b : ℕ} (hb0 : b ≠ 0) (hdvd : a ∣ b) (hb : RoughAbove z b) :
    RoughAbove z a := fun p hp =>
  hb p (Nat.primeFactors_mono hdvd hb0 hp)

/-- Uniqueness of smooth/rough factorization. -/
theorem eq_smPart_and_rgPart {z : ℝ} {n a b : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hprod : a * b = n) (ha : SmoothAt z a) (hb : RoughAbove z b) :
    a = smPart z n ∧ b = rgPart z n := by
  have hn0 : n ≠ 0 := by rw [← hprod]; exact mul_ne_zero ha0 hb0
  have hcop1 : a.Coprime (rgPart z n) :=
    coprime_of_smoothAt_roughAbove ha0 (rgPart_pos z n).ne' ha (roughAbove_rgPart z n)
  have hcop2 : (smPart z n).Coprime b :=
    coprime_of_smoothAt_roughAbove (smPart_pos z n).ne' hb0 (smoothAt_smPart z n) hb
  have heq : a * b = smPart z n * rgPart z n := hprod.trans (smPart_mul_rgPart z hn0).symm
  have ha_dvd : a ∣ smPart z n := hcop1.dvd_of_dvd_mul_right ⟨b, by rw [← heq]⟩
  have hsm_dvd : smPart z n ∣ a := hcop2.dvd_of_dvd_mul_right ⟨rgPart z n, heq⟩
  have ha_eq : a = smPart z n := Nat.dvd_antisymm ha_dvd hsm_dvd
  have hb_eq : b = rgPart z n := Nat.eq_of_mul_eq_mul_left (smPart_pos z n) (by rwa [ha_eq] at heq)
  exact ⟨ha_eq, hb_eq⟩

theorem smPart_mul (z : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    smPart z (a * b) = smPart z a * smPart z b := by
  have hprod : (smPart z a * smPart z b) * (rgPart z a * rgPart z b) = a * b := by
    calc (smPart z a * smPart z b) * (rgPart z a * rgPart z b)
        = (smPart z a * rgPart z a) * (smPart z b * rgPart z b) := by ring
      _ = a * b := by rw [smPart_mul_rgPart z ha, smPart_mul_rgPart z hb]
  exact (eq_smPart_and_rgPart (mul_ne_zero (smPart_pos z a).ne' (smPart_pos z b).ne')
    (mul_ne_zero (rgPart_pos z a).ne' (rgPart_pos z b).ne') hprod
    (smoothAt_mul (smoothAt_smPart z a) (smoothAt_smPart z b))
    (roughAbove_mul (roughAbove_rgPart z a) (roughAbove_rgPart z b))).1.symm

theorem rgPart_mul (z : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    rgPart z (a * b) = rgPart z a * rgPart z b := by
  have hprod : (smPart z a * smPart z b) * (rgPart z a * rgPart z b) = a * b := by
    calc (smPart z a * smPart z b) * (rgPart z a * rgPart z b)
        = (smPart z a * rgPart z a) * (smPart z b * rgPart z b) := by ring
      _ = a * b := by rw [smPart_mul_rgPart z ha, smPart_mul_rgPart z hb]
  exact (eq_smPart_and_rgPart (mul_ne_zero (smPart_pos z a).ne' (smPart_pos z b).ne')
    (mul_ne_zero (rgPart_pos z a).ne' (rgPart_pos z b).ne') hprod
    (smoothAt_mul (smoothAt_smPart z a) (smoothAt_smPart z b))
    (roughAbove_mul (roughAbove_rgPart z a) (roughAbove_rgPart z b))).2.symm

theorem smPart_eq_self_of_smoothAt {z : ℝ} {n : ℕ} (hn : n ≠ 0) (hs : SmoothAt z n) :
    smPart z n = n := by
  have h := eq_smPart_and_rgPart hn one_ne_zero (mul_one n) hs (by intro p hp; simp at hp)
  exact h.1.symm

theorem rgPart_eq_self_of_roughAbove {z : ℝ} {n : ℕ} (hn : n ≠ 0) (hr : RoughAbove z n) :
    rgPart z n = n := by
  have h := eq_smPart_and_rgPart one_ne_zero hn (one_mul n) (by intro p hp; simp at hp) hr
  exact h.2.symm

theorem gcd_eq_mul_of_coprime_split {a₁ b₁ a₂ b₂ : ℕ} (ha1 : a₁ ≠ 0) (hb1 : b₁ ≠ 0)
    (ha2 : a₂ ≠ 0) (hb2 : b₂ ≠ 0) (h1 : a₁.Coprime b₂) (h2 : a₂.Coprime b₁) :
    Nat.gcd (a₁ * b₁) (a₂ * b₂) = Nat.gcd a₁ a₂ * Nat.gcd b₁ b₂ := by
  have hl_ne : Nat.gcd (a₁ * b₁) (a₂ * b₂) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos (Nat.pos_of_ne_zero ha1) (Nat.pos_of_ne_zero hb1))).ne'
  have hr_ne : Nat.gcd a₁ a₂ * Nat.gcd b₁ b₂ ≠ 0 :=
    mul_ne_zero (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha1)).ne'
      (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hb1)).ne'
  refine Nat.eq_of_factorization_eq hl_ne hr_ne fun p => ?_
  rw [Nat.factorization_gcd (mul_ne_zero ha1 hb1) (mul_ne_zero ha2 hb2),
    Nat.factorization_mul (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero ha1)).ne'
      (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hb1)).ne',
    Nat.factorization_gcd ha1 ha2, Nat.factorization_gcd hb1 hb2,
    Nat.factorization_mul ha1 hb1, Nat.factorization_mul ha2 hb2]
  simp only [Finsupp.inf_apply, Finsupp.add_apply]
  have hz1 : a₁.factorization p = 0 ∨ b₂.factorization p = 0 := by
    by_contra h
    push Not at h
    have hp1 : p ∈ a₁.primeFactors := by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 h.1
    have hp2 : p ∈ b₂.primeFactors := by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 h.2
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp1
    have hdvd : p ∣ Nat.gcd a₁ b₂ := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp1) (Nat.dvd_of_mem_primeFactors hp2)
    rw [h1.gcd_eq_one] at hdvd
    exact hpr.not_dvd_one hdvd
  have hz2 : a₂.factorization p = 0 ∨ b₁.factorization p = 0 := by
    by_contra h
    push Not at h
    have hp1 : p ∈ a₂.primeFactors := by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 h.1
    have hp2 : p ∈ b₁.primeFactors := by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 h.2
    have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp1
    have hdvd : p ∣ Nat.gcd a₂ b₁ := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp1) (Nat.dvd_of_mem_primeFactors hp2)
    rw [h2.gcd_eq_one] at hdvd
    exact hpr.not_dvd_one hdvd
  rcases hz1 with h1' | h1' <;> rcases hz2 with h2' | h2' <;> simp [h1', h2']

/-! ### Part 2: Prime-divisor reciprocal bound -/

theorem card_primeFactors_le_two_log {q : ℕ} (hq : 1 ≤ q) :
    (q.primeFactors.card : ℝ) ≤ 2 * Real.log (q : ℝ) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h2pow : 2 ^ q.primeFactors.card ≤ q := by
    have hprod_le : ∏ p ∈ q.primeFactors, p ≤ q :=
      Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
    have h2le : 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p := by
      calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ q.primeFactors, p :=
            Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    exact h2le.trans hprod_le
  have h2powR : (2 : ℝ) ^ q.primeFactors.card ≤ (q : ℝ) := by exact_mod_cast h2pow
  have hlog := Real.log_le_log (by positivity) h2powR
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hcard_nn : (0 : ℝ) ≤ (q.primeFactors.card : ℝ) := Nat.cast_nonneg _
  nlinarith only [hlog, hlog2, hcard_nn]

theorem sum_primeFactors_gt_inv_le {q : ℕ} (hq : 1 ≤ q) {z : ℝ} (hz : 0 < z) :
    ∑ p ∈ q.primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤
      2 * (1 + Real.log (q : ℝ)) / z := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlog_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  calc ∑ p ∈ q.primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / (p : ℝ)
      ≤ ∑ _p ∈ q.primeFactors.filter (fun p : ℕ => z < (p : ℝ)), (1 : ℝ) / z := by
        refine Finset.sum_le_sum fun p hp => ?_
        exact one_div_le_one_div_of_le hz (Finset.mem_filter.1 hp).2.le
    _ = ((q.primeFactors.filter (fun p : ℕ => z < (p : ℝ))).card : ℝ) / z := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (q.primeFactors.card : ℝ) / z := by
        refine div_le_div_of_nonneg_right ?_ hz.le
        exact_mod_cast Finset.card_filter_le _ _
    _ ≤ (2 * Real.log (q : ℝ)) / z :=
        div_le_div_of_nonneg_right (card_primeFactors_le_two_log hq) hz.le
    _ ≤ 2 * (1 + Real.log (q : ℝ)) / z := by
        refine div_le_div_of_nonneg_right ?_ hz.le
        linarith

/-! ### Part 3: Finite Euler product and `∑_{p ≤ N} 1/p ≤ e log(1 + log N)` -/

/-- Telescoping integral bound: for `s > 1` and every `M : ℕ`,
`∑_{n=1}^M n^{-s} ≤ 1 + 1 / (s - 1)`. -/
private lemma sum_rpow_neg_le {s : ℝ} (hs : 1 < s) (M : ℕ) :
    ∑ n ∈ Icc 1 M, (n : ℝ) ^ (-s) ≤ 1 + 1 / (s - 1) := by
  have hs1 : 0 < s - 1 := by linarith
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ (-s) ≤ (1 / (s - 1)) * (((n - 1 : ℕ) : ℝ) ^ (1 - s) - (n : ℝ) ^ (1 - s)) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hdiff : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have : (n - 1) + 1 = n := by omega
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
      linarith
    -- Use `f(t) = -(1/(s-1)) * t^(1-s)` on `[n-1, n]`; `f'(t) = t^(-s) ≥ n^(-s)` by MVT!
    set f : ℝ → ℝ := fun t => -(1 / (s - 1)) * t ^ (1 - s)
    have hderiv : ∀ t ∈ Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ),
        HasDerivAt f (t ^ (-s)) t := by
      intro t ht
      have htpos : 0 < t := lt_of_lt_of_le hn1 ht.1
      have h1 := Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl htpos.ne')
      have h2 := h1.const_mul (-(1 / (s - 1)))
      convert h2 using 1
      have hne : s - 1 ≠ 0 := hs1.ne'
      have hexp : 1 - s - 1 = -s := by ring
      rw [hexp]
      field_simp
      ring
    have hcont : ContinuousOn f (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) :=
      fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    have hdiff_on : DifferentiableOn ℝ f (Set.Ioo ((n - 1 : ℕ) : ℝ) (n : ℝ)) :=
      fun t ht => (hderiv t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    have hlt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by linarith
    obtain ⟨c, hc, hc_eq⟩ := exists_deriv_eq_slope f hlt hcont hdiff_on
    have hc_deriv : deriv f c = c ^ (-s) := (hderiv c (Set.Ioo_subset_Icc_self hc)).deriv
    rw [hc_deriv, hdiff, div_one] at hc_eq
    have hc_pos : 0 < c := lt_trans hn1 hc.1
    have hmono : (n : ℝ) ^ (-s) ≤ c ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
    have hf_sub : f (n : ℝ) - f ((n - 1 : ℕ) : ℝ) =
        (1 / (s - 1)) * (((n - 1 : ℕ) : ℝ) ^ (1 - s) - (n : ℝ) ^ (1 - s)) := by
      simp only [f]; ring
    linarith
  rcases M with _ | M
  · simp; positivity
  · have htele : ∀ m : ℕ,
        ∑ n ∈ Icc 1 (m + 1), (n : ℝ) ^ (-s) ≤
          1 + (1 / (s - 1)) * (1 - ((m + 1 : ℕ) : ℝ) ^ (1 - s)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hset : Icc 1 (m + 2) = insert (m + 2) (Icc 1 (m + 1)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hnot : m + 2 ∉ Icc 1 (m + 1) := by simp
        rw [hset, Finset.sum_insert hnot]
        have hs' := hstep (m + 2) (by omega)
        have hsub1 : m + 2 - 1 = m + 1 := by omega
        rw [hsub1] at hs'
        linarith
    have h1 := htele M
    have h2 : (0 : ℝ) ≤ (1 / (s - 1)) * ((M + 1 : ℕ) : ℝ) ^ (1 - s) := by positivity
    linarith

/-- Finite Euler-product expansion: for any finite set `P` of primes, any `K : ℕ`, and any `f : ℕ → ℝ`
that is completely multiplicative (`f 1 = 1`, `f (a * b) = f a * f b`) and nonnegative,
`∏_{p ∈ P} ∑_{k=0}^K f(p)^k ≤ ∑_{n ∈ Icc 1 (∏ p ∈ P, p^K)} f(n)`. -/
private lemma prod_geom_le_sum_Icc (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (K : ℕ)
    (f : ℕ → ℝ) (hf1 : f 1 = 1) (hfmul : ∀ a b, 0 < a → 0 < b → f (a * b) = f a * f b)
    (hfnn : ∀ n, 0 ≤ f n) :
    ∏ p ∈ P, ∑ k ∈ range (K + 1), f p ^ k ≤ ∑ n ∈ Icc 1 (∏ p ∈ P, p ^ K), f n := by
  classical
  have hfpow : ∀ p k, 0 < p → f (p ^ k) = f p ^ k := fun p k hp => by
    induction k with
    | zero => simpa using hf1
    | succ k ih => rw [pow_succ, pow_succ, hfmul _ _ (pow_pos hp k) hp, ih]
  have hprod_expand : ∏ p ∈ P, ∑ k ∈ range (K + 1), f p ^ k =
      ∑ g ∈ Fintype.piFinset (fun _ : P => range (K + 1)),
        f (∏ p : P, (p : ℕ) ^ (g p)) := by
    rw [← Finset.prod_coe_sort P, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have hfn : ∀ (S : Finset P), ∏ p ∈ S, f (p : ℕ) ^ (g p) = f (∏ p ∈ S, (p : ℕ) ^ (g p)) := by
      intro S
      induction S using Finset.induction with
      | empty => simp [hf1]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, ih]
        have ha_pos : 0 < (a : ℕ) ^ (g a) := pow_pos (hP a.1 a.2).pos _
        have hs_pos : 0 < ∏ p ∈ s, (p : ℕ) ^ (g p) :=
          Finset.prod_pos fun p _ => pow_pos (hP p.1 p.2).pos _
        rw [hfmul _ _ ha_pos hs_pos, hfpow a.1 (g a) (hP a.1 a.2).pos]
    exact hfn Finset.univ
  rw [hprod_expand]
  set φ : (P → ℕ) → ℕ := fun g => ∏ p : P, (p : ℕ) ^ (g p)
  have hinj : Set.InjOn φ (Fintype.piFinset (fun _ : P => range (K + 1)) : Set (P → ℕ)) := by
    intro g₁ hg₁ g₂ hg₂ heq
    funext p
    have hpos1 : φ g₁ ≠ 0 := (Finset.prod_pos fun q _ => pow_pos (hP q.1 q.2).pos _).ne'
    have hpos2 : φ g₂ ≠ 0 := (Finset.prod_pos fun q _ => pow_pos (hP q.1 q.2).pos _).ne'
    have hfac : ∀ (g : P → ℕ), (φ g).factorization p.1 = g p := fun g => by
      have hprod_ne : ∀ q ∈ (Finset.univ : Finset P), (q : ℕ) ^ (g q) ≠ 0 := fun q _ =>
        (pow_pos (hP q.1 q.2).pos _).ne'
      simp only [φ]
      rw [Nat.factorization_prod hprod_ne]
      have hsum_apply : ∀ (s : Finset P) (F : P → ℕ →₀ ℕ) (x : ℕ),
          (∑ q ∈ s, F q) x = ∑ q ∈ s, F q x := fun s F x => by
        induction s using Finset.induction with
        | empty => simp
        | insert a t ha iht => simp [Finset.sum_insert ha]
      rw [hsum_apply]
      rw [Finset.sum_eq_single p]
      · rw [Nat.Prime.factorization_pow (hP p.1 p.2), Finsupp.single_eq_same]
      · intro q _ hqp
        rw [Nat.Prime.factorization_pow (hP q.1 q.2), Finsupp.single_eq_of_ne]
        exact fun h => hqp (Subtype.ext h.symm)
      · intro hp; exact absurd (Finset.mem_univ p) hp
    have h := congr_arg (fun m => m.factorization p.1) heq
    rw [hfac g₁, hfac g₂] at h
    exact h
  have hsub : (Fintype.piFinset (fun _ : P => range (K + 1))).image φ ⊆
      Icc 1 (∏ p ∈ P, p ^ K) := by
    intro n hn
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hn
    rw [Fintype.mem_piFinset] at hg
    rw [mem_Icc]
    refine ⟨Finset.prod_pos fun (p : P) _ => pow_pos (hP p.1 p.2).pos _, ?_⟩
    rw [← Finset.prod_coe_sort P (fun p => p ^ K)]
    exact Finset.prod_le_prod (f := fun p : P => (p : ℕ) ^ (g p)) (g := fun p : P => (p : ℕ) ^ K)
      (fun p _ => Nat.pow_le_pow_right (hP p.1 p.2).one_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 (hg p))))
  rw [← Finset.sum_image hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hfnn _

/-- Finite Euler product bound at `s > 1`:
`∏_{p ∈ P} (1 - p^{-s})⁻¹ ≤ 1 + 1 / (s - 1)`. -/
private lemma prod_inv_one_sub_rpow_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {s : ℝ} (hs : 1 < s) :
    ∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹ ≤ 1 + 1 / (s - 1) := by
  have hterm : ∀ p ∈ P,
      Filter.Tendsto (fun K : ℕ => ∑ k ∈ range (K + 1), ((p : ℝ) ^ (-s)) ^ k)
        Filter.atTop (nhds (1 - (p : ℝ) ^ (-s))⁻¹) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
    have hlt1 : (p : ℝ) ^ (-s) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    have hnn : 0 ≤ (p : ℝ) ^ (-s) := by positivity
    have hgeom := hasSum_geometric_of_lt_one hnn hlt1
    exact hgeom.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have htend : Filter.Tendsto
      (fun K : ℕ => ∏ p ∈ P, ∑ k ∈ range (K + 1), ((p : ℝ) ^ (-s)) ^ k)
      Filter.atTop (nhds (∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹)) := by
    classical
    induction P using Finset.induction with
    | empty => simp
    | insert a s' ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hterm a (Finset.mem_insert_self a s')).mul
        (ih (fun p hp => hP p (Finset.mem_insert_of_mem hp))
          (fun p hp => hterm p (Finset.mem_insert_of_mem hp)))
  refine le_of_tendsto htend (Filter.Eventually.of_forall fun K => ?_)
  have h1 := prod_geom_le_sum_Icc P hP K (fun n => (n : ℝ) ^ (-s))
    (by simp)
    (fun a b ha hb => by
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)])
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  exact h1.trans (sum_rpow_neg_le hs _)

/-- Prime reciprocal sum bound (`divisor.md` line 51):
for `N ≥ 3`, `∑_{p ∈ Icc 1 N, p.Prime} 1 / p ≤ exp 1 * log (1 + log N)`. -/
theorem sum_prime_inv_le {N : ℕ} (hN : 3 ≤ N) :
    ∑ p ∈ (Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.exp 1 * Real.log (1 + Real.log (N : ℝ)) := by
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  set s : ℝ := 1 + 1 / Real.log (N : ℝ) with hs_def
  have hs1 : 1 < s := by rw [hs_def]; linarith [div_pos zero_lt_one hlog_pos]
  set P := (Icc 1 N).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2
  have hstep1 : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ Real.exp 1 * ∑ p ∈ P, (p : ℝ) ^ (-s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_mem := Finset.mem_filter.1 hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_mem.2.pos
    have hp_le : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast (mem_Icc.1 hp_mem.1).2
    have hlogp : Real.log (p : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hp_pos hp_le
    have hdiv_le : Real.log (p : ℝ) / Real.log (N : ℝ) ≤ 1 := (div_le_one hlog_pos).2 hlogp
    have hexp_ge : Real.exp (-1) ≤ (p : ℝ) ^ (-(1 / Real.log (N : ℝ))) := by
      rw [Real.rpow_def_of_pos hp_pos]
      refine Real.exp_le_exp.2 ?_
      rw [mul_neg, mul_one_div]; linarith
    have hps : (p : ℝ) ^ (-s) = ((p : ℝ) ^ (-1 : ℝ)) * (p : ℝ) ^ (-(1 / Real.log (N : ℝ))) := by
      rw [← Real.rpow_add hp_pos, hs_def]; congr 1; ring
    rw [hps, Real.rpow_neg_one, ← one_div]
    calc (1 : ℝ) / (p : ℝ)
        = Real.exp 1 * ((1 / (p : ℝ)) * Real.exp (-1)) := by
          rw [mul_left_comm, ← Real.exp_add]; simp
      _ ≤ Real.exp 1 * ((1 / (p : ℝ)) * (p : ℝ) ^ (-(1 / Real.log (N : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_ge (by positivity)) (Real.exp_pos 1).le
  have hstep2 : Real.exp (∑ p ∈ P, (p : ℝ) ^ (-s)) ≤ 1 + Real.log (N : ℝ) := by
    have hprod_ge : Real.exp (∑ p ∈ P, (p : ℝ) ^ (-s)) ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹ := by
      rw [Real.exp_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
      have hu1 : (p : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
      have h1mu : 0 < 1 - (p : ℝ) ^ (-s) := by linarith
      have hexp_le : 1 - (p : ℝ) ^ (-s) ≤ Real.exp (-((p : ℝ) ^ (-s))) := by
        linarith [Real.add_one_le_exp (-((p : ℝ) ^ (-s)))]
      rw [inv_eq_one_div, le_div_iff₀ h1mu]
      have := mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos ((p : ℝ) ^ (-s))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
      exact this
    have hprod_le := prod_inv_one_sub_rpow_le P hP hs1
    have hs_sub : 1 / (s - 1) = Real.log (N : ℝ) := by
      rw [hs_def]; field_simp; ring
    rw [hs_sub] at hprod_le
    exact hprod_ge.trans hprod_le
  have hlog2 : ∑ p ∈ P, (p : ℝ) ^ (-s) ≤ Real.log (1 + Real.log (N : ℝ)) := by
    rw [← Real.log_exp (∑ p ∈ P, (p : ℝ) ^ (-s))]
    exact Real.log_le_log (Real.exp_pos _) hstep2
  exact hstep1.trans (mul_le_mul_of_nonneg_left hlog2 (Real.exp_pos 1).le)

/-! ### Part 4: Rankin's trick (`divisor.md` (3)) -/

/-- `divisor.md` (3): for `1 < x`, `t = log (log x) ≥ 8`, `z = x^(1/t^3)`, `y = x^(1/t)`,
and `1 ≤ N ≤ 4 * x`,
`∑_{n ∈ Icc 1 N, y ≤ smPart z n} 1 / n ≤ exp (-t^2) * (1 + log (max 3 N))^(1 + 3 * exp 2)`. -/
theorem sum_inv_smooth_tail_le {x : ℝ} (hx : 1 < x) (ht : 8 ≤ Real.log (Real.log x))
    (N : ℕ) :
    ∑ n ∈ (Icc 1 N).filter (fun n => x ^ (1 / Real.log (Real.log x)) ≤ (smPart (x ^ (1 / Real.log (Real.log x) ^ 3)) n : ℝ)),
        (1 : ℝ) / (n : ℝ) ≤
      Real.exp (-(Real.log (Real.log x)) ^ 2) *
        (1 + Real.log (max 3 (N : ℝ))) ^ (1 + 3 * Real.exp 2) := by
  classical
  set ℓ : ℝ := Real.log x with hℓ_def
  set t : ℝ := Real.log ℓ with ht_def
  have hℓ_pos : 0 < ℓ := Real.log_pos hx
  have ht_pos : 0 < t := by linarith
  have hexpt : Real.exp t = ℓ := Real.exp_log hℓ_pos
  set z : ℝ := x ^ (1 / t ^ 3) with hz_def
  set y : ℝ := x ^ (1 / t) with hy_def
  have hx0 : 0 < x := by linarith
  have hlogz : Real.log z = ℓ / t ^ 3 := by
    rw [hz_def, Real.log_rpow hx0]; ring
  have hlogz_ge4 : 4 ≤ Real.log z := by
    rw [hlogz, le_div_iff₀ (pow_pos ht_pos 3), ← hexpt]
    have h4 := Real.pow_div_factorial_le_exp t ht_pos.le 4
    have h5 := Real.pow_div_factorial_le_exp t ht_pos.le 5
    norm_num [Nat.factorial] at h5
    -- `t^5 / 120 ≥ 4 * t^3` since `t^2 ≥ 64` -> `64 / 120`? Use `n = 6`: `t^6 / 720 ≥ 4 * t^3` since `t^3 ≥ 512`, `512/720`?
    -- Use `n = 8`: `t^8 / 40320 ≥ 4 * t^3` since `t^5 ≥ 32768`, wait: `exp 8 > 2980 > 4 * 512 = 2048`!
    -- Even better: `exp t = exp(t/2)^2`, or `exp t ≥ 1 + t + t^2/2 + ...`:
    -- Wait: `e^8 = (e^2)^4 ≥ (1 + 2 + 2 + 4/3)^4 = (19/3)^4 = 130321/81 > 1608` — still < 2048.
    -- Use `exp(1) ≥ 2.718` (`Real.exp_one_gt_d9`)! `2.718^8 > 2980`, and `t ↦ e^t / t^3` is increasing for `t ≥ 3`!
    -- Specifically `exp t = exp 8 * exp (t - 8) ≥ exp 8 * (1 + (t - 8) + (t - 8)^2/2 + (t - 8)^3/6)`!
    have he1 : (2.718 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have he8 : (2900 : ℝ) ≤ Real.exp 8 := by
      rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
      calc (2900 : ℝ) ≤ (2.718 : ℝ) ^ 8 := by norm_num
        _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) he1 8
    set u : ℝ := t - 8
    have hu : 0 ≤ u := by linarith
    have hpoly : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
      have h := Real.sum_le_exp_of_nonneg hu 4
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hprod : Real.exp t = Real.exp 8 * Real.exp u := by
      rw [← Real.exp_add]; congr 1; simp [u]
    rw [hprod]
    have hmul : 2900 * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) ≤ Real.exp 8 * Real.exp u :=
      mul_le_mul he8 hpoly (by positivity) (Real.exp_pos 8).le
    have htu : t = u + 8 := by simp [u]
    rw [htu]
    have h4u : 4 * (u + 8) ^ 3 ≤ 2900 * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) := by
      nlinarith [sq_nonneg u, mul_nonneg hu (sq_nonneg u)]
    linarith
  set η : ℝ := 1 / Real.log z with hη_def
  have hη_pos : 0 < η := div_pos zero_lt_one (by linarith)
  have hη_le : η ≤ 1 / 4 := by
    rw [hη_def, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hy_rpow : y ^ (-η) = Real.exp (-t ^ 2) := by
    rw [hy_def, Real.rpow_def_of_pos (Real.rpow_pos_of_pos hx0 _), Real.log_rpow hx0, hη_def, hlogz]
    congr 1; field_simp; ring
  set S := (Icc 1 N).filter (fun n => y ≤ (smPart z n : ℝ))
  -- Step 1: Rankin weight `1 ≤ (smPart z n / y)^η = exp(-t^2) * (smPart z n)^η`.
  have hrankin : ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤
      Real.exp (-t ^ 2) *
        (∑ a ∈ (Icc 1 N).filter (SmoothAt z), (a : ℝ) ^ (-(1 - η))) *
        (∑ b ∈ Icc 1 N, (1 : ℝ) / (b : ℝ)) := by
    have hstep1 : ∑ n ∈ S, (1 : ℝ) / (n : ℝ) ≤
        Real.exp (-t ^ 2) * ∑ n ∈ S, (smPart z n : ℝ) ^ (-(1 - η)) * ((1 : ℝ) / (rgPart z n : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn' := Finset.mem_filter.1 hn
      have hnpos : 0 < n := (mem_Icc.1 hn'.1).1
      have hsm_pos : (0 : ℝ) < (smPart z n : ℝ) := by exact_mod_cast smPart_pos z n
      have hrg_pos : (0 : ℝ) < (rgPart z n : ℝ) := by exact_mod_cast rgPart_pos z n
      have h1le : (1 : ℝ) ≤ Real.exp (-t ^ 2) * (smPart z n : ℝ) ^ η := by
        rw [← hy_rpow, Real.rpow_neg (Real.rpow_pos_of_pos hx0 _).le, ← div_eq_inv_mul]
        rw [one_le_div (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hx0 _) _)]
        exact Real.rpow_le_rpow (Real.rpow_pos_of_pos hx0 _).le hn'.2 hη_pos.le
      have hprod : (n : ℝ) = (smPart z n : ℝ) * (rgPart z n : ℝ) := by
        exact_mod_cast (smPart_mul_rgPart z hnpos.ne').symm
      have hpow : (smPart z n : ℝ) ^ η / (smPart z n : ℝ) = (smPart z n : ℝ) ^ (-(1 - η)) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hsm_pos]
        congr 1; ring
      calc (1 : ℝ) / (n : ℝ)
          = 1 * ((1 : ℝ) / (n : ℝ)) := (one_mul _).symm
        _ ≤ (Real.exp (-t ^ 2) * (smPart z n : ℝ) ^ η) * ((1 : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h1le (by positivity)
        _ = Real.exp (-t ^ 2) * (((smPart z n : ℝ) ^ η / (smPart z n : ℝ)) * ((1 : ℝ) / (rgPart z n : ℝ))) := by
            rw [hprod]; ring
        _ = Real.exp (-t ^ 2) * ((smPart z n : ℝ) ^ (-(1 - η)) * ((1 : ℝ) / (rgPart z n : ℝ))) := by
            rw [hpow]
    have hstep2 : ∑ n ∈ S, (smPart z n : ℝ) ^ (-(1 - η)) * ((1 : ℝ) / (rgPart z n : ℝ)) ≤
        (∑ a ∈ (Icc 1 N).filter (SmoothAt z), (a : ℝ) ^ (-(1 - η))) *
        (∑ b ∈ Icc 1 N, (1 : ℝ) / (b : ℝ)) := by
      rw [Finset.sum_mul_sum]
      set φ : ℕ → ℕ × ℕ := fun n => (smPart z n, rgPart z n)
      have hinj : Set.InjOn φ (S : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ heq
        have h1 : 0 < n₁ := (mem_Icc.1 (Finset.mem_filter.1 hn₁).1).1
        have h2 : 0 < n₂ := (mem_Icc.1 (Finset.mem_filter.1 hn₂).1).1
        have he1 : smPart z n₁ = smPart z n₂ := congr_arg Prod.fst heq
        have he2 : rgPart z n₁ = rgPart z n₂ := congr_arg Prod.snd heq
        rw [← smPart_mul_rgPart z h1.ne', ← smPart_mul_rgPart z h2.ne', he1, he2]
      have hsub : S.image φ ⊆ ((Icc 1 N).filter (SmoothAt z)) ×ˢ (Icc 1 N) := by
        intro p hp
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hp
        have hn' := mem_Icc.1 (Finset.mem_filter.1 hn).1
        rw [Finset.mem_product, mem_filter, mem_Icc, mem_Icc]
        exact ⟨⟨⟨smPart_pos z n, (smPart_le z hn'.1).trans hn'.2⟩, smoothAt_smPart z n⟩,
          ⟨rgPart_pos z n, (rgPart_le z hn'.1).trans hn'.2⟩⟩
      rw [← Finset.sum_image (f := fun p : ℕ × ℕ => (p.1 : ℝ) ^ (-(1 - η)) * ((1 : ℝ) / (p.2 : ℝ))) hinj]
      rw [← Finset.sum_product']
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
    calc ∑ n ∈ S, (1 : ℝ) / (n : ℝ)
        ≤ Real.exp (-t ^ 2) * ∑ n ∈ S, (smPart z n : ℝ) ^ (-(1 - η)) * ((1 : ℝ) / (rgPart z n : ℝ)) := hstep1
      _ ≤ Real.exp (-t ^ 2) * ((∑ a ∈ (Icc 1 N).filter (SmoothAt z), (a : ℝ) ^ (-(1 - η))) *
            (∑ b ∈ Icc 1 N, (1 : ℝ) / (b : ℝ))) :=
          mul_le_mul_of_nonneg_left hstep2 (Real.exp_pos _).le
      _ = _ := by ring
  -- Step 2: Bound the `z`-smooth sum via finite Euler product over primes `p ≤ min(N, z)`.
  set M : ℕ := max 3 N
  have hM3 : 3 ≤ M := le_max_left 3 N
  have hNM : N ≤ M := le_max_right 3 N
  have hMR : (M : ℝ) = max 3 (N : ℝ) := by simp [M]
  set Pz := (Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) ≤ z)
  have hsmooth_le : ∑ a ∈ (Icc 1 N).filter (SmoothAt z), (a : ℝ) ^ (-(1 - η)) ≤
      ∏ p ∈ Pz, (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ := by
    have h1 : ∑ a ∈ (Icc 1 N).filter (SmoothAt z), (a : ℝ) ^ (-(1 - η)) ≤
        ∏ p ∈ Pz, ∑ k ∈ range (N + 1), ((p : ℝ) ^ (-(1 - η))) ^ k := by
      have hP : ∀ p ∈ Pz, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2.1
      have hprod_eq : ∏ p ∈ Pz, ∑ k ∈ range (N + 1), ((p : ℝ) ^ (-(1 - η))) ^ k =
          ∑ g ∈ Fintype.piFinset (fun _ : Pz => range (N + 1)),
            ((∏ p : Pz, (p : ℕ) ^ (g p) : ℕ) : ℝ) ^ (-(1 - η)) := by
        rw [← Finset.prod_coe_sort Pz, Finset.prod_univ_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        have hfn : ∀ (T : Finset Pz),
            ∏ p ∈ T, ((p.1 : ℝ) ^ (-(1 - η))) ^ (g p) =
              ((∏ p ∈ T, (p : ℕ) ^ (g p) : ℕ) : ℝ) ^ (-(1 - η)) := by
          intro T
          induction T using Finset.induction with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul,
              Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), Nat.cast_pow,
              ← Real.rpow_natCast ((a.1 : ℝ) ^ (-(1 - η))), ← Real.rpow_mul (Nat.cast_nonneg _),
              ← Real.rpow_natCast (a.1 : ℝ), ← Real.rpow_mul (Nat.cast_nonneg _),
              mul_comm (-(1 - η)), mul_comm]
        exact hfn Finset.univ
      rw [hprod_eq]
      set ψ : ℕ → (Pz → ℕ) := fun a p => a.factorization p.1
      have hmem_Pz : ∀ {a p : ℕ}, a ∈ (Icc 1 N).filter (SmoothAt z) → p ∈ a.primeFactors → p ∈ Pz := by
        intro a p ha hp
        have ha' := Finset.mem_filter.1 ha
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hdvd : p ∣ a := Nat.dvd_of_mem_primeFactors hp
        have hpos : 0 < a := (mem_Icc.1 ha'.1).1
        exact Finset.mem_filter.2 ⟨mem_Icc.2 ⟨hpr.one_le, (Nat.le_of_dvd hpos hdvd).trans (mem_Icc.1 ha'.1).2⟩,
          hpr, ha'.2 p hp⟩
      have hinj : Set.InjOn ψ ((Icc 1 N).filter (SmoothAt z) : Set ℕ) := by
        intro a₁ ha₁ a₂ ha₂ heq
        have ha1_pos : a₁ ≠ 0 := Nat.ne_of_gt (mem_Icc.1 (Finset.mem_filter.1 ha₁).1).1
        have ha2_pos : a₂ ≠ 0 := Nat.ne_of_gt (mem_Icc.1 (Finset.mem_filter.1 ha₂).1).1
        refine Nat.eq_of_factorization_eq ha1_pos ha2_pos fun p => ?_
        by_cases hp : p ∈ Pz
        · exact congr_fun heq ⟨p, hp⟩
        · have h1 : a₁.factorization p = 0 := by
            by_contra hne
            have hpm : p ∈ a₁.primeFactors := by
              rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 hne
            exact hp (hmem_Pz ha₁ hpm)
          have h2 : a₂.factorization p = 0 := by
            by_contra hne
            have hpm : p ∈ a₂.primeFactors := by
              rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 hne
            exact hp (hmem_Pz ha₂ hpm)
          rw [h1, h2]
      have hprod_id : ∀ a ∈ (Icc 1 N).filter (SmoothAt z),
          ∏ p : Pz, (p : ℕ) ^ (ψ a p) = a := by
        intro a ha
        have ha_pos : a ≠ 0 := Nat.ne_of_gt (mem_Icc.1 (Finset.mem_filter.1 ha).1).1
        rw [Finset.prod_coe_sort Pz (fun p => p ^ (a.factorization p))]
        have hsub : a.primeFactors ⊆ Pz := fun p hp => hmem_Pz ha hp
        rw [← Finset.prod_subset hsub]
        · exact (Nat.prod_primeFactors_pow_factorization ha_pos).symm
        · intro p _ hnot
          have h0 : a.factorization p = 0 := by
            rw [← Nat.support_factorization] at hnot
            exact Finsupp.notMem_support_iff.1 hnot
          rw [h0, pow_zero]
      have hsub_pi : ((Icc 1 N).filter (SmoothAt z)).image ψ ⊆
          Fintype.piFinset (fun _ : Pz => range (N + 1)) := by
        intro g hg
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
        rw [Fintype.mem_piFinset]
        intro p
        rw [Finset.mem_range]
        have ha' := mem_Icc.1 (Finset.mem_filter.1 ha).1
        have hlt : a.factorization p.1 < a := Nat.factorization_lt p.1 (Nat.ne_of_gt ha'.1)
        change a.factorization p.1 < N + 1
        omega
      have hsum_eq : ∑ a ∈ (Icc 1 N).filter (SmoothAt z), (a : ℝ) ^ (-(1 - η)) =
          ∑ g ∈ ((Icc 1 N).filter (SmoothAt z)).image ψ,
            ((∏ p : Pz, (p : ℕ) ^ (g p) : ℕ) : ℝ) ^ (-(1 - η)) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [hprod_id a ha]
      rw [hsum_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_pi fun _ _ _ =>
        Real.rpow_nonneg (Nat.cast_nonneg _) _
    refine h1.trans (Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2.1.two_le
    set u : ℝ := (p : ℝ) ^ (-(1 - η))
    have hu_nn : 0 ≤ u := by positivity
    have hu_lt1 : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    rw [geom_sum_eq hu_lt1.ne, inv_eq_one_div,
      show (u ^ (N + 1) - 1) / (u - 1) = (1 - u ^ (N + 1)) / (1 - u) by
        have hne1 : u - 1 ≠ 0 := by linarith
        have hne2 : 1 - u ≠ 0 := by linarith
        field_simp; ring]
    have hpow_nn : 0 ≤ u ^ (N + 1) := pow_nonneg hu_nn _
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  -- Step 3: Bound each Euler factor `(1 - p^{-(1-η)})⁻¹ ≤ exp (3 * exp 1 / p)`.
  have heuler_le : ∏ p ∈ Pz, (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ ≤
      (1 + Real.log (M : ℝ)) ^ (3 * Real.exp 2) := by
    have hfac : ∀ p ∈ Pz, (1 - (p : ℝ) ^ (-(1 - η)))⁻¹ ≤ Real.exp (3 * Real.exp 1 / (p : ℝ)) := by
      intro p hp
      have hp' := Finset.mem_filter.1 hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.2.1.two_le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      set u : ℝ := (p : ℝ) ^ (-(1 - η))
      have hu_nn : 0 ≤ u := by positivity
      have hu_le_23 : u ≤ 2 / 3 := by
        have h1 : u ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
          calc (p : ℝ) ^ (-(1 - η)) ≤ (2 : ℝ) ^ (-(1 - η)) :=
                Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by linarith)
            _ ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h2 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 / 3 := by
          have hpow4 : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 ≤ (2 / 3 : ℝ) ^ 4 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            have : -(3 / 4 : ℝ) * ((4 : ℕ) : ℝ) = -(3 : ℝ) := by norm_num
            rw [this, Real.rpow_neg (by norm_num)]
            norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow4
        exact h1.trans h2
      have hu_le_ep : u ≤ Real.exp 1 / (p : ℝ) := by
        have hp_eta : (p : ℝ) ^ η ≤ Real.exp 1 := by
          rw [Real.rpow_def_of_pos hp_pos, hη_def]
          refine Real.exp_le_exp.2 ?_
          rw [mul_one_div, div_le_one (by linarith)]
          exact Real.log_le_log hp_pos hp'.2.2
        have hrew : u = (p : ℝ) ^ η / (p : ℝ) := by
          simp only [u]
          rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hp_pos]
          congr 1; ring
        rw [hrew]
        exact div_le_div_of_nonneg_right hp_eta hp_pos.le
      have h1mu : 1 / 3 ≤ 1 - u := by linarith
      have hinv_le : (1 - u)⁻¹ ≤ 1 + 3 * u := by
        rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
        nlinarith only [hu_nn, hu_le_23]
      calc (1 - u)⁻¹ ≤ 1 + 3 * u := hinv_le
        _ ≤ Real.exp (3 * u) := by linarith [Real.add_one_le_exp (3 * u)]
        _ ≤ Real.exp (3 * Real.exp 1 / (p : ℝ)) := by
            refine Real.exp_le_exp.2 ?_
            calc 3 * u ≤ 3 * (Real.exp 1 / (p : ℝ)) := mul_le_mul_of_nonneg_left hu_le_ep (by norm_num)
              _ = 3 * Real.exp 1 / (p : ℝ) := by ring
    have hsubM : Pz ⊆ (Icc 1 M).filter Nat.Prime := by
      intro p hp
      have hp' := Finset.mem_filter.1 hp
      have hpi := mem_Icc.1 hp'.1
      exact Finset.mem_filter.2 ⟨mem_Icc.2 ⟨hpi.1, hpi.2.trans hNM⟩, hp'.2.1⟩
    have hsum_p : ∑ p ∈ Pz, (1 : ℝ) / (p : ℝ) ≤ Real.exp 1 * Real.log (1 + Real.log (M : ℝ)) := by
      calc ∑ p ∈ Pz, (1 : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ (Icc 1 M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubM fun _ _ _ => by positivity
        _ ≤ Real.exp 1 * Real.log (1 + Real.log (M : ℝ)) := sum_prime_inv_le hM3
    have hlogM_pos : 0 < 1 + Real.log (M : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      linarith [Real.log_nonneg this]
    calc ∏ p ∈ Pz, (1 - (p : ℝ) ^ (-(1 - η)))⁻¹
        ≤ ∏ p ∈ Pz, Real.exp (3 * Real.exp 1 / (p : ℝ)) :=
          Finset.prod_le_prod₀ (fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.1 hp).2.1.two_le
            have hu1 : (p : ℝ) ^ (-(1 - η)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
            positivity) hfac
      _ = Real.exp (3 * Real.exp 1 * ∑ p ∈ Pz, (1 : ℝ) / (p : ℝ)) := by
          rw [← Real.exp_sum, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ Real.exp (3 * Real.exp 1 * (Real.exp 1 * Real.log (1 + Real.log (M : ℝ)))) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hsum_p (by positivity))
      _ = (1 + Real.log (M : ℝ)) ^ (3 * Real.exp 2) := by
          rw [Real.rpow_def_of_pos hlogM_pos]
          congr 1
          have he2 : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add]; norm_num
          calc 3 * Real.exp 1 * (Real.exp 1 * Real.log (1 + Real.log (M : ℝ)))
              = Real.log (1 + Real.log (M : ℝ)) * (3 * (Real.exp 1 * Real.exp 1)) := by ring
            _ = Real.log (1 + Real.log (M : ℝ)) * (3 * Real.exp 2) := by rw [he2]
  -- Step 4: Combine everything with `harmonic_le_one_add_log N`.
  have hharm : ∑ b ∈ Icc 1 N, (1 : ℝ) / (b : ℝ) ≤ 1 + Real.log (M : ℝ) := by
    have h1 := harmonic_le_one_add_log N
    have hle : max (1 : ℝ) (N : ℝ) ≤ (M : ℝ) := by
      rw [hMR]; exact max_le (le_max_of_le_left (by norm_num)) (le_max_right _ _)
    linarith [Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hle]
  have hlogM_pos : 0 < 1 + Real.log (M : ℝ) := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
    linarith [Real.log_nonneg this]
  have hpow_combine : (1 + Real.log (M : ℝ)) ^ (3 * Real.exp 2) * (1 + Real.log (M : ℝ)) =
      (1 + Real.log (M : ℝ)) ^ (1 + 3 * Real.exp 2) := by
    rw [Real.rpow_add hlogM_pos, Real.rpow_one, mul_comm]
  rw [← hMR]
  calc ∑ n ∈ S, (1 : ℝ) / (n : ℝ)
      ≤ Real.exp (-t ^ 2) *
          (∑ a ∈ (Icc 1 N).filter (SmoothAt z), (a : ℝ) ^ (-(1 - η))) *
          (∑ b ∈ Icc 1 N, (1 : ℝ) / (b : ℝ)) := hrankin
    _ ≤ Real.exp (-t ^ 2) *
          (1 + Real.log (M : ℝ)) ^ (3 * Real.exp 2) *
          (1 + Real.log (M : ℝ)) := by
        refine mul_le_mul ?_ hharm (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (hsmooth_le.trans heuler_le) (Real.exp_pos _).le
    _ = Real.exp (-t ^ 2) * (1 + Real.log (M : ℝ)) ^ (1 + 3 * Real.exp 2) := by
        rw [mul_assoc, hpow_combine]

end GoldbachBelowTwo.Distribution.R2.KernelReduction
