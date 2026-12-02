import GoldbachBelowTwo.Analytic.AllEvenDenominator

/-!
# Grouping by radical: `auxSum Q ≤ G_*(Q)` (paper §4.1)

The tuples `(s, u, v)` with `s ∣ 2·3·…·23` squarefree, `u, v` odd and `suv ≤ Q` are grouped by
`r = rad(suv) ≤ Q`. A tuple in the fibre over `r` is encoded by its local data
`(1_{ℓ ∣ s}, v_ℓ(u), v_ℓ(v))` at each `ℓ ∣ r`; the encoding is injective, so the fibre sum is at
most `∏_{ℓ ∣ r} (local mass at ℓ)`, and the local mass at `ℓ` is at most `g(ℓ)`:
`1` at `ℓ = 2` and `(1 + w(ℓ))(1-1/ℓ)^{-2} - 1 ≤ 2/(ℓ-2)` at odd `ℓ`.
This proves `GstarGroupingPremise`, hence (ae:den) unconditionally (`Gstar_ge'`).
-/

open Real Finset

namespace GoldbachBelowTwo

theorem auxPrimes_prime : ∀ p ∈ auxPrimes, p.Prime := by
  unfold auxPrimes; decide

theorem two_mem_auxPrimes : 2 ∈ auxPrimes := by
  unfold auxPrimes; decide

/-- Auxiliary weight extended by `0` off the auxiliary primes. -/
noncomputable def wS (ℓ : ℕ) : ℝ := if ℓ ∈ auxPrimes then auxW ℓ else 0

/-- Local weight of the local datum `(e, a, b)` at `ℓ`. -/
noncomputable def locW (ℓ : ℕ) (x : ℕ × ℕ × ℕ) : ℝ :=
  (if x.1 = 1 then wS ℓ else 1) * (1 / (ℓ : ℝ)) ^ x.2.1 * (1 / (ℓ : ℝ)) ^ x.2.2

/-- The box of local data. -/
def locBox (M : ℕ) : Finset (ℕ × ℕ × ℕ) := range 2 ×ˢ (range (M + 1) ×ˢ range (M + 1))

/-- Admissible nonzero local data at `ℓ` (no `u, v` valuation at `2`). -/
def locC (M ℓ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (locBox M).filter (fun x => x ≠ (0, 0, 0) ∧ (ℓ = 2 → x.2 = (0, 0)))

theorem wS_nonneg (ℓ : ℕ) : 0 ≤ wS ℓ := by
  unfold wS
  split_ifs with h
  · exact auxW_nonneg ℓ (auxPrimes_prime ℓ h).two_le
  · exact le_rfl

theorem locW_nonneg (ℓ : ℕ) (x : ℕ × ℕ × ℕ) : 0 ≤ locW ℓ x := by
  unfold locW
  have := wS_nonneg ℓ
  have h1 : 0 ≤ (if x.1 = 1 then wS ℓ else 1) := by split_ifs <;> linarith
  positivity

theorem geom_le {ℓ : ℝ} (hℓ : 2 < ℓ) (n : ℕ) :
    ∑ a ∈ range n, (1 / ℓ) ^ a ≤ ℓ / (ℓ - 1) := by
  have hx0 : 0 < 1 / ℓ := by positivity
  have hx1 : 1 / ℓ < 1 := by rw [div_lt_one (by linarith)]; linarith
  rw [geom_sum_eq hx1.ne n]
  have hpow : 0 ≤ (1 / ℓ) ^ n := by positivity
  have hne : 1 / ℓ - 1 ≠ 0 := by intro h; linarith
  have hne2 : ℓ - 1 ≠ 0 := by intro h; linarith
  have e : ℓ / (ℓ - 1) = (0 - 1) / (1 / ℓ - 1) := by
    rw [div_eq_div_iff hne2 hne]
    field_simp
    ring
  rw [e]
  apply div_le_div_of_nonpos_of_le (by linarith) (by linarith)

/-- The local mass at a prime is at most the generic weight. -/
theorem sum_locC_le (M ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∑ x ∈ locC M ℓ, locW ℓ x ≤ gStar ℓ := by
  by_cases h2 : ℓ = 2
  · subst h2
    have hsub : locC M 2 ⊆ {(1, 0, 0)} := by
      rintro ⟨e, a, b⟩ hx
      simp only [locC, locBox, mem_filter, mem_product, mem_range, ne_eq, Prod.mk.injEq,
        forall_const] at hx
      rw [mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
      omega
    calc ∑ x ∈ locC M 2, locW 2 x ≤ ∑ x ∈ ({(1, 0, 0)} : Finset (ℕ × ℕ × ℕ)), locW 2 x :=
          sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => locW_nonneg 2 x)
      _ = gStar 2 := by
          simp [locW, wS, two_mem_auxPrimes, auxW, gStar]
  · have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
    have hl : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ3
    have hsub : locC M ℓ ⊆ (locBox M).erase (0, 0, 0) := by
      intro x hx
      simp only [locC, mem_filter] at hx
      exact mem_erase.mpr ⟨hx.2.1, hx.1⟩
    have h0mem : ((0, 0, 0) : ℕ × ℕ × ℕ) ∈ locBox M := by
      simp [locBox]
    set G := ∑ a ∈ range (M + 1), (1 / (ℓ : ℝ)) ^ a with hG
    have hbox : ∑ x ∈ locBox M, locW ℓ x = (1 + wS ℓ) * G * G := by
      unfold locBox
      rw [sum_product]
      simp only [sum_product, locW]
      rw [sum_range_succ, sum_range_succ, sum_range_zero]
      simp only [show (0 : ℕ) ≠ 1 by decide, ite_true, ite_false, zero_add, one_mul]
      have hGG : G * G = ∑ x ∈ range (M + 1), ∑ y ∈ range (M + 1),
          (1 / (ℓ : ℝ)) ^ x * (1 / (ℓ : ℝ)) ^ y := by rw [hG, sum_mul_sum]
      have e1 : ∑ x ∈ range (M + 1), ∑ y ∈ range (M + 1),
          wS ℓ * (1 / (ℓ : ℝ)) ^ x * (1 / (ℓ : ℝ)) ^ y = wS ℓ * (G * G) := by
        rw [hGG, mul_sum]
        refine sum_congr rfl (fun x _ => ?_)
        rw [mul_sum]
        refine sum_congr rfl (fun y _ => ?_)
        ring
      rw [e1, ← hGG]
      ring
    have hle := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => locW_nonneg ℓ x)
    rw [sum_erase_eq_sub h0mem, hbox] at hle
    have hloc0 : locW ℓ (0, 0, 0) = 1 := by simp [locW]
    rw [hloc0] at hle
    have hG0 : 0 ≤ G := sum_nonneg (fun _ _ => by positivity)
    have hGle : G ≤ (ℓ : ℝ) / ((ℓ : ℝ) - 1) := geom_le (by linarith) _
    have hw0 := wS_nonneg ℓ
    have hwle : wS ℓ ≤ 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2)) := by
      unfold wS
      by_cases h : ℓ ∈ auxPrimes
      · rw [if_pos h]; unfold auxW; rw [if_neg h2]
      · rw [if_neg h]; apply div_nonneg zero_le_one; nlinarith
    have hgs : gStar ℓ = 2 / ((ℓ : ℝ) - 2) := by simp [gStar, h2]
    rw [hgs]
    have hG2 : G * G ≤ ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 := by nlinarith
    have hkey : (1 + 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2))) * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 - 1 =
        2 / ((ℓ : ℝ) - 2) := by
      have h1 : (ℓ : ℝ) - 1 ≠ 0 := by intro h; linarith
      have h2' : (ℓ : ℝ) - 2 ≠ 0 := by intro h; linarith
      have h0 : (ℓ : ℝ) ≠ 0 := by intro h; linarith
      field_simp
      ring
    have hA : (1 + wS ℓ) * G * G ≤
        (1 + 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2))) * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) ^ 2 := by
      rw [mul_assoc]
      apply mul_le_mul (by linarith) hG2 (mul_nonneg hG0 hG0) (by linarith)
    linarith

/-! ### Tuples and their radicals -/

/-- Tuples `(A, u, v)`: `A ⊆ {2,…,23}` (so `s = ∏ A`), `u, v` odd, `s u v ≤ M`. -/
def trip (M : ℕ) : Finset (Finset ℕ × ℕ × ℕ) :=
  (auxPrimes.powerset ×ˢ (range (M + 1) ×ˢ range (M + 1))).filter
    (fun t => Odd t.2.1 ∧ Odd t.2.2 ∧ (∏ p ∈ t.1, p) * t.2.1 * t.2.2 ≤ M)

/-- `n = s u v`. -/
def nT (t : Finset ℕ × ℕ × ℕ) : ℕ := (∏ p ∈ t.1, p) * t.2.1 * t.2.2

/-- The weight `w(s)/(uv)`. -/
noncomputable def FT (t : Finset ℕ × ℕ × ℕ) : ℝ :=
  (∏ ℓ ∈ t.1, auxW ℓ) * (1 / ((t.2.1 : ℝ) * t.2.2))

/-- The radical. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Local encoding of a tuple at the primes of `R`. -/
noncomputable def enc (R : Finset ℕ) (t : Finset ℕ × ℕ × ℕ) : (ℓ : ℕ) → ℓ ∈ R → ℕ × ℕ × ℕ :=
  fun ℓ _ => (if ℓ ∈ t.1 then 1 else 0, t.2.1.factorization ℓ, t.2.2.factorization ℓ)

theorem trip_facts {M : ℕ} {t : Finset ℕ × ℕ × ℕ} (ht : t ∈ trip M) :
    t.1 ⊆ auxPrimes ∧ Odd t.2.1 ∧ Odd t.2.2 ∧ nT t ≤ M ∧ nT t ≠ 0 := by
  simp only [trip, mem_filter, mem_product, mem_powerset] at ht
  obtain ⟨⟨hA, _, _⟩, hu, hv, hle⟩ := ht
  refine ⟨hA, hu, hv, hle, ?_⟩
  unfold nT
  have h1 : ∏ p ∈ t.1, p ≠ 0 := prod_ne_zero_iff.mpr (fun p hp =>
    (auxPrimes_prime p (hA hp)).ne_zero)
  have h2 : t.2.1 ≠ 0 := by rintro h; rw [h] at hu; exact Nat.not_odd_zero hu
  have h3 : t.2.2 ≠ 0 := by rintro h; rw [h] at hv; exact Nat.not_odd_zero hv
  exact mul_ne_zero (mul_ne_zero h1 h2) h3

theorem primeFactors_nT {M : ℕ} {t : Finset ℕ × ℕ × ℕ} (ht : t ∈ trip M) :
    (nT t).primeFactors = t.1 ∪ t.2.1.primeFactors ∪ t.2.2.primeFactors := by
  obtain ⟨hA, hu, hv, _, hn⟩ := trip_facts ht
  unfold nT at hn ⊢
  have h12 : (∏ p ∈ t.1, p) * t.2.1 ≠ 0 := left_ne_zero_of_mul hn
  rw [Nat.primeFactors_mul h12 (right_ne_zero_of_mul hn),
    Nat.primeFactors_mul (left_ne_zero_of_mul h12) (right_ne_zero_of_mul h12),
    Nat.primeFactors_prod (fun p hp => auxPrimes_prime p (hA hp))]

/-- `∏_{ℓ ∈ R} ℓ^{v_ℓ(u)} = u` when the primes of `u` lie in `R`. -/
theorem prod_pow_factorization_of_subset {u : ℕ} (hu : u ≠ 0) {R : Finset ℕ}
    (hR : u.primeFactors ⊆ R) : ∏ ℓ ∈ R, ((ℓ : ℝ)) ^ u.factorization ℓ = u := by
  have h : ∏ x ∈ u.primeFactors, x ^ u.factorization x = u := by
    have := Nat.prod_factorization_pow_eq_self hu
    simpa [Finsupp.prod] using this
  have h2 : ∏ x ∈ R, x ^ u.factorization x = u := by
    rw [← prod_subset hR (fun x _ hx => by
      rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero])]
    exact h
  exact_mod_cast h2

theorem prod_inv_pow_factorization_of_subset {u : ℕ} (hu : u ≠ 0) {R : Finset ℕ}
    (hR : u.primeFactors ⊆ R) : ∏ ℓ ∈ R, (1 / (ℓ : ℝ)) ^ u.factorization ℓ = 1 / (u : ℝ) := by
  simp only [one_div, inv_pow]
  rw [prod_inv_distrib]
  congr 1
  exact prod_pow_factorization_of_subset hu hR

/-- The bound for one fibre. -/
theorem fibre_le (M r : ℕ) :
    ∑ t ∈ (trip M).filter (fun t => rad (nT t) = r), FT t ≤ ∏ ℓ ∈ r.primeFactors, gStar ℓ := by
  classical
  set R := r.primeFactors with hRdef
  set fib := (trip M).filter (fun t => rad (nT t) = r) with hfib
  have hfR : ∀ t ∈ fib, t ∈ trip M ∧ t.1 ∪ t.2.1.primeFactors ∪ t.2.2.primeFactors = R := by
    intro t ht
    rw [hfib, mem_filter] at ht
    refine ⟨ht.1, ?_⟩
    rw [← primeFactors_nT ht.1, hRdef, ← ht.2]
    unfold rad
    rw [Nat.primeFactors_prod_primeFactors]
  set G : ((ℓ : ℕ) → ℓ ∈ R → ℕ × ℕ × ℕ) → ℝ :=
    fun x => ∏ y ∈ R.attach, locW y.1 (x y.1 y.2) with hGdef
  -- the weight is the product of local weights
  have hFG : ∀ t ∈ fib, FT t = G (enc R t) := by
    intro t ht
    obtain ⟨htrip, hR⟩ := hfR t ht
    obtain ⟨hA, hu, hv, _, hn⟩ := trip_facts htrip
    have hu0 : t.2.1 ≠ 0 := by rintro h; rw [h] at hu; exact Nat.not_odd_zero hu
    have hv0 : t.2.2 ≠ 0 := by rintro h; rw [h] at hv; exact Nat.not_odd_zero hv
    have hAR : t.1 ⊆ R := by rw [← hR]; intro x hx; simp [hx]
    have huR : t.2.1.primeFactors ⊆ R := by rw [← hR]; intro x hx; simp [hx]
    have hvR : t.2.2.primeFactors ⊆ R := by rw [← hR]; intro x hx; simp [hx]
    rw [hGdef]
    simp only [enc]
    rw [prod_attach R (fun ℓ => locW ℓ (if ℓ ∈ t.1 then 1 else 0, t.2.1.factorization ℓ,
      t.2.2.factorization ℓ))]
    have hloc : ∀ ℓ ∈ R, locW ℓ (if ℓ ∈ t.1 then 1 else 0, t.2.1.factorization ℓ,
        t.2.2.factorization ℓ) = (if ℓ ∈ t.1 then auxW ℓ else 1) *
          (1 / (ℓ : ℝ)) ^ t.2.1.factorization ℓ * (1 / (ℓ : ℝ)) ^ t.2.2.factorization ℓ := by
      intro ℓ _
      unfold locW
      by_cases h : ℓ ∈ t.1
      · simp [h, wS, hA h]
      · simp only [if_neg h]
        norm_num
    rw [prod_congr rfl hloc, prod_mul_distrib, prod_mul_distrib, prod_ite_mem,
      inter_eq_right.mpr hAR, prod_inv_pow_factorization_of_subset hu0 huR,
      prod_inv_pow_factorization_of_subset hv0 hvR]
    unfold FT
    rw [mul_assoc, one_div_mul_one_div]
  -- injectivity of the encoding on the fibre
  have hinj : Set.InjOn (enc R) (fib : Set (Finset ℕ × ℕ × ℕ)) := by
    intro t ht t' ht' heq
    obtain ⟨htrip, hR⟩ := hfR t ht
    obtain ⟨htrip', hR'⟩ := hfR t' ht'
    obtain ⟨_, hu, hv, _, _⟩ := trip_facts htrip
    obtain ⟨_, hu', hv', _, _⟩ := trip_facts htrip'
    have hloc : ∀ ℓ (h : ℓ ∈ R), enc R t ℓ h = enc R t' ℓ h := fun ℓ h =>
      congr_fun (congr_fun heq ℓ) h
    simp only [enc, Prod.mk.injEq] at hloc
    have hu0 : t.2.1 ≠ 0 := by rintro h; rw [h] at hu; exact Nat.not_odd_zero hu
    have hv0 : t.2.2 ≠ 0 := by rintro h; rw [h] at hv; exact Nat.not_odd_zero hv
    have hu0' : t'.2.1 ≠ 0 := by rintro h; rw [h] at hu'; exact Nat.not_odd_zero hu'
    have hv0' : t'.2.2 ≠ 0 := by rintro h; rw [h] at hv'; exact Nat.not_odd_zero hv'
    have memR : ∀ ℓ, (ℓ ∈ t.1 ∨ ℓ ∈ t.2.1.primeFactors ∨ ℓ ∈ t.2.2.primeFactors) → ℓ ∈ R := by
      intro ℓ h; rw [← hR]; simp only [mem_union]; tauto
    have memR' : ∀ ℓ, (ℓ ∈ t'.1 ∨ ℓ ∈ t'.2.1.primeFactors ∨ ℓ ∈ t'.2.2.primeFactors) →
        ℓ ∈ R := by
      intro ℓ h; rw [← hR']; simp only [mem_union]; tauto
    have hfac : ∀ (a b : ℕ), a ≠ 0 → b ≠ 0 → (∀ ℓ ∈ a.primeFactors, ℓ ∈ R) →
        (∀ ℓ ∈ b.primeFactors, ℓ ∈ R) → (∀ ℓ ∈ R, a.factorization ℓ = b.factorization ℓ) →
        a = b := by
      intro a b ha hb haR hbR hab
      refine Nat.eq_of_factorization_eq ha hb (fun p => ?_)
      by_cases hp : p ∈ R
      · exact hab p hp
      · have h1 : p ∉ a.factorization.support := by
          rw [Nat.support_factorization]; exact fun h => hp (haR p h)
        have h2 : p ∉ b.factorization.support := by
          rw [Nat.support_factorization]; exact fun h => hp (hbR p h)
        rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
    have hA : t.1 = t'.1 := by
      ext ℓ
      constructor
      · intro h
        have hℓ := memR ℓ (Or.inl h)
        have := (hloc ℓ hℓ).1
        rw [if_pos h] at this
        by_contra h'
        rw [if_neg h'] at this
        exact one_ne_zero this
      · intro h
        have hℓ := memR' ℓ (Or.inl h)
        have := (hloc ℓ hℓ).1
        rw [if_pos h] at this
        by_contra h'
        rw [if_neg h'] at this
        exact zero_ne_one this
    have hu_eq : t.2.1 = t'.2.1 := hfac _ _ hu0 hu0'
      (fun ℓ h => memR ℓ (Or.inr (Or.inl h))) (fun ℓ h => memR' ℓ (Or.inr (Or.inl h)))
      (fun ℓ h => (hloc ℓ h).2.1)
    have hv_eq : t.2.2 = t'.2.2 := hfac _ _ hv0 hv0'
      (fun ℓ h => memR ℓ (Or.inr (Or.inr h))) (fun ℓ h => memR' ℓ (Or.inr (Or.inr h)))
      (fun ℓ h => (hloc ℓ h).2.2)
    exact Prod.ext hA (Prod.ext hu_eq hv_eq)
  -- the encoding lands in the admissible local data
  have hmaps : fib.image (enc R) ⊆ R.pi (fun ℓ => locC M ℓ) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨htrip, hR⟩ := hfR t ht
    obtain ⟨_, hu, hv, hle, hn⟩ := trip_facts htrip
    have hu0 : t.2.1 ≠ 0 := by rintro h; rw [h] at hu; exact Nat.not_odd_zero hu
    have hv0 : t.2.2 ≠ 0 := by rintro h; rw [h] at hv; exact Nat.not_odd_zero hv
    have hun : t.2.1 ≤ M := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ⟨(∏ p ∈ t.1, p) * t.2.2, by unfold nT; ring⟩) hle
    have hvn : t.2.2 ≤ M := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ⟨(∏ p ∈ t.1, p) * t.2.1, by unfold nT; ring⟩) hle
    rw [mem_pi]
    intro ℓ hℓ
    have hℓ' := hℓ
    rw [← hR] at hℓ'
    simp only [mem_union] at hℓ'
    have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors (hRdef ▸ hℓ)
    simp only [enc, locC, locBox, mem_filter, mem_product, mem_range, ne_eq, Prod.mk.injEq]
    refine ⟨⟨by split_ifs <;> omega,
      by have := Nat.factorization_lt ℓ hu0; omega,
      by have := Nat.factorization_lt ℓ hv0; omega⟩, ?_, ?_⟩
    · rintro ⟨h1, h2, h3⟩
      rcases hℓ' with (h | h) | h
      · rw [if_pos h] at h1; exact one_ne_zero h1
      · have := hℓp.factorization_pos_of_dvd hu0 (Nat.dvd_of_mem_primeFactors h); omega
      · have := hℓp.factorization_pos_of_dvd hv0 (Nat.dvd_of_mem_primeFactors h); omega
    · rintro rfl
      refine ⟨Nat.factorization_eq_zero_of_not_dvd ?_, Nat.factorization_eq_zero_of_not_dvd ?_⟩
      · exact fun h => (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr h)
      · exact fun h => (Nat.not_even_iff_odd.mpr hv) (even_iff_two_dvd.mpr h)
  calc ∑ t ∈ fib, FT t = ∑ t ∈ fib, G (enc R t) := sum_congr rfl hFG
    _ = ∑ x ∈ fib.image (enc R), G x := (sum_image hinj).symm
    _ ≤ ∑ x ∈ R.pi (fun ℓ => locC M ℓ), G x :=
        sum_le_sum_of_subset_of_nonneg hmaps (fun x _ _ =>
          prod_nonneg (fun y _ => locW_nonneg _ _))
    _ = ∏ ℓ ∈ R, ∑ x ∈ locC M ℓ, locW ℓ x := (prod_sum R (fun ℓ => locC M ℓ) locW).symm
    _ ≤ ∏ ℓ ∈ R, gStar ℓ := prod_le_prod₀ (fun ℓ _ => sum_nonneg (fun x _ => locW_nonneg ℓ x))
        (fun ℓ hℓ => sum_locC_le M ℓ (Nat.prime_of_mem_primeFactors (hRdef ▸ hℓ)))

/-- Grouping by radical, in natural-number form. -/
theorem sum_trip_le (M : ℕ) :
    ∑ t ∈ trip M, FT t ≤
      ∑ r ∈ (Icc 1 M).filter Squarefree, ∏ ℓ ∈ r.primeFactors, gStar ℓ := by
  classical
  have hmaps : ∀ t ∈ trip M, rad (nT t) ∈ (Icc 1 M).filter Squarefree := by
    intro t ht
    obtain ⟨_, _, _, hle, hn⟩ := trip_facts ht
    rw [mem_filter, mem_Icc]
    have hpos : 0 < rad (nT t) := prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
    refine ⟨⟨hpos, le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      (Nat.prod_primeFactors_dvd _)) hle⟩, Nat.squarefree_prod_primeFactors _⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  exact sum_le_sum (fun r _ => fibre_le M r)

/-! ### From the nested odd sums to the tuple sum -/

theorem oddDouble_div_nat (Q : ℝ) (s : ℕ) (hs : 1 ≤ s) :
    oddDouble (Q / s) = ∑ u ∈ range (⌊Q⌋₊ + 1), ∑ v ∈ range (⌊Q⌋₊ + 1),
      if Odd u ∧ Odd v ∧ s * u * v ≤ ⌊Q⌋₊ then 1 / ((u : ℝ) * v) else 0 := by
  classical
  set M := ⌊Q⌋₊ with hM
  unfold oddDouble oddUpTo
  rw [Nat.floor_div_natCast, ← hM]
  simp only [Nat.floor_div_natCast, ← hM]
  have hsub : (range (M / s + 1)).filter Odd ⊆ (range (M + 1)).filter Odd := by
    intro u hu
    simp only [mem_filter, mem_range] at hu ⊢
    exact ⟨lt_of_lt_of_le hu.1 (Nat.succ_le_succ (Nat.div_le_self _ _)), hu.2⟩
  rw [sum_subset hsub (fun u hu hu' => by
    simp only [mem_filter, mem_range, not_and] at hu hu'
    have hlt : M / s < u := by
      by_contra h
      exact hu' (by omega) hu.2
    rw [Nat.div_eq_of_lt hlt]
    apply sum_eq_zero
    intro v hv
    simp only [mem_filter, mem_range] at hv
    exfalso
    have : v = 0 := by omega
    rw [this] at hv
    exact Nat.not_odd_zero hv.2)]
  rw [sum_filter]
  refine sum_congr rfl (fun u hu => ?_)
  by_cases hodd : Odd u
  · rw [if_pos hodd, ← sum_filter]
    have hu1 : 1 ≤ u := by obtain ⟨k, rfl⟩ := hodd; omega
    refine sum_congr ?_ (fun _ _ => rfl)
    ext v
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : v ≤ M / s / u := by omega
      rw [Nat.le_div_iff_mul_le (by omega), Nat.le_div_iff_mul_le (by omega)] at h3
      have h4 : s * u * v ≤ M := by nlinarith
      have h5 : v ≤ s * u * v := Nat.le_mul_of_pos_left v (Nat.mul_pos (by omega) (by omega))
      exact ⟨by omega, hodd, h2, h4⟩
    · rintro ⟨h1, _, h2, h3⟩
      refine ⟨?_, h2⟩
      have h4 : v ≤ M / s / u := by
        rw [Nat.le_div_iff_mul_le (by omega), Nat.le_div_iff_mul_le (by omega)]
        nlinarith
      omega
  · rw [if_neg hodd]
    symm
    apply sum_eq_zero
    intro v _
    rw [if_neg (fun h => hodd h.1)]

/-- The auxiliary sum is the tuple sum. -/
theorem auxSum_eq_sum_trip (Q : ℝ) : auxSum Q = ∑ t ∈ trip ⌊Q⌋₊, FT t := by
  classical
  unfold auxSum trip
  rw [sum_filter, sum_product]
  refine sum_congr rfl (fun A hA => ?_)
  have hA' : A ⊆ auxPrimes := mem_powerset.mp hA
  have hs : 1 ≤ ∏ p ∈ A, p := Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr
    (fun p hp => (auxPrimes_prime p (hA' hp)).ne_zero))
  have hcast : (∏ ℓ ∈ A, (ℓ : ℝ)) = ((∏ ℓ ∈ A, ℓ : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, oddDouble_div_nat Q _ hs, sum_product, mul_sum]
  refine sum_congr rfl (fun u _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun v _ => ?_)
  unfold FT
  simp only
  split_ifs <;> simp

/-- **Grouping by radical** holds. -/
theorem gstarGroupingPremise_holds : GstarGroupingPremise := by
  intro Q
  rw [auxSum_eq_sum_trip]
  exact sum_trip_le _

/-- **(ae:den)**, unconditional:
`G_*(Q) ≥ 3((log Q - .845)²/8 + .45(log Q - .845))` for `Q > 0`, `log Q > .845`. -/
theorem Gstar_ge' {Q : ℝ} (hQ : 0 < Q) (hlog : 845 / 1000 < Real.log Q) :
    3 * ((Real.log Q - 845 / 1000) ^ 2 / 8 + 45 / 100 * (Real.log Q - 845 / 1000)) ≤
      Gstar Q :=
  Gstar_ge gstarGroupingPremise_holds hQ hlog

end GoldbachBelowTwo
