import GoldbachBelowTwo.Analytic.AllEvenGrouping
import GoldbachBelowTwo.Sieve.SelbergDiagonalization.Weights

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# One-dimensional Selberg denominator `G_{N,1}(Z)` and `(ae:oned)` (paper §4.1)

Proves:
1. 1D local loss `1 / G_{N,1}(Z) ≤ (V_N(z)/v(z)) * exp(c/((z-2) log z)) / G_{*,1}(Z)`.
2. 1D lower bound `(ae:oned)`: `G_{*,1}(Z) ≥ 1.5 * ((log Z - .5)/2 + .45)` for
   `Z ≥ 3·5·7·11·13·17·19·23`.
3. Bridge to `Sieve.selbergJ` for the prime density `g(ℓ) = 1/(ℓ - 1)` on odd primes
   `ℓ ≤ Z` not dividing `N`, and `gProd g m = 1 / φ(m)` on squarefree `m`.
-/

open Real Finset

namespace GoldbachBelowTwo.AllEvenExcl

/-! ### 1D weights and denominators -/

/-- Generic 1D sieve weight: `0` at `2`, `1/(ℓ-2)` at odd primes. -/
noncomputable def gStar1 (ℓ : ℕ) : ℝ := if ℓ = 2 then 0 else 1 / ((ℓ : ℝ) - 2)

/-- 1D weight for `N`: `0` at `2` and at `ℓ ∣ N`, `1/(ℓ-2)` at odd primes `ℓ ∤ N`. -/
noncomputable def gN1 (N ℓ : ℕ) : ℝ :=
  if ℓ = 2 ∨ ℓ ∣ N then 0 else 1 / ((ℓ : ℝ) - 2)

/-- Generic 1D denominator `G_{*,1}(Q)`. -/
noncomputable def Gstar1 (Q : ℝ) : ℝ := sqfreeSum gStar1 Q

/-- 1D denominator `G_{N,1}(Q)` coprime to `2N`. -/
noncomputable def GN1 (N : ℕ) (Q : ℝ) : ℝ := sqfreeSum (gN1 N) Q

theorem gStar1_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ gStar1 p := by
  unfold gStar1
  split_ifs with h
  · exact le_rfl
  · have : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
    apply div_nonneg zero_le_one; linarith

theorem gN1_nonneg (N p : ℕ) (hp : p.Prime) : 0 ≤ gN1 N p := by
  unfold gN1
  split_ifs with h
  · exact le_rfl
  · have : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
    apply div_nonneg zero_le_one; linarith

theorem Gstar1_nonneg (Q : ℝ) : 0 ≤ Gstar1 Q := by
  unfold Gstar1 sqfreeSum
  refine sum_nonneg fun q _ => prod_nonneg fun p hp => ?_
  exact gStar1_nonneg p (Nat.prime_of_mem_primeFactors hp)

/-! ### 1D local loss -/

/-- `G_{N,1}(Q) ≥ G_{*,1}(Q) ∏_{ℓ ∣ N, ℓ > 2} (ℓ-2)/(ℓ-1)`. -/
theorem GN1_ge {N : ℕ} (hN : N ≠ 0) (Q : ℝ) :
    Gstar1 Q * ∏ ℓ ∈ oddPF N, locRatio ℓ ≤ GN1 N Q := by
  classical
  set g : ℕ → ℝ := fun p => if p.Prime then gStar1 p else 0 with hg
  set g' : ℕ → ℝ := fun p => if p.Prime then gN1 N p else 0 with hg'
  have hGs : Gstar1 Q = sqfreeSum g Q :=
    sqfreeSum_congr_primes (fun p hp => by simp [hg, hp]) Q
  have hGN : GN1 N Q = sqfreeSum g' Q :=
    sqfreeSum_congr_primes (fun p hp => by simp [hg', hp]) Q
  have hS : ∀ p ∈ oddPF N, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hmem : ∀ p ∈ oddPF N, p.Prime ∧ p ∣ N ∧ 2 < p := fun p hp => by
    have h := mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors h.1, Nat.dvd_of_mem_primeFactors h.1, h.2⟩
  have key := sqfreeSum_compare (oddPF N) hS g g'
    (fun p => by
      simp only [hg']; split_ifs with h1
      · exact gN1_nonneg N p h1
      · exact le_rfl)
    (fun p hp => by
      obtain ⟨h1, h2, h3⟩ := hmem p hp
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast h3
      have hne2 : p ≠ 2 := by omega
      simp only [hg, hg', gN1, gStar1, h1, hne2, h2, ↓reduceIte, or_true]
      apply div_nonneg zero_le_one; linarith)
    (fun p hp => by
      simp only [hg, hg', gN1, gStar1]
      by_cases h1 : p.Prime
      · simp only [h1, ↓reduceIte]
        by_cases h2 : p = 2
        · simp [h2]
        · have hndvd : ¬ p ∣ N := fun hdiv =>
            hp (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨h1, hdiv, hN⟩,
              by have := h1.two_le; omega⟩)
          simp [h2, hndvd]
      · simp [h1]) Q
  rw [hGs, hGN]
  refine le_trans (le_of_eq ?_) key
  rw [mul_comm]
  congr 1
  refine prod_congr rfl fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := hmem p hp
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast h3
  have hne2 : p ≠ 2 := by omega
  simp only [hg, hg', gN1, gStar1, locRatio, h1, hne2, h2, ↓reduceIte, or_true]
  have n2 : (p : ℝ) - 2 ≠ 0 := by linarith
  have n1 : (p : ℝ) - 1 ≠ 0 := by linarith
  grind

/-- 1D `(ae:loss)`, product form. -/
theorem GN1_mul_VNz_ge {N : ℕ} (hN : N ≠ 0) (Q : ℝ) {z c : ℝ} (hz : 2 < z)
    (hc : Real.log N ≤ c) :
    Gstar1 Q * vz z * Real.exp (-(c / ((z - 2) * Real.log z))) ≤ GN1 N Q * VNz N z := by
  have h1 := GN1_ge hN Q
  have h2 := prod_large_locRatio_ge hN hz hc
  have hV : 0 ≤ VNz N z := by
    unfold VNz
    refine prod_nonneg fun ℓ hℓ => ?_
    have h := (mem_filter.mp (mem_filter.mp hℓ).1).1
    rw [mem_Icc] at h
    have : (3 : ℝ) ≤ ℓ := by exact_mod_cast h.1
    apply div_nonneg <;> linarith
  rw [vz_eq hN z, prod_oddPF_split N z] at *
  have hGs := Gstar1_nonneg Q
  set A := ∏ ℓ ∈ (oddPF N).filter (fun ℓ => ℓ ≤ ⌊z⌋₊), locRatio ℓ
  set B := ∏ ℓ ∈ (oddPF N).filter (fun ℓ => ¬ ℓ ≤ ⌊z⌋₊), locRatio ℓ
  have hA : 0 ≤ A := prod_nonneg fun ℓ hℓ =>
    (locRatio_pos (oddPF_mem.mp (mem_filter.mp hℓ).1).2.2.2).le
  calc Gstar1 Q * (VNz N z * A) * Real.exp (-(c / ((z - 2) * Real.log z)))
      ≤ Gstar1 Q * (VNz N z * A) * B := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = Gstar1 Q * (A * B) * VNz N z := by ring
    _ ≤ GN1 N Q * VNz N z := mul_le_mul_of_nonneg_right h1 hV

/-- 1D `(ae:loss)`, reciprocal form:
`1 / G_{N,1}(Q) ≤ (V_N(z) / v(z)) * (exp(c / ((z - 2) log z)) / G_{*,1}(Q))`. -/
theorem one_div_GN1_le {N : ℕ} (hN : N ≠ 0) {Q z c : ℝ} (hz : 2 < z)
    (hc : Real.log N ≤ c) (hG : 0 < Gstar1 Q) (hv : 0 < vz z) :
    0 < GN1 N Q ∧
      1 / GN1 N Q ≤ (VNz N z / vz z) * (Real.exp (c / ((z - 2) * Real.log z)) / Gstar1 Q) := by
  have h := GN1_mul_VNz_ge hN Q hz hc
  have hVpos : 0 < VNz N z := by
    unfold VNz
    refine prod_pos fun ℓ hℓ => ?_
    have h1 := (mem_filter.mp (mem_filter.mp hℓ).1).1
    rw [mem_Icc] at h1
    have : (3 : ℝ) ≤ ℓ := by exact_mod_cast h1.1
    apply div_pos <;> linarith
  have hpos : 0 < Gstar1 Q * vz z * Real.exp (-(c / ((z - 2) * Real.log z))) := by positivity
  have hprod_pos : 0 < GN1 N Q * VNz N z := lt_of_lt_of_le hpos h
  have hGNpos : 0 < GN1 N Q := pos_of_mul_pos_left hprod_pos hVpos.le
  refine ⟨hGNpos, ?_⟩
  rw [Real.exp_neg] at h
  have he := Real.exp_pos (c / ((z - 2) * Real.log z))
  have hmul : Gstar1 Q * vz z ≤ GN1 N Q * VNz N z * Real.exp (c / ((z - 2) * Real.log z)) := by
    calc Gstar1 Q * vz z
        = Gstar1 Q * vz z * (Real.exp (c / ((z - 2) * Real.log z)))⁻¹ *
            Real.exp (c / ((z - 2) * Real.log z)) := by field_simp
      _ ≤ GN1 N Q * VNz N z * Real.exp (c / ((z - 2) * Real.log z)) :=
          mul_le_mul_of_nonneg_right h he.le
  rw [div_mul_div_comm, div_le_div_iff₀ hGNpos (mul_pos hv hG), one_mul]
  linarith

/-! ### Auxiliary odd primes `{3, 5, …, 23}` and 1D grouping by radical -/

/-- The odd auxiliary primes `3, 5, …, 23`. -/
@[irreducible] def oddAuxPrimes : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23}

theorem oddAuxPrimes_eq : oddAuxPrimes = insert 3 (insert 5 (insert 7 (insert 11
    (insert 13 (insert 17 (insert 19 (insert 23 ∅))))))) := by
  unfold oddAuxPrimes; rfl

theorem oddAuxPrimes_prime : ∀ p ∈ oddAuxPrimes, p.Prime := by
  unfold oddAuxPrimes; decide

theorem oddAuxPrimes_odd : ∀ p ∈ oddAuxPrimes, Odd p := by
  unfold oddAuxPrimes; decide

theorem two_notMem_oddAuxPrimes : 2 ∉ oddAuxPrimes := by
  unfold oddAuxPrimes; decide

theorem auxPrimes_eq_insert_two : auxPrimes = insert 2 oddAuxPrimes := by
  rw [auxPrimes_eq, oddAuxPrimes_eq]

/-- Total odd auxiliary weight exceeds `1.5`. -/
theorem oddAuxMass_gt : (3 / 2 : ℝ) < auxMass oddAuxPrimes := by
  have h := auxMass_gt_three
  rw [auxPrimes_eq_insert_two, auxMass_insert two_notMem_oddAuxPrimes] at h
  have hw2 : auxW 2 = 1 := by simp [auxW]
  rw [hw2] at h
  linarith

/-- Mean logarithm of odd auxiliary primes is below `0.5`. -/
theorem oddAuxLogMass_le : auxLogMass oddAuxPrimes ≤ 1 / 2 * auxMass oddAuxPrimes := by
  rw [oddAuxPrimes_eq]
  simp (disch := decide) only [auxLogMass_insert, auxMass_insert, auxMass_empty,
    auxLogMass_empty]
  simp only [auxW]
  norm_num
  have h3 := log3_lt
  have h5 := log5_lt
  have h7 := log7_lt
  have h11 := log11_lt
  have h13 := log13_lt
  have h17 := log17_lt
  have h19 := log19_lt
  have h23 := log23_lt
  linarith

/-- Auxiliary weight extended by `0` off `oddAuxPrimes`. -/
noncomputable def wS1 (ℓ : ℕ) : ℝ := if ℓ ∈ oddAuxPrimes then auxW ℓ else 0

theorem wS1_nonneg (ℓ : ℕ) : 0 ≤ wS1 ℓ := by
  unfold wS1
  split_ifs with h
  · exact auxW_nonneg ℓ (oddAuxPrimes_prime ℓ h).two_le
  · exact le_rfl

/-- Local weight of `(e, a)` at `ℓ` for 1D grouping. -/
noncomputable def locW1 (ℓ : ℕ) (x : ℕ × ℕ) : ℝ :=
  (if x.1 = 1 then wS1 ℓ else 1) * (1 / (ℓ : ℝ)) ^ x.2

theorem locW1_nonneg (ℓ : ℕ) (x : ℕ × ℕ) : 0 ≤ locW1 ℓ x := by
  unfold locW1
  have := wS1_nonneg ℓ
  have h1 : 0 ≤ (if x.1 = 1 then wS1 ℓ else 1) := by split_ifs <;> linarith
  positivity

/-- Local data box `{0,1} × {0,…,M}` minus `(0,0)`. -/
def locBox1 (M : ℕ) : Finset (ℕ × ℕ) := range 2 ×ˢ range (M + 1)

def locC1 (M : ℕ) : Finset (ℕ × ℕ) := (locBox1 M).erase (0, 0)

theorem sum_locC1_le (M ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) :
    ∑ x ∈ locC1 M, locW1 ℓ x ≤ gStar1 ℓ := by
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hl : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ3
  have h0mem : ((0, 0) : ℕ × ℕ) ∈ locBox1 M := by simp [locBox1]
  set G := ∑ a ∈ range (M + 1), (1 / (ℓ : ℝ)) ^ a with hG
  have hbox : ∑ x ∈ locBox1 M, locW1 ℓ x = (1 + wS1 ℓ) * G := by
    unfold locBox1
    rw [sum_product]
    simp only [locW1]
    rw [sum_range_succ, sum_range_succ, sum_range_zero]
    simp only [show (0 : ℕ) ≠ 1 by decide, ite_true, ite_false, zero_add, one_mul, ← mul_sum]
    rw [← hG]
    ring
  unfold locC1
  rw [sum_erase_eq_sub h0mem, hbox]
  have hloc0 : locW1 ℓ (0, 0) = 1 := by simp [locW1]
  rw [hloc0]
  have hG0 : 0 ≤ G := sum_nonneg fun _ _ => by positivity
  have hGle : G ≤ (ℓ : ℝ) / ((ℓ : ℝ) - 1) := geom_le (by linarith) _
  have hw0 := wS1_nonneg ℓ
  have hwle : wS1 ℓ ≤ 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2)) := by
    unfold wS1
    by_cases h : ℓ ∈ oddAuxPrimes
    · simp only [h, ↓reduceIte, auxW, hℓ2]; exact le_rfl
    · simp only [h, ↓reduceIte]; apply div_nonneg zero_le_one; nlinarith
  have hgs : gStar1 ℓ = 1 / ((ℓ : ℝ) - 2) := by simp [gStar1, hℓ2]
  rw [hgs]
  have hkey : (1 + 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2))) * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) - 1 =
      1 / ((ℓ : ℝ) - 2) := by
    have h1 : (ℓ : ℝ) - 1 ≠ 0 := by linarith
    have h2' : (ℓ : ℝ) - 2 ≠ 0 := by linarith
    have h0 : (ℓ : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  have hA : (1 + wS1 ℓ) * G ≤
      (1 + 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 2))) * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) :=
    mul_le_mul (by linarith) hGle hG0 (by linarith)
  linarith

/-- Tuples `(A, u)` with `A ⊆ oddAuxPrimes`, `u` odd, `(∏ A) * u ≤ M`. -/
def pair1 (M : ℕ) : Finset (Finset ℕ × ℕ) :=
  (oddAuxPrimes.powerset ×ˢ range (M + 1)).filter
    (fun t => Odd t.2 ∧ (∏ p ∈ t.1, p) * t.2 ≤ M)

def nP1 (t : Finset ℕ × ℕ) : ℕ := (∏ p ∈ t.1, p) * t.2

noncomputable def FP1 (t : Finset ℕ × ℕ) : ℝ :=
  (∏ ℓ ∈ t.1, auxW ℓ) * (1 / (t.2 : ℝ))

noncomputable def enc1 (R : Finset ℕ) (t : Finset ℕ × ℕ) : (ℓ : ℕ) → ℓ ∈ R → ℕ × ℕ :=
  fun ℓ _ => (if ℓ ∈ t.1 then 1 else 0, t.2.factorization ℓ)

theorem pair1_facts {M : ℕ} {t : Finset ℕ × ℕ} (ht : t ∈ pair1 M) :
    t.1 ⊆ oddAuxPrimes ∧ Odd t.2 ∧ nP1 t ≤ M ∧ nP1 t ≠ 0 ∧ Odd (nP1 t) := by
  simp only [pair1, mem_filter, mem_product, mem_powerset] at ht
  obtain ⟨⟨hA, _⟩, hu, hle⟩ := ht
  have hprod_odd : Odd (∏ p ∈ t.1, p) := by
    refine Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one ?_
    intro p hp
    exact oddAuxPrimes_odd p (hA hp)
  have hodd : Odd (nP1 t) := hprod_odd.mul hu
  have hne : nP1 t ≠ 0 := by rintro h; rw [h] at hodd; exact Nat.not_odd_zero hodd
  exact ⟨hA, hu, hle, hne, hodd⟩

theorem primeFactors_nP1 {M : ℕ} {t : Finset ℕ × ℕ} (ht : t ∈ pair1 M) :
    (nP1 t).primeFactors = t.1 ∪ t.2.primeFactors := by
  obtain ⟨hA, _, _, hn, _⟩ := pair1_facts ht
  unfold nP1 at hn ⊢
  rw [Nat.primeFactors_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn),
    Nat.primeFactors_prod (fun p hp => oddAuxPrimes_prime p (hA hp))]

theorem fibre1_le (M r : ℕ) :
    ∑ t ∈ (pair1 M).filter (fun t => rad (nP1 t) = r), FP1 t ≤ ∏ ℓ ∈ r.primeFactors, gStar1 ℓ := by
  classical
  set R := r.primeFactors with hRdef
  set fib := (pair1 M).filter (fun t => rad (nP1 t) = r) with hfib
  by_cases hfib_empty : fib = ∅
  · rw [hfib_empty, sum_empty]
    exact prod_nonneg fun ℓ hℓ => gStar1_nonneg ℓ (Nat.prime_of_mem_primeFactors (hRdef ▸ hℓ))
  obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr hfib_empty
  have h2notR : 2 ∉ R := by
    intro h2
    have h2p := (mem_filter.mp ht0).2
    have hodd0 := (pair1_facts (mem_filter.mp ht0).1).2.2.2.2
    have h2mem : 2 ∈ (nP1 t0).primeFactors := by
      rw [hRdef, ← h2p, rad, Nat.primeFactors_prod_primeFactors] at h2
      exact h2
    have h2dvd := Nat.dvd_of_mem_primeFactors h2mem
    exact (Nat.not_even_iff_odd.mpr hodd0) (even_iff_two_dvd.mpr h2dvd)
  have hfR : ∀ t ∈ fib, t ∈ pair1 M ∧ t.1 ∪ t.2.primeFactors = R := by
    intro t ht
    rw [hfib, mem_filter] at ht
    refine ⟨ht.1, ?_⟩
    rw [← primeFactors_nP1 ht.1, hRdef, ← ht.2]
    unfold rad
    rw [Nat.primeFactors_prod_primeFactors]
  set G : ((ℓ : ℕ) → ℓ ∈ R → ℕ × ℕ) → ℝ :=
    fun x => ∏ y ∈ R.attach, locW1 y.1 (x y.1 y.2) with hGdef
  have hFG : ∀ t ∈ fib, FP1 t = G (enc1 R t) := by
    intro t ht
    obtain ⟨hp1, hR⟩ := hfR t ht
    obtain ⟨hA, hu, _, _, _⟩ := pair1_facts hp1
    have hu0 : t.2 ≠ 0 := by rintro h; rw [h] at hu; exact Nat.not_odd_zero hu
    have hAR : t.1 ⊆ R := by rw [← hR]; intro x hx; simp [hx]
    have huR : t.2.primeFactors ⊆ R := by rw [← hR]; intro x hx; simp [hx]
    rw [hGdef]
    simp only [enc1]
    rw [prod_attach R (fun ℓ => locW1 ℓ (if ℓ ∈ t.1 then 1 else 0, t.2.factorization ℓ))]
    have hloc : ∀ ℓ ∈ R, locW1 ℓ (if ℓ ∈ t.1 then 1 else 0, t.2.factorization ℓ) =
        (if ℓ ∈ t.1 then auxW ℓ else 1) * (1 / (ℓ : ℝ)) ^ t.2.factorization ℓ := by
      intro ℓ _
      unfold locW1
      by_cases h : ℓ ∈ t.1
      · simp [h, wS1, hA h]
      · simp [h]
    rw [prod_congr rfl hloc, prod_mul_distrib, prod_ite_mem, inter_eq_right.mpr hAR,
      prod_inv_pow_factorization_of_subset hu0 huR]
    rfl
  have hinj : Set.InjOn (enc1 R) (fib : Set (Finset ℕ × ℕ)) := by
    intro t ht t' ht' heq
    obtain ⟨hp1, hR⟩ := hfR t ht
    obtain ⟨hp1', hR'⟩ := hfR t' ht'
    obtain ⟨_, hu, _, _, _⟩ := pair1_facts hp1
    obtain ⟨_, hu', _, _, _⟩ := pair1_facts hp1'
    have hloc : ∀ ℓ (h : ℓ ∈ R), enc1 R t ℓ h = enc1 R t' ℓ h := fun ℓ h =>
      congr_fun (congr_fun heq ℓ) h
    simp only [enc1, Prod.mk.injEq] at hloc
    have hu0 : t.2 ≠ 0 := by rintro h; rw [h] at hu; exact Nat.not_odd_zero hu
    have hu0' : t'.2 ≠ 0 := by rintro h; rw [h] at hu'; exact Nat.not_odd_zero hu'
    have memR : ∀ ℓ, (ℓ ∈ t.1 ∨ ℓ ∈ t.2.primeFactors) → ℓ ∈ R := fun ℓ h => by
      rw [← hR]; simp only [mem_union]; exact h
    have memR' : ∀ ℓ, (ℓ ∈ t'.1 ∨ ℓ ∈ t'.2.primeFactors) → ℓ ∈ R := fun ℓ h => by
      rw [← hR']; simp only [mem_union]; exact h
    have hA : t.1 = t'.1 := by
      ext ℓ
      constructor
      · intro h
        have hℓ := memR ℓ (Or.inl h)
        have h1 := (hloc ℓ hℓ).1
        simp only [h, ↓reduceIte] at h1
        by_contra h'
        simp only [h', ↓reduceIte] at h1
        exact one_ne_zero h1
      · intro h
        have hℓ := memR' ℓ (Or.inl h)
        have h1 := (hloc ℓ hℓ).1
        simp only [h, ↓reduceIte] at h1
        by_contra h'
        simp only [h', ↓reduceIte] at h1
        exact zero_ne_one h1
    have hu_eq : t.2 = t'.2 := by
      refine Nat.eq_of_factorization_eq hu0 hu0' fun p => ?_
      by_cases hp : p ∈ R
      · exact (hloc p hp).2
      · have h1 : p ∉ t.2.factorization.support := by
          rw [Nat.support_factorization]; exact fun h => hp (memR p (Or.inr h))
        have h2 : p ∉ t'.2.factorization.support := by
          rw [Nat.support_factorization]; exact fun h => hp (memR' p (Or.inr h))
        rw [Finsupp.notMem_support_iff.mp h1, Finsupp.notMem_support_iff.mp h2]
    exact Prod.ext hA hu_eq
  have hmaps : fib.image (enc1 R) ⊆ R.pi (fun _ => locC1 M) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨hp1, hR⟩ := hfR t ht
    obtain ⟨_, hu, hle, hn, _⟩ := pair1_facts hp1
    have hu0 : t.2 ≠ 0 := by rintro h; rw [h] at hu; exact Nat.not_odd_zero hu
    have hun : t.2 ≤ M := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ⟨∏ p ∈ t.1, p, by unfold nP1; ring⟩) hle
    rw [mem_pi]
    intro ℓ hℓ
    have hℓ' := hℓ
    rw [← hR] at hℓ'
    simp only [mem_union] at hℓ'
    have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors (hRdef ▸ hℓ)
    simp only [enc1, locC1, locBox1, mem_erase, mem_product, mem_range, ne_eq, Prod.mk.injEq]
    refine ⟨?_, by split_ifs <;> omega, by have := Nat.factorization_lt ℓ hu0; omega⟩
    rintro ⟨h1, h2⟩
    rcases hℓ' with h | h
    · simp only [h, ↓reduceIte] at h1; exact one_ne_zero h1
    · have := hℓp.factorization_pos_of_dvd hu0 (Nat.dvd_of_mem_primeFactors h); omega
  calc ∑ t ∈ fib, FP1 t = ∑ t ∈ fib, G (enc1 R t) := sum_congr rfl hFG
    _ = ∑ x ∈ fib.image (enc1 R), G x := (sum_image hinj).symm
    _ ≤ ∑ x ∈ R.pi (fun _ => locC1 M), G x :=
        sum_le_sum_of_subset_of_nonneg hmaps (fun x _ _ =>
          prod_nonneg (fun y _ => locW1_nonneg _ _))
    _ = ∏ ℓ ∈ R, ∑ x ∈ locC1 M, locW1 ℓ x := (prod_sum R (fun _ => locC1 M) locW1).symm
    _ ≤ ∏ ℓ ∈ R, gStar1 ℓ := prod_le_prod₀ (fun ℓ _ => sum_nonneg (fun x _ => locW1_nonneg ℓ x))
        (fun ℓ hℓ => sum_locC1_le M ℓ (Nat.prime_of_mem_primeFactors (hRdef ▸ hℓ))
          (fun h2 => h2notR (h2 ▸ hℓ)))

theorem sum_pair1_le (M : ℕ) :
    ∑ t ∈ pair1 M, FP1 t ≤
      ∑ r ∈ (Icc 1 M).filter Squarefree, ∏ ℓ ∈ r.primeFactors, gStar1 ℓ := by
  classical
  have hmaps : ∀ t ∈ pair1 M, rad (nP1 t) ∈ (Icc 1 M).filter Squarefree := by
    intro t ht
    obtain ⟨_, _, hle, hn, _⟩ := pair1_facts ht
    rw [mem_filter, mem_Icc]
    have hpos : 0 < rad (nP1 t) := prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    refine ⟨⟨hpos, le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      (Nat.prod_primeFactors_dvd _)) hle⟩, Nat.squarefree_prod_primeFactors _⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  exact sum_le_sum fun r _ => fibre1_le M r

/-- 1D auxiliary sum `∑_{s ∣ 3·5·…·23} w(s) ∑_{su ≤ Q, u odd} 1/u`. -/
noncomputable def auxSum1 (Q : ℝ) : ℝ :=
  ∑ A ∈ oddAuxPrimes.powerset, (∏ ℓ ∈ A, auxW ℓ) * oddHarm (Q / ∏ ℓ ∈ A, (ℓ : ℝ))

theorem oddHarm_div_nat (Q : ℝ) (s : ℕ) (hs : 1 ≤ s) :
    oddHarm (Q / s) = ∑ u ∈ range (⌊Q⌋₊ + 1),
      if Odd u ∧ s * u ≤ ⌊Q⌋₊ then 1 / (u : ℝ) else 0 := by
  classical
  set M := ⌊Q⌋₊ with hM
  unfold oddHarm oddUpTo
  rw [Nat.floor_div_natCast, ← hM, sum_filter]
  have hsub : range (M / s + 1) ⊆ range (M + 1) := by
    intro u hu
    simp only [mem_range] at hu ⊢
    exact lt_of_lt_of_le hu (Nat.succ_le_succ (Nat.div_le_self _ _))
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun u hu => ?_
    simp only [mem_range] at hu
    by_cases hodd : Odd u
    · have hle : s * u ≤ M := by
        have h1 : u ≤ M / s := by omega
        have := (Nat.le_div_iff_mul_le (by omega : 0 < s)).mp h1
        linarith
      simp [hodd, hle]
    · simp [hodd]
  · intro u hu hu'
    simp only [mem_range] at hu hu'
    have hgt : M / s < u := by omega
    have hnot : ¬ (Odd u ∧ s * u ≤ M) := by
      rintro ⟨_, hle⟩
      have : u ≤ M / s := (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr (by linarith)
      omega
    simp [hnot]

theorem auxSum1_eq_sum_pair1 (Q : ℝ) : auxSum1 Q = ∑ t ∈ pair1 ⌊Q⌋₊, FP1 t := by
  classical
  unfold auxSum1 pair1
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun A hA => ?_
  have hA' : A ⊆ oddAuxPrimes := mem_powerset.mp hA
  have hs : 1 ≤ ∏ p ∈ A, p := Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr
    fun p hp => (oddAuxPrimes_prime p (hA' hp)).ne_zero)
  have hcast : (∏ ℓ ∈ A, (ℓ : ℝ)) = ((∏ ℓ ∈ A, ℓ : ℕ) : ℝ) := by push_cast; rfl
  rw [hcast, oddHarm_div_nat Q _ hs, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  unfold FP1
  split_ifs <;> simp

theorem auxSum1_le_Gstar1 (Q : ℝ) : auxSum1 Q ≤ Gstar1 Q := by
  rw [auxSum1_eq_sum_pair1]
  exact sum_pair1_le _

/-- **(ae:oned)** (paper §4.1, line 141):
when `Z ≥ ∏_{ℓ ∈ {3,…,23}} ℓ = 111546435`,
`G_{*,1}(Z) ≥ 1.5 * ((log Z - 0.5) / 2 + 0.45)`. -/
theorem Gstar1_ge {Z : ℝ} (hZ : (111546435 : ℝ) ≤ Z) :
    (15 / 10 : ℝ) * ((Real.log Z - 1 / 2) / 2 + 45 / 100) ≤ Gstar1 Z := by
  have hprod_eq : (∏ ℓ ∈ oddAuxPrimes, ℓ : ℕ) = 111546435 := by
    unfold oddAuxPrimes; decide
  have hZpos : 0 < Z := by linarith
  have hlogZ : (1 / 2 : ℝ) < Real.log Z := by
    rw [← Real.exp_lt_exp, Real.exp_log hZpos]
    have h1 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h2 := Real.add_one_le_exp (-(1 / 2 : ℝ))
      rw [Real.exp_neg] at h2
      have hexp : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      rw [inv_eq_one_div, le_div_iff₀ hexp] at h2
      linarith
    linarith
  have hpt : ∀ A ∈ oddAuxPrimes.powerset,
      (∏ ℓ ∈ A, auxW ℓ) * ((Real.log Z - Real.log (∏ ℓ ∈ A, (ℓ : ℝ))) / 2 + 45 / 100) ≤
        (∏ ℓ ∈ A, auxW ℓ) * oddHarm (Z / ∏ ℓ ∈ A, (ℓ : ℝ)) := by
    intro A hA
    have hA' : A ⊆ oddAuxPrimes := mem_powerset.mp hA
    have hw : 0 ≤ ∏ ℓ ∈ A, auxW ℓ :=
      prod_nonneg fun p hp => auxW_nonneg p (oddAuxPrimes_prime p (hA' hp)).two_le
    have hs_pos : 0 < ∏ ℓ ∈ A, (ℓ : ℝ) :=
      prod_pos fun p hp => by exact_mod_cast (oddAuxPrimes_prime p (hA' hp)).pos
    have hs_le : (∏ ℓ ∈ A, (ℓ : ℝ)) ≤ 111546435 := by
      have hnat : (∏ ℓ ∈ A, ℓ : ℕ) ≤ ∏ ℓ ∈ oddAuxPrimes, ℓ := by
        refine Nat.le_of_dvd ?_ (prod_dvd_prod_of_subset A oddAuxPrimes id hA')
        rw [hprod_eq]; decide
      rw [hprod_eq] at hnat
      rw [← Nat.cast_prod]
      exact_mod_cast hnat
    have hdiv1 : 1 ≤ Z / ∏ ℓ ∈ A, (ℓ : ℝ) := by
      rw [one_le_div hs_pos]; linarith
    have h1 := oddHarm_ge hdiv1
    rw [Real.log_div hZpos.ne' hs_pos.ne'] at h1
    exact mul_le_mul_of_nonneg_left h1 hw
  have hsum : ∑ A ∈ oddAuxPrimes.powerset,
        (∏ ℓ ∈ A, auxW ℓ) * ((Real.log Z - Real.log (∏ ℓ ∈ A, (ℓ : ℝ))) / 2 + 45 / 100) ≤
      auxSum1 Z := sum_le_sum hpt
  have hident : ∑ A ∈ oddAuxPrimes.powerset,
        (∏ ℓ ∈ A, auxW ℓ) * ((Real.log Z - Real.log (∏ ℓ ∈ A, (ℓ : ℝ))) / 2 + 45 / 100) =
      auxMass oddAuxPrimes * (Real.log Z / 2 + 45 / 100) - auxLogMass oddAuxPrimes / 2 := by
    unfold auxMass auxLogMass
    rw [sum_mul, sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun A _ => ?_
    ring
  rw [hident] at hsum
  have hM := oddAuxMass_gt
  have hL := oddAuxLogMass_le
  have hlin : (15 / 10 : ℝ) * ((Real.log Z - 1 / 2) / 2 + 45 / 100) ≤
      auxMass oddAuxPrimes * (Real.log Z / 2 + 45 / 100) - auxLogMass oddAuxPrimes / 2 := by
    have hpos : 0 < (Real.log Z - 1 / 2) / 2 + 45 / 100 := by linarith
    nlinarith only [hM, hL, hpos]
  exact hlin.trans (hsum.trans (auxSum1_le_Gstar1 Z))

/-! ### Bridge to `GoldbachBelowTwo.Sieve.selbergJ` -/

/-- The odd primes `ℓ ≤ Z` not dividing `N`. -/
noncomputable def sievePrimes1 (N : ℕ) (Z : ℝ) : Finset ℕ :=
  (Icc 3 ⌊Z⌋₊).filter (fun ℓ => ℓ.Prime ∧ ¬ ℓ ∣ N)

/-- Prime-input Selberg density `g(ℓ) = 1 / (ℓ - 1)`. -/
noncomputable def gPrime1 (ℓ : ℕ) : ℝ := 1 / ((ℓ : ℝ) - 1)

theorem sievePrimes1_prime (N : ℕ) (Z : ℝ) : ∀ p ∈ sievePrimes1 N Z, p.Prime := by
  intro p hp
  exact (mem_filter.mp hp).2.1

theorem gPrime1_bounds (N : ℕ) (Z : ℝ) :
    ∀ p ∈ sievePrimes1 N Z, 0 < gPrime1 p ∧ gPrime1 p < 1 := by
  intro p hp
  have h3 : 3 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast h3
  unfold gPrime1
  refine ⟨div_pos zero_lt_one (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

theorem selbergH_gPrime1_eq (N : ℕ) (Z : ℝ) {d : ℕ}
    (hd : d.primeFactors ⊆ sievePrimes1 N Z) :
    Sieve.selbergH gPrime1 d = ∏ ℓ ∈ d.primeFactors, gN1 N ℓ := by
  unfold Sieve.selbergH
  refine prod_congr rfl fun ℓ hℓ => ?_
  have hmem := hd hℓ
  have h3 : 3 ≤ ℓ := (mem_Icc.mp (mem_filter.mp hmem).1).1
  have hndvd : ¬ ℓ ∣ N := (mem_filter.mp hmem).2.2
  have hℓ3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast h3
  unfold gPrime1 gN1
  have hcond : ¬ (ℓ = 2 ∨ ℓ ∣ N) := by rintro (rfl | h); omega; exact hndvd h
  simp only [hcond, ↓reduceIte]
  have h1 : (ℓ : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (ℓ : ℝ) - 2 ≠ 0 := by linarith
  grind

theorem mem_D_xi_sievePrimes1_iff (N : ℕ) (Z : ℝ) (d : ℕ) :
    d ∈ Sieve.D_xi (sievePrimes1 N Z) ⌊Z⌋₊ ↔
      d ∈ (Icc 1 ⌊Z⌋₊).filter Squarefree ∧ d.primeFactors ⊆ sievePrimes1 N Z := by
  have hP := sievePrimes1_prime N Z
  constructor
  · intro hd
    have hpos := Sieve.pos_of_mem_D_xi hP hd
    have hsq := Sieve.squarefree_of_mem_D_xi hP hd
    have hle := ((Sieve.mem_D_xi_iff _ _ _).mp hd).2
    have hsub := Sieve.primeFactors_subset_of_mem_D_xi hP hd
    exact ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos, hle⟩, hsq⟩, hsub⟩
  · rintro ⟨hd, hsub⟩
    rw [mem_filter, mem_Icc] at hd
    rw [Sieve.mem_D_xi_iff]
    exact ⟨⟨d.primeFactors, hsub, Nat.prod_primeFactors_of_squarefree hd.2⟩, hd.1.2⟩

/-- `selbergJ gPrime1 (sievePrimes1 N Z) ⌊Z⌋₊ = GN1 N Z`. -/
theorem selbergJ_eq_GN1 (N : ℕ) (Z : ℝ) :
    Sieve.selbergJ gPrime1 (sievePrimes1 N Z) ⌊Z⌋₊ = GN1 N Z := by
  unfold Sieve.selbergJ GN1 sqfreeSum
  have hsub : Sieve.D_xi (sievePrimes1 N Z) ⌊Z⌋₊ ⊆ (Icc 1 ⌊Z⌋₊).filter Squarefree := by
    intro d hd
    exact ((mem_D_xi_sievePrimes1_iff N Z d).mp hd).1
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun d hd => ?_
    exact selbergH_gPrime1_eq N Z ((mem_D_xi_sievePrimes1_iff N Z d).mp hd).2
  · intro d hd hdnot
    have hnot_sub : ¬ d.primeFactors ⊆ sievePrimes1 N Z := fun h =>
      hdnot ((mem_D_xi_sievePrimes1_iff N Z d).mpr ⟨hd, h⟩)
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨ℓ, hℓd, hℓnot⟩ := hnot_sub
    have hℓp : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓd
    have hd_le : d ≤ ⌊Z⌋₊ := (mem_Icc.mp (mem_filter.mp hd).1).2
    have hd_pos : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hℓle : ℓ ≤ ⌊Z⌋₊ := le_trans (Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_primeFactors hℓd)) hd_le
    have hzero : gN1 N ℓ = 0 := by
      unfold gN1
      have hcond : ℓ = 2 ∨ ℓ ∣ N := by
        by_contra h
        push Not at h
        have h3 : 3 ≤ ℓ := by have := hℓp.two_le; omega
        exact hℓnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨h3, hℓle⟩, hℓp, h.2⟩)
      simp [hcond]
    exact Finset.prod_eq_zero hℓd hzero

private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Nat.totient (∏ ℓ ∈ S, ℓ) = ∏ ℓ ∈ S, (ℓ - 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ ℓ ∈ s, ℓ) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs q hq)).mpr (fun h => hps (h ▸ hq))
    rw [prod_insert hps, prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp, ih hs]

/-- On squarefree numbers `m`, `gProd gPrime1 m = 1 / φ(m)`. -/
theorem gProd_gPrime1_eq_inv_totient {m : ℕ} (hm : Squarefree m) :
    Sieve.gProd gPrime1 m = 1 / (Nat.totient m : ℝ) := by
  have hphi : (Nat.totient m : ℝ) = ∏ ℓ ∈ m.primeFactors, ((ℓ : ℝ) - 1) := by
    have hnat : Nat.totient m = ∏ ℓ ∈ m.primeFactors, (ℓ - 1) := by
      have h1 : m = ∏ ℓ ∈ m.primeFactors, ℓ := (Nat.prod_primeFactors_of_squarefree hm).symm
      conv_lhs => rw [h1]
      exact totient_prod_primes m.primeFactors (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ)
    rw [hnat, Nat.cast_prod]
    refine prod_congr rfl fun ℓ hℓ => ?_
    have h1 : 1 ≤ ℓ := (Nat.prime_of_mem_primeFactors hℓ).one_lt.le
    rw [Nat.cast_sub h1, Nat.cast_one]
  rw [hphi]
  unfold Sieve.gProd gPrime1
  rw [Finset.prod_div_distrib, Finset.prod_const_one]

end GoldbachBelowTwo.AllEvenExcl
