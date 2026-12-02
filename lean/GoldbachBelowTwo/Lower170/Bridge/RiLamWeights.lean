import GoldbachBelowTwo.Lower170.LinearSieveHyp
import GoldbachBelowTwo.Sieve.Linear.Fundamental

/-!
# The Rosser–Iwaniec weights `riLam ∅ P Φ` as `LowerWeights` / `UpperWeights`

The divisor sum `wSum P lam n` (over `d ∣ ∏P`, `d ∣ n`) equals the full divisor sum of
`gcd(n, ∏P)`, and the density `wDensity` equals the `range X` sum of `linear_sieve_*`.
-/

namespace GoldbachBelowTwo.Lower170.Bridge

open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170 Finset

variable {P : Finset ℕ}

theorem prodP_ne_zero (hP : ∀ p ∈ P, p.Prime) : ∏ p ∈ P, p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => (hP p hp).ne_zero

theorem primeSplit_empty (hP : ∀ p ∈ P, p.Prime) : PrimeSplit ∅ P :=
  ⟨by simp, hP, Finset.disjoint_empty_left _⟩

/-- `wSum` is the full divisor sum over `gcd(n, ∏P)`. -/
theorem wSum_eq_sum_divisors_gcd (hP : ∀ p ∈ P, p.Prime) (lam : ℕ → ℝ) (n : ℕ) :
    wSum P lam n = ∑ d ∈ (Nat.gcd n (∏ p ∈ P, p)).divisors, lam d := by
  unfold wSum
  congr 1
  have h0 := prodP_ne_zero hP
  have hg0 : Nat.gcd n (∏ p ∈ P, p) ≠ 0 := Nat.gcd_ne_zero_right h0
  ext d
  simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
  tauto

theorem siftInd_eq_coprimeInd (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    siftInd P n = coprimeInd ∅ P (Nat.gcd n (∏ p ∈ P, p)) := by
  classical
  have h0 := prodP_ne_zero hP
  have hg0 : Nat.gcd n (∏ p ∈ P, p) ≠ 0 := Nat.gcd_ne_zero_right h0
  unfold siftInd coprimeInd
  have hiff : (∀ p ∈ P, ¬ p ∣ n) ↔ (∅ ∪ P) ∩ (Nat.gcd n (∏ p ∈ P, p)).primeFactors = ∅ := by
    rw [Finset.empty_union, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h p hp
      rw [Finset.mem_inter, Nat.mem_primeFactors] at hp
      exact h p hp.1 (Nat.dvd_trans hp.2.2.1 (Nat.gcd_dvd_left _ _))
    · intro h p hp hpn
      apply h p
      rw [Finset.mem_inter, Nat.mem_primeFactors]
      exact ⟨hp, hP p hp, Nat.dvd_gcd hpn (Finset.dvd_prod_of_mem _ hp), hg0⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

/-- Nonzero `riLam ∅ P Φ` weights live on divisors `∏T` (`T ⊆ P`, `Φ T`) of `∏P`. -/
theorem riLam_empty_support {Φ : Finset ℕ → Prop} [DecidablePred Φ] {d : ℕ}
    (hd : riLam ∅ P Φ d ≠ 0) : ∃ T ⊆ P, Φ T ∧ ∏ p ∈ T, p = d := by
  obtain ⟨S, hS, T, hT, he⟩ := riLam_support hd
  have hS0 : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp hS)
  subst hS0
  rw [Finset.empty_union] at he
  exact ⟨T, Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2, he⟩

theorem riLam_empty_mem_divisors (hP : ∀ p ∈ P, p.Prime) {Φ : Finset ℕ → Prop}
    [DecidablePred Φ] {d : ℕ} (hd : riLam ∅ P Φ d ≠ 0) : d ∈ (∏ p ∈ P, p).divisors := by
  obtain ⟨T, hT, _, rfl⟩ := riLam_empty_support hd
  exact Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_subset _ _ _ hT, prodP_ne_zero hP⟩

theorem lowerWeights_riLam (hP : ∀ p ∈ P, p.Prime) {D : ℝ} (hD : 1 < D)
    (hPD : ∀ p ∈ P, (p : ℝ) < D) : LowerWeights P D (riLam ∅ P (DMinus D)) where
  bound d := riLam_abs_le_one (primeSplit_empty hP) d
  level d _ hd := by
    obtain ⟨S, hS, T, hT, he⟩ := riLam_support hd
    have hS0 : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp hS)
    subst hS0
    have := riLam_lower_prod_lt (Q := ∅) (P' := P) D hD (Finset.Subset.refl _)
      (by simp) (Finset.disjoint_empty_left T)
      (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) hPD (Finset.mem_filter.mp hT).2
    rw [he] at this
    simpa using this
  lower n := by
    rw [wSum_eq_sum_divisors_gcd hP, siftInd_eq_coprimeInd hP]
    exact riLam_lower_pointwise (primeSplit_empty hP) D hD.le
      (Nat.gcd_ne_zero_right (prodP_ne_zero hP))

theorem upperWeights_riLam (hP : ∀ p ∈ P, p.Prime) {D : ℝ} (hD : 1 < D) :
    UpperWeights P D (riLam ∅ P (DPlus D)) where
  bound d := riLam_abs_le_one (primeSplit_empty hP) d
  level d _ hd := by
    obtain ⟨S, hS, T, hT, he⟩ := riLam_support hd
    have hS0 : S = ∅ := Finset.subset_empty.mp (Finset.mem_powerset.mp hS)
    subst hS0
    have := riLam_upper_prod_lt (Q := ∅) D hD (Finset.Subset.refl _)
      (by simp) (Finset.disjoint_empty_left T) (Finset.mem_filter.mp hT).2
    rw [he] at this
    simpa using this
  upper n := by
    rw [wSum_eq_sum_divisors_gcd hP, siftInd_eq_coprimeInd hP]
    exact riLam_upper_pointwise (primeSplit_empty hP) D hD.le
      (Nat.gcd_ne_zero_right (prodP_ne_zero hP))

/-- The `wDensity` of the `riLam` weights is the `range (∏P + 1)` sum of `linear_sieve_*`. -/
theorem wDensity_riLam_eq (hP : ∀ p ∈ P, p.Prime) (g : ℕ → ℝ) {Φ : Finset ℕ → Prop}
    [DecidablePred Φ] :
    wDensity P g (riLam ∅ P Φ) =
      ∑ d ∈ Finset.range (∏ p ∈ P, p + 1), riLam ∅ P Φ d * gMul g d := by
  unfold wDensity
  refine Finset.sum_subset ?_ ?_
  · intro d hd
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.divisor_le hd))
  · intro d _ hd
    by_contra hne
    exact hd (riLam_empty_mem_divisors hP (left_ne_zero_of_mul hne))

theorem riLam_empty_hX (hP : ∀ p ∈ P, p.Prime) {Φ : Finset ℕ → Prop} :
    ∀ S ⊆ (∅ : Finset ℕ), ∀ T ⊆ P, Φ T → ∏ p ∈ S ∪ T, p < ∏ p ∈ P, p + 1 := by
  intro S hS T hT _
  rw [Finset.subset_empty.mp hS, Finset.empty_union]
  exact Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero (prodP_ne_zero hP))
    (Finset.prod_dvd_prod_of_subset _ _ _ hT))

theorem gMul_prod (g : ℕ → ℝ) :
    ∀ R : Finset ℕ, (∀ p ∈ R, p.Prime) → gMul g (∏ p ∈ R, p) = ∏ p ∈ R, g p := by
  intro R hR
  unfold gMul
  rw [Nat.primeFactors_prod hR]

end GoldbachBelowTwo.Lower170.Bridge
