import GoldbachBelowTwo.Lower170.Bridge.RiLamWeights

/-!
# Presieved Rosser–Iwaniec weights `riLam Q P' Φ` on `P = Q ∪ P'`

For a split `P = Q ∪ P'` (`Q` presieved by full inclusion–exclusion, `P'` truncated at `D`):
* `upperWeights_riLam_split`: `riLam Q P' (DPlus D)` are `UpperWeights P (W·D)`,
  `W = ∏_{p ∈ Q} p`;
* `wDensity_upper_split`: with `AllLevelsMertensCond g P' (1+ε)` only on `P'`,
  `wDensity P g λ⁺ ≤ eulerProd g P · (F(log D/log z) + 25000 ε)`.
-/

namespace GoldbachBelowTwo.Lower170.Wire

open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Bridge Finset

variable {Q P' P : Finset ℕ}

theorem siftInd_eq_coprimeInd_split (hP : ∀ p ∈ P, p.Prime) (hQP : Q ∪ P' = P) (n : ℕ) :
    siftInd P n = coprimeInd Q P' (Nat.gcd n (∏ p ∈ P, p)) := by
  classical
  have h0 := prodP_ne_zero hP
  have hg0 : Nat.gcd n (∏ p ∈ P, p) ≠ 0 := Nat.gcd_ne_zero_right h0
  unfold siftInd coprimeInd
  have hiff : (∀ p ∈ P, ¬ p ∣ n) ↔ (Q ∪ P') ∩ (Nat.gcd n (∏ p ∈ P, p)).primeFactors = ∅ := by
    rw [hQP, Finset.eq_empty_iff_forall_notMem]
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

theorem prod_union_dvd (hQP : Q ∪ P' = P) {S T : Finset ℕ} (hS : S ⊆ Q) (hT : T ⊆ P') :
    (∏ p ∈ S ∪ T, p) ∣ ∏ p ∈ P, p :=
  Finset.prod_dvd_prod_of_subset _ _ _ (hQP ▸ Finset.union_subset_union hS hT)

theorem riLam_split_mem_divisors (hP : ∀ p ∈ P, p.Prime) (hQP : Q ∪ P' = P)
    {Φ : Finset ℕ → Prop} [DecidablePred Φ] {d : ℕ} (hd : riLam Q P' Φ d ≠ 0) :
    d ∈ (∏ p ∈ P, p).divisors := by
  obtain ⟨S, hS, T, hT, rfl⟩ := riLam_support hd
  exact Nat.mem_divisors.mpr ⟨prod_union_dvd hQP (Finset.mem_powerset.mp hS)
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1), prodP_ne_zero hP⟩

theorem upperWeights_riLam_split (h : PrimeSplit Q P') (hQP : Q ∪ P' = P) {D : ℝ} (hD : 1 < D) :
    UpperWeights P ((∏ p ∈ Q, (p : ℝ)) * D) (riLam Q P' (DPlus D)) where
  bound d := riLam_abs_le_one h d
  level d _ hd := by
    obtain ⟨S, hS, T, hT, he⟩ := riLam_support hd
    have hSQ := Finset.mem_powerset.mp hS
    have hTP := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have := riLam_upper_prod_lt (Q := Q) D hD hSQ (fun p hp => (h.primeQ p hp).one_le)
      (h.disj.mono hSQ hTP) (Finset.mem_filter.mp hT).2
    rw [he] at this
    exact this
  upper n := by
    have hP : ∀ p ∈ P, p.Prime := fun p hp => by
      rw [← hQP] at hp
      rcases Finset.mem_union.1 hp with h1 | h1
      · exact h.primeQ p h1
      · exact h.primeP p h1
    rw [wSum_eq_sum_divisors_gcd hP, siftInd_eq_coprimeInd_split hP hQP]
    exact riLam_upper_pointwise h D hD.le (Nat.gcd_ne_zero_right (prodP_ne_zero hP))

theorem wDensity_riLam_split (hP : ∀ p ∈ P, p.Prime) (hQP : Q ∪ P' = P) (g : ℕ → ℝ)
    {Φ : Finset ℕ → Prop} [DecidablePred Φ] :
    wDensity P g (riLam Q P' Φ) =
      ∑ d ∈ Finset.range (∏ p ∈ P, p + 1), riLam Q P' Φ d * gMul g d := by
  unfold wDensity
  refine Finset.sum_subset ?_ ?_
  · intro d hd
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.divisor_le hd))
  · intro d _ hd
    by_contra hne
    exact hd (riLam_split_mem_divisors hP hQP (left_ne_zero_of_mul hne))

/-- **Presieved linear upper sieve (density)**. -/
theorem wDensity_upper_split (h : PrimeSplit Q P') (hQP : Q ∪ P' = P) (g : ℕ → ℝ)
    {z D ε : ℝ} (hz : 1 < z) (hzD : z ≤ D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000)
    (hPz : ∀ p ∈ P', (p : ℝ) < z) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1)
    (hCond : AllLevelsMertensCond g P' (1 + ε)) :
    wDensity P g (riLam Q P' (DPlus D)) ≤
      eulerProd g P * (buchstabF cBuchstab (Real.log D / Real.log z) + 25000 * ε) := by
  have hP : ∀ p ∈ P, p.Prime := fun p hp => by
    rw [← hQP] at hp
    rcases Finset.mem_union.1 hp with h1 | h1
    · exact h.primeQ p h1
    · exact h.primeP p h1
  have hsub : ∀ p ∈ Q, p ∈ P := fun p hp => hQP ▸ Finset.mem_union_left _ hp
  have hsub' : ∀ p ∈ P', p ∈ P := fun p hp => hQP ▸ Finset.mem_union_right _ hp
  have hX : ∀ S ⊆ Q, ∀ T ⊆ P', DPlus D T → ∏ p ∈ S ∪ T, p < ∏ p ∈ P, p + 1 :=
    fun S hS T hT _ => Nat.lt_succ_of_le (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (prodP_ne_zero hP)) (prod_union_dvd hQP hS hT))
  have hmain := linear_sieve_upper h g (gMul g) (∏ p ∈ P, p + 1) hz hzD hε0 hε hPz
    (fun p hp => hg p (hsub' p hp)) (fun p hp => (hg p (hsub p hp)).2) hCond hX (gMul_prod g)
  rw [hQP] at hmain
  rw [wDensity_riLam_split hP hQP]
  exact hmain

/-- The split of `P` at `w₀`. -/
theorem primeSplit_filter (hP : ∀ p ∈ P, p.Prime) (w₀ : ℕ) :
    PrimeSplit (P.filter (fun p => p < w₀)) (P.filter (fun p => ¬ p < w₀)) :=
  ⟨fun p hp => hP p (Finset.mem_filter.1 hp).1, fun p hp => hP p (Finset.mem_filter.1 hp).1,
    Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1⟩

theorem filter_union_split (w₀ : ℕ) :
    P.filter (fun p => p < w₀) ∪ P.filter (fun p => ¬ p < w₀) = P :=
  Finset.filter_union_filter_not_eq _ _

end GoldbachBelowTwo.Lower170.Wire
