import GoldbachBelowTwo.Lower170.Bridge.LinearSieveFromFundamental

/-!
# Variant (b): the linear sieve hypotheses with the Mertens condition in place of `DimOne`

`LinearSieveLowerM` / `LinearSieveUpperM` replace `DimOne g P K` by
`(∀ p ∈ P, p.Prime ∧ 0 ≤ g p ∧ g p < 1) ∧ AllLevelsMertensCond g P (1 + ε)`; both are proved
outright from `linear_sieve_lower/upper` (no constraint linking a dimension constant to `ε`).
-/

namespace GoldbachBelowTwo.Lower170.Bridge

open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170 Finset

/-- Sifting density on primes, with the all-levels Mertens condition of constant `1 + ε`. -/
def MertensDim (g : ℕ → ℝ) (P : Finset ℕ) (ε : ℝ) : Prop :=
  (∀ p ∈ P, p.Prime ∧ 0 ≤ g p ∧ g p < 1) ∧ AllLevelsMertensCond g P (1 + ε)

def LinearSieveLowerM (WF : Finset ℕ → ℝ → (ℕ → ℝ) → Prop) (f : ℝ → ℝ) (err ε D₀ : ℝ) : Prop :=
  ∀ (P : Finset ℕ) (g : ℕ → ℝ) (D z : ℝ), MertensDim g P ε → (∀ p ∈ P, (p : ℝ) < z) →
    2 ≤ z → z ≤ D → D₀ ≤ D →
    ∃ lam : ℕ → ℝ, LowerWeights P D lam ∧ WF P D lam ∧
      eulerProd g P * (f (Real.log D / Real.log z) - err) ≤ wDensity P g lam

def LinearSieveUpperM (WF : Finset ℕ → ℝ → (ℕ → ℝ) → Prop) (F : ℝ → ℝ) (err ε D₀ : ℝ) : Prop :=
  ∀ (P : Finset ℕ) (g : ℕ → ℝ) (D z : ℝ), MertensDim g P ε → (∀ p ∈ P, (p : ℝ) < z) →
    2 ≤ z → z ≤ D → D₀ ≤ D →
    ∃ lam : ℕ → ℝ, UpperWeights P D lam ∧ WF P D lam ∧
      wDensity P g lam ≤ eulerProd g P * (F (Real.log D / Real.log z) + err)

theorem mertensDim_of_dimOne {g : ℕ → ℝ} {P : Finset ℕ} {K ε : ℝ} (hd : DimOne g P K)
    (hK0 : 0 ≤ K) (hK : K ≤ ε * Real.log 2) : MertensDim g P ε :=
  ⟨hd.1, allLevelsMertensCond_of_dimOne hd hK0 hK⟩

theorem LinearSieveLowerM.toLinearSieveLower {WF f err ε D₀ K}
    (h : LinearSieveLowerM WF f err ε D₀) (hK0 : 0 ≤ K) (hK : K ≤ ε * Real.log 2) :
    LinearSieveLower WF f err K D₀ := fun P g D z hd =>
  h P g D z (mertensDim_of_dimOne hd hK0 hK)

theorem LinearSieveUpperM.toLinearSieveUpper {WF F err ε D₀ K}
    (h : LinearSieveUpperM WF F err ε D₀) (hK0 : 0 ≤ K) (hK : K ≤ ε * Real.log 2) :
    LinearSieveUpper WF F err K D₀ := fun P g D z hd =>
  h P g D z (mertensDim_of_dimOne hd hK0 hK)

theorem linearSieveLowerM_of_fundamental {ε D₀ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) :
    LinearSieveLowerM WFLowerRI (buchstabf cBuchstab) (25000 * ε) ε D₀ := by
  intro P g D z hd hPz hz hzD _
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (hd.1 p hp).1
  have hD1 : 1 < D := by linarith
  by_cases hz2 : z ^ 2 ≤ D
  · refine ⟨riLam ∅ P (DMinus D),
      lowerWeights_riLam hP hD1 (fun p hp => lt_of_lt_of_le (hPz p hp) hzD), Or.inl rfl, ?_⟩
    have h := linear_sieve_lower (Q := ∅) (P' := P) (primeSplit_empty hP) g (gMul g)
      (∏ p ∈ P, p + 1) (by linarith) hz2 hε0 hε hPz
      (fun p hp => ⟨(hd.1 p hp).2.1, (hd.1 p hp).2.2.le⟩) (by simp)
      hd.2 (riLam_empty_hX hP) (gMul_prod g)
    rw [Finset.empty_union] at h
    rw [wDensity_riLam_eq hP]
    exact h
  · refine ⟨0, lowerWeights_zero P D, Or.inr rfl, ?_⟩
    have hw0 : wDensity P g 0 = 0 := by simp [wDensity]
    rw [hw0]
    have hlz : 0 < Real.log z := Real.log_pos (by linarith)
    have hlt : Real.log D < 2 * Real.log z := by
      have hl2 : Real.log (z ^ 2) = 2 * Real.log z := by rw [Real.log_pow]; norm_num
      rw [← hl2]
      exact Real.log_lt_log (by linarith) (lt_of_not_ge hz2)
    have hs : Real.log D / Real.log z ≤ 2 := by
      rw [div_le_iff₀ hlz]; linarith
    rw [buchstabf_le_two cBuchstab hs]
    have : 0 ≤ eulerProd g P := Finset.prod_nonneg fun p hp => by linarith [(hd.1 p hp).2.2]
    nlinarith

theorem linearSieveUpperM_of_fundamental {ε D₀ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) :
    LinearSieveUpperM WFUpperRI (buchstabF cBuchstab) (25000 * ε) ε D₀ := by
  intro P g D z hd hPz hz hzD _
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (hd.1 p hp).1
  have hD1 : 1 < D := by linarith
  refine ⟨riLam ∅ P (DPlus D), upperWeights_riLam hP hD1, rfl, ?_⟩
  have h := linear_sieve_upper (Q := ∅) (P' := P) (primeSplit_empty hP) g (gMul g)
    (∏ p ∈ P, p + 1) (by linarith) hzD hε0 hε hPz
    (fun p hp => ⟨(hd.1 p hp).2.1, (hd.1 p hp).2.2.le⟩) (by simp)
    hd.2 (riLam_empty_hX hP) (gMul_prod g)
  rw [Finset.empty_union] at h
  rw [wDensity_riLam_eq hP]
  exact h

end GoldbachBelowTwo.Lower170.Bridge
