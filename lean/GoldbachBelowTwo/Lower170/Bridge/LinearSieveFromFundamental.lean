import GoldbachBelowTwo.Lower170.Bridge.DimOneMertens
import GoldbachBelowTwo.Lower170.Bridge.RiLamWeights

/-!
# `LinearSieveLower` / `LinearSieveUpper` from the proved linear sieve

With `f = buchstabf cBuchstab`, `F = buchstabF cBuchstab`, error `25000 ε` (`0 < ε ≤ 1/1000`),
any `D₀`, and dimension constant `0 ≤ K ≤ ε · log 2` (so that `DimOne g P K` implies
`AllLevelsMertensCond g P (1 + ε)`), the hypotheses are discharged by `linear_sieve_lower/upper`
with the Rosser–Iwaniec weights `riLam ∅ P (DMinus D)` / `riLam ∅ P (DPlus D)`.
For the lower bound with `D < z²` one has `s < 2`, `f(s) = 0`, and the zero weights work.
-/

namespace GoldbachBelowTwo.Lower170.Bridge

open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear GoldbachBelowTwo.Lower170 Finset

/-- Admissible lower weights: the Rosser–Iwaniec `λ⁻` of level `D`, or `0`. -/
def WFLowerRI (P : Finset ℕ) (D : ℝ) (lam : ℕ → ℝ) : Prop :=
  lam = riLam ∅ P (DMinus D) ∨ lam = 0

/-- Admissible upper weights: the Rosser–Iwaniec `λ⁺` of level `D`. -/
def WFUpperRI (P : Finset ℕ) (D : ℝ) (lam : ℕ → ℝ) : Prop :=
  lam = riLam ∅ P (DPlus D)

theorem LinearSieveLower.mono {WF WF' : Finset ℕ → ℝ → (ℕ → ℝ) → Prop} {f : ℝ → ℝ}
    {ε K D₀ : ℝ} (h : LinearSieveLower WF f ε K D₀) (hW : ∀ P D lam, WF P D lam → WF' P D lam) :
    LinearSieveLower WF' f ε K D₀ := by
  intro P g D z hd hPz hz hzD hD₀
  obtain ⟨lam, h1, h2, h3⟩ := h P g D z hd hPz hz hzD hD₀
  exact ⟨lam, h1, hW _ _ _ h2, h3⟩

theorem LinearSieveUpper.mono {WF WF' : Finset ℕ → ℝ → (ℕ → ℝ) → Prop} {F : ℝ → ℝ}
    {ε K D₀ : ℝ} (h : LinearSieveUpper WF F ε K D₀) (hW : ∀ P D lam, WF P D lam → WF' P D lam) :
    LinearSieveUpper WF' F ε K D₀ := by
  intro P g D z hd hPz hz hzD hD₀
  obtain ⟨lam, h1, h2, h3⟩ := h P g D z hd hPz hz hzD hD₀
  exact ⟨lam, h1, hW _ _ _ h2, h3⟩

theorem lowerWeights_zero (P : Finset ℕ) (D : ℝ) : LowerWeights P D 0 where
  bound d := by simp
  level d _ h := absurd rfl h
  lower n := by
    have : wSum P 0 n = 0 := by simp [wSum]
    rw [this]; unfold siftInd; split_ifs <;> norm_num

theorem eulerProd_nonneg_of_dimOne {g : ℕ → ℝ} {P : Finset ℕ} {K : ℝ} (hd : DimOne g P K) :
    0 ≤ eulerProd g P :=
  Finset.prod_nonneg fun p hp => by linarith [(hd.1 p hp).2.2]

/-- **`LinearSieveLower` discharged** (weights `λ⁻ = riLam ∅ P (DMinus D)` or `0`). -/
theorem linearSieveLower_of_fundamental {ε K D₀ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000)
    (hK0 : 0 ≤ K) (hK : K ≤ ε * Real.log 2) :
    LinearSieveLower WFLowerRI (buchstabf cBuchstab) (25000 * ε) K D₀ := by
  intro P g D z hd hPz hz hzD _
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (hd.1 p hp).1
  have hD1 : 1 < D := by linarith
  by_cases hz2 : z ^ 2 ≤ D
  · refine ⟨riLam ∅ P (DMinus D),
      lowerWeights_riLam hP hD1 (fun p hp => lt_of_lt_of_le (hPz p hp) hzD), Or.inl rfl, ?_⟩
    have h := linear_sieve_lower (Q := ∅) (P' := P) (primeSplit_empty hP) g (gMul g)
      (∏ p ∈ P, p + 1) (by linarith) hz2 hε0 hε hPz
      (fun p hp => ⟨(hd.1 p hp).2.1, (hd.1 p hp).2.2.le⟩) (by simp)
      (allLevelsMertensCond_of_dimOne hd hK0 hK) (riLam_empty_hX hP) (gMul_prod g)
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
    have := eulerProd_nonneg_of_dimOne hd
    nlinarith

/-- **`LinearSieveUpper` discharged** (weights `λ⁺ = riLam ∅ P (DPlus D)`). -/
theorem linearSieveUpper_of_fundamental {ε K D₀ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000)
    (hK0 : 0 ≤ K) (hK : K ≤ ε * Real.log 2) :
    LinearSieveUpper WFUpperRI (buchstabF cBuchstab) (25000 * ε) K D₀ := by
  intro P g D z hd hPz hz hzD _
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (hd.1 p hp).1
  have hD1 : 1 < D := by linarith
  refine ⟨riLam ∅ P (DPlus D), upperWeights_riLam hP hD1, rfl, ?_⟩
  have h := linear_sieve_upper (Q := ∅) (P' := P) (primeSplit_empty hP) g (gMul g)
    (∏ p ∈ P, p + 1) (by linarith) hzD hε0 hε hPz
    (fun p hp => ⟨(hd.1 p hp).2.1, (hd.1 p hp).2.2.le⟩) (by simp)
    (allLevelsMertensCond_of_dimOne hd hK0 hK) (riLam_empty_hX hP) (gMul_prod g)
  rw [Finset.empty_union] at h
  rw [wDensity_riLam_eq hP]
  exact h

end GoldbachBelowTwo.Lower170.Bridge
