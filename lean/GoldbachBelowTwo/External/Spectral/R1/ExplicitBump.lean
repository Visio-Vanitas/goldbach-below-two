import GoldbachBelowTwo.External.Spectral.KernelPremise

/-!
# R1, step 0: an explicit smooth majorant `ψ₀` (Mathlib `ContDiffBump`)

`ψ₀` is the `ContDiffBump` centred at `3/2` with `rIn = 1/2`, `rOut = 1`. Proved: all fields of
`Bump ψ₀` except the Gevrey derivative bound `‖ψ^{(j)}‖_∞ ≤ 4^j j!(j+1)!`, which is isolated as
the residual premise `BumpDerivBound ψ₀` (case `j = 0` proved). Mathlib's bump is built from
`Real.smoothTransition` (`exp(-1/x)`) and has no explicit derivative bounds; the paper's
majorant (convolution of boxes, `spectral.md`) is a different function.
-/

namespace GoldbachBelowTwo.Spectral.R1

open GoldbachBelowTwo.Spectral
open scoped ContDiff

/-- The bump data: centre `3/2`, `rIn = 1/2`, `rOut = 1`. -/
noncomputable def bump₀ : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The explicit majorant `ψ₀ : ℝ → ℝ`. -/
noncomputable def ψ₀ : ℝ → ℝ := fun x => bump₀ x

theorem ψ₀_smooth : ContDiff ℝ ∞ ψ₀ := bump₀.contDiff

theorem ψ₀_one_on (x : ℝ) (h1 : 1 ≤ x) (h2 : x ≤ 2) : ψ₀ x = 1 := by
  apply bump₀.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  change -(1 / 2 : ℝ) ≤ x - 3 / 2 ∧ x - 3 / 2 ≤ 1 / 2
  constructor <;> linarith

theorem ψ₀_supp (x : ℝ) (h : ψ₀ x ≠ 0) : 1 / 2 ≤ x ∧ x ≤ 5 / 2 := by
  have hx : x ∈ Function.support (bump₀ : ℝ → ℝ) := h
  rw [bump₀.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hx
  change -(1 : ℝ) < x - 3 / 2 ∧ x - 3 / 2 < 1 at hx
  constructor <;> linarith [hx.1, hx.2]

theorem ψ₀_nonneg (x : ℝ) : 0 ≤ ψ₀ x := bump₀.nonneg

theorem ψ₀_le_one (x : ℝ) : ψ₀ x ≤ 1 := bump₀.le_one

theorem ψ₀_hasCompactSupport : HasCompactSupport ψ₀ := bump₀.hasCompactSupport

/-- **Residual premise (Gevrey bound).** `|ψ₀^{(j)}(x)| ≤ 4^j j! (j+1)!`. -/
def BumpDerivBound (ψ : ℝ → ℝ) : Prop :=
  ∀ (j : ℕ) (x : ℝ),
    |iteratedDeriv j ψ x| ≤ 4 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ)

/-- The case `j = 0` of the Gevrey bound. -/
theorem ψ₀_derivBound_zero (x : ℝ) :
    |iteratedDeriv 0 ψ₀ x| ≤ 4 ^ 0 * ((0 : ℕ).factorial : ℝ) * ((0 + 1).factorial : ℝ) := by
  rw [iteratedDeriv_zero, abs_of_nonneg (ψ₀_nonneg x)]
  simpa using ψ₀_le_one x

/-- `ψ₀` is a `Bump` as soon as its derivative bound holds. -/
theorem bump_ψ₀ (h : BumpDerivBound ψ₀) : Bump ψ₀ :=
  ⟨ψ₀_smooth, ψ₀_one_on, ψ₀_supp, ψ₀_nonneg, ψ₀_le_one, h⟩

/-- Every `Bump` satisfies the Gevrey bound (projection), so `BumpDerivBound` is exactly the
missing field. -/
theorem Bump.derivBound {ψ : ℝ → ℝ} (h : Bump ψ) : BumpDerivBound ψ := h.deriv_bound

end GoldbachBelowTwo.Spectral.R1
