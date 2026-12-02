import Mathlib.Analysis.Complex.HasPrimitives

/-!
# A holomorphic logarithm of a nonvanishing holomorphic function on a disc

`exists_log_on_ball`: if `F` is holomorphic and nonvanishing on `ball c R`, there is `g`
holomorphic on the ball with `g c = log (F c)` and `F = exp ∘ g` on the ball
(primitive of `F'/F`, Mathlib's `DifferentiableOn.isExactOn_ball`).
-/

namespace GoldbachBelowTwo.Distribution.RoughSWProof.BC

open Metric Complex

theorem exists_log_on_ball {F : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hF : DifferentiableOn ℂ F (ball c R)) (hne : ∀ z ∈ ball c R, F z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c R) ∧ g c = Complex.log (F c) ∧
      ∀ z ∈ ball c R, F z = Complex.exp (g z) := by
  have hφ : DifferentiableOn ℂ (fun z => deriv F z / F z) (ball c R) :=
    (hF.deriv isOpen_ball).div hF hne
  obtain ⟨g, hgc, hg⟩ := hφ.isExactOn_ball.with_val_at c (Complex.log (F c))
  have hgd : DifferentiableOn ℂ g (ball c R) := fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  set H : ℂ → ℂ := fun z => F z * Complex.exp (-g z) with hH
  have hHd : ∀ z ∈ ball c R, HasDerivAt H 0 z := by
    intro z hz
    have h1 : HasDerivAt F (deriv F z) z :=
      ((hF z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h2 := ((hg z hz).neg).cexp
    have h3 := h1.mul h2
    convert h3 using 1
    have := hne z hz
    field_simp
    ring
  have hHdiff : DifferentiableOn ℂ H (ball c R) :=
    fun z hz => (hHd z hz).differentiableAt.differentiableWithinAt
  have hc : c ∈ ball c R := mem_ball_self hR
  refine ⟨g, hgd, hgc, fun z hz => ?_⟩
  have hconst := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected hHdiff
    (fun w hw => (hHd w hw).deriv) hz hc
  have hHc : H c = 1 := by
    simp only [hH, hgc, Complex.exp_neg, Complex.exp_log (hne c hc)]
    exact mul_inv_cancel₀ (hne c hc)
  have : F z * Complex.exp (-g z) = 1 := by rw [← hHc]; exact hconst
  rw [Complex.exp_neg] at this
  have he := Complex.exp_ne_zero (g z)
  field_simp at this
  exact this

end GoldbachBelowTwo.Distribution.RoughSWProof.BC
