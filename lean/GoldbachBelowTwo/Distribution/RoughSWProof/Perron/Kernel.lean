import Mathlib

/-!
# Piece (a): decay of the Mellin kernel of the `m`-fold box weight

`boxKernel h m s = (1 - e^{-hs})^m / (s (hs)^m)` is the Laplace transform
`∫_0^∞ W_m(t) e^{-st} dt` of `boxWeight h m` (the transform identity itself is part of the
residual Perron premise). Proved here: on `Re s ≥ 0`, `‖boxKernel h m s‖ ≤ 2^m/(h^m ‖s‖^{m+1})`.
-/

namespace GoldbachBelowTwo.Distribution.RoughSWProof.Perron

open Complex

/-- The Mellin/Laplace kernel `(1 - e^{-hs})^m / (s (hs)^m)` of the `m`-fold box weight. -/
noncomputable def boxKernel (h : ℝ) (m : ℕ) (s : ℂ) : ℂ :=
  (1 - Complex.exp (-((h : ℂ) * s))) ^ m / (s * ((h : ℂ) * s) ^ m)

theorem norm_one_sub_exp_le {h : ℝ} (hh : 0 < h) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖1 - Complex.exp (-((h : ℂ) * s))‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, Complex.norm_exp]
  have : (-((h : ℂ) * s)).re = -(h * s.re) := by simp
  rw [this]
  have : Real.exp (-(h * s.re)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  linarith

theorem norm_boxKernel_le {h : ℝ} (hh : 0 < h) (m : ℕ) {s : ℂ} (hs : 0 ≤ s.re) (hs0 : s ≠ 0) :
    ‖boxKernel h m s‖ ≤ 2 ^ m / (h ^ m * ‖s‖ ^ (m + 1)) := by
  unfold boxKernel
  rw [norm_div, norm_mul, norm_pow, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hh]
  have hsn : 0 < ‖s‖ := norm_pos_iff.2 hs0
  have hden : ‖s‖ * (h * ‖s‖) ^ m = h ^ m * ‖s‖ ^ (m + 1) := by ring
  rw [hden]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_one_sub_exp_le hh hs) m

end GoldbachBelowTwo.Distribution.RoughSWProof.Perron
