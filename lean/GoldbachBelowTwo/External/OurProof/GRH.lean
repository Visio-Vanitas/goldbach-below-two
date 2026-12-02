import Mathlib.NumberTheory.LSeries.Nonvanishing
import GoldbachBelowTwo.External.ZeroTheorem

/-!
# Our-Proof's GRH class from the half-plane zero theorem

`GeneralizedRiemannHypothesis` is transcribed verbatim from the Our-Proof formalization of
Li–Shen §2–§3 (`ChenSections/GRHHypotheses.lean`, reused with the authors' permission):
Mathlib's `RiemannHypothesis` together with "zeros of primitive Dirichlet `L`-functions in the
open critical strip lie on `Re s = 1/2`".

`grh_of_nonvanishing` derives it from our (and k2's) `DirichletLNonvanishingRightOfHalf`
(`External/ZeroTheorem.lean`), using only Mathlib's functional equation for primitive
characters (`IsPrimitive.completedLFunction_one_sub`, `rootNumber_ne_zero`,
`LFunction_eq_completed_div_gammaFactor`) and the trivial zeros of `ζ`
(`riemannZeta_eq_zero_iff_of_re_nonpos`, `riemannZeta_ne_zero_of_one_le_re`). No premise.
-/

namespace GoldbachBelowTwo.OurProof

open Complex DirichletCharacter

/-- Our-Proof's hypothesis class (verbatim). -/
class GeneralizedRiemannHypothesis : Prop where
  riemann : RiemannHypothesis
  primitive_zero_on_line (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (hprimitive : χ.IsPrimitive) (ρ : ℂ) (hleft : 0 < ρ.re) (hright : ρ.re < 1)
      (hzero : χ.LFunction ρ = 0) : ρ.re = 1/2

/-- In the open strip the gamma factor does not vanish. -/
theorem gammaFactor_ne_zero_of_re_pos {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 0 < s.re) : χ.gammaFactor s ≠ 0 := by
  rcases χ.even_or_odd with hχ | hχ
  · rw [Ne, gammaFactor_eq_zero_iff_of_even hχ]
    rintro ⟨n, rfl⟩
    simp at hs
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · rw [Ne, gammaFactor_eq_zero_iff_of_odd hχ]
    rintro ⟨n, hn⟩
    have := congrArg Complex.re hn
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- The primitive half of the bridge: a zero of a primitive `L(s, χ)` in `0 < Re s < 1`
lies on the critical line, given zero-freeness on `Re s > 1/2`. -/
theorem primitive_zero_on_line_of_nonvanishing (hz : DirichletLNonvanishingRightOfHalf)
    (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (ρ : ℂ)
    (hleft : 0 < ρ.re) (hright : ρ.re < 1) (hzero : χ.LFunction ρ = 0) : ρ.re = 1 / 2 := by
  rcases lt_trichotomy ρ.re (1 / 2) with hlt | heq | hgt
  · exfalso
    set s := 1 - ρ with hs
    have hsre : s.re = 1 - ρ.re := by simp [hs]
    have hs1 : s ≠ 1 := by
      intro h; rw [h] at hsre; simp at hsre; linarith
    have hne := hz q χ⁻¹ s (by rw [hsre]; linarith) (Or.inr hs1)
    apply hne
    have hρ0 : ρ ≠ 0 := by rintro rfl; simp at hleft
    have hc : completedLFunction χ ρ = 0 := by
      rw [LFunction_eq_completed_div_gammaFactor χ ρ (Or.inl hρ0), div_eq_zero_iff] at hzero
      exact hzero.resolve_right (gammaFactor_ne_zero_of_re_pos χ hleft)
    have hfe := hprim.completedLFunction_one_sub s
    rw [show 1 - s = ρ by rw [hs]; ring, hc] at hfe
    have hN : (q : ℂ) ^ (s - 1 / 2) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h => NeZero.ne q (by exact_mod_cast h.1)
    have hc' : completedLFunction χ⁻¹ s = 0 := by
      have := hfe.symm
      rcases mul_eq_zero.1 this with h | h
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' hN
        · exact absurd h' (rootNumber_ne_zero hprim)
      · exact h
    have hs0 : s ≠ 0 := by rintro h; rw [h] at hsre; simp at hsre; linarith
    rw [LFunction_eq_completed_div_gammaFactor χ⁻¹ s (Or.inl hs0), hc', zero_div]
  · exact heq
  · exfalso
    have hρ1 : ρ ≠ 1 := by rintro rfl; simp at hright
    exact hz q χ ρ hgt (Or.inr hρ1) hzero

/-- The Riemann hypothesis (Mathlib's statement) from zero-freeness on `Re s > 1/2`. -/
theorem riemannHypothesis_of_nonvanishing (hz : DirichletLNonvanishingRightOfHalf) :
    RiemannHypothesis := by
  intro s hs htriv hs1
  by_cases h0 : s.re ≤ 0
  · exact absurd ((riemannZeta_eq_zero_iff_of_re_nonpos h0).1 hs) htriv
  by_cases h1 : 1 ≤ s.re
  · exact absurd hs (riemannZeta_ne_zero_of_one_le_re h1)
  rw [not_le] at h0 h1
  refine primitive_zero_on_line_of_nonvanishing hz 1 (1 : DirichletCharacter ℂ 1)
    isPrimitive_one_level_one s h0 h1 ?_
  rw [LFunction_modOne_eq]
  exact hs

/-- **Bridge to Our-Proof's GRH**: our `DirichletLNonvanishingRightOfHalf` (paper ref. `[zero]`,
item 3) implies Our-Proof's `GeneralizedRiemannHypothesis`. -/
theorem grh_of_nonvanishing (hz : DirichletLNonvanishingRightOfHalf) :
    GeneralizedRiemannHypothesis where
  riemann := riemannHypothesis_of_nonvanishing hz
  primitive_zero_on_line q _ χ hprim ρ hleft hright hzero :=
    primitive_zero_on_line_of_nonvanishing hz q χ hprim ρ hleft hright hzero

end GoldbachBelowTwo.OurProof
