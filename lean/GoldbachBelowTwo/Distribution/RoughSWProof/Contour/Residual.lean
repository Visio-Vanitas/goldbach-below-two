import GoldbachBelowTwo.Distribution.RoughSWProof.Assembly
import GoldbachBelowTwo.Distribution.RoughSWProof.Contour.PartialSummation
import GoldbachBelowTwo.Distribution.RoughSWProof.Contour.EulerDeletion
import GoldbachBelowTwo.Distribution.RoughSWProof.Contour.CoprimeDeletion

/-!
# Residual of `RoughSWSmoothedPremise` after pieces 1 and 3

Proved (no premise) in this folder:
* piece 1, `Contour.norm_LFunction_le_mul_norm_div_re`: `‖L(s,χ)‖ ≤ j‖s‖/Re s` on `Re s > 0`
  (`χ ≠ 1`), with the sharp character-sum bound `Contour.norm_charSum_Icc_le`;
* piece 3, `Contour.euler_deletion_inv_le` / `Contour.euler_deletion_norm_le`: on
  `Re s = 1 - 1/log w` (`w ≥ e^4`) the Euler factors at `p ≤ w` and their reciprocals cost at most
  `(1 + log w)^19`; `Contour.prod_primesBelow_inv_one_sub_le`: `∏_{p<N}(1-p^{-s})⁻¹ ≤ 1+1/(s-1)`;
  `Contour.coprime_deletion_norm_le`: the factors at `p ∣ k`, `p > w` (and reciprocals) cost
  at most `2^{ω(k)} ≤ τ(k)` (`Contour.two_pow_card_primeFactors_le_tau`).

Not proved: piece 2 (Borel–Carathéodory, stated exactly as `LBorelCaratheodoryBound`), and
pieces 4–6 (Mellin transform of the 24-fold box kernel, Perron inversion at `Re s > 1`, the
contour shift to `Re s = 1 - 1/log w`, the Dirichlet-series identity
`∑ g(n)1_{P^-(n)>w,(n,k)=1}χ(n)n^{-s} = L(s,χ)^{±1}·∏_{deleted p}(1-χ(p)p^{-s})^{∓1}`, and the
numerics `∫ |s|^{-19} dv < 500`), packaged as
`RoughSWContourPremise`. The contour premise uses no zero-freeness beyond
`LBorelCaratheodoryBound` (which contains `L ≠ 0` on the strip `3/4 ≤ Re s ≤ 3/2`; for
`Re s > 3/2` non-vanishing is Mathlib's `LFunction_ne_zero_of_one_le_re`), so `GRH` enters only
through piece 2.
-/

namespace GoldbachBelowTwo.Distribution.RoughSWProof.Contour

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.RoughSWProof

/-- **Piece 2** (paper: Borel–Carathéodory on the disc of radius `3/4` about `3/2 + iv`):
for nonprincipal `χ mod j` and `3/4 ≤ Re s ≤ 3/2`, `L(s,χ) ≠ 0` and
`|L(s,χ)|, |L(s,χ)|⁻¹ ≤ 3^7 [2j(|Im s|+4)]^6`. -/
def LBorelCaratheodoryBound : Prop :=
  ∀ (j : ℕ) [NeZero j] (χ : DirichletCharacter ℂ j), χ ≠ 1 →
    ∀ s : ℂ, 3 / 4 ≤ s.re → s.re ≤ 3 / 2 →
      DirichletCharacter.LFunction χ s ≠ 0 ∧
      ‖DirichletCharacter.LFunction χ s‖ ≤ 3 ^ 7 * (2 * j * (|s.im| + 4)) ^ 6 ∧
      ‖DirichletCharacter.LFunction χ s‖⁻¹ ≤ 3 ^ 7 * (2 * j * (|s.im| + 4)) ^ 6

/-- **Residual premise A** (piece 2 under the zero theorem). -/
def RoughSWBorelCaratheodoryPremise : Prop := DirichletZeroTheorem → LBorelCaratheodoryBound

/-- **Residual premise B** (pieces 4–6: Mellin/Perron with the box kernel
`Y^s(1-e^{-hs})^{24}/(s(hs)^{24})`, shift to `Re s = 1 - 1/log w`, Euler-factor deletion and the
final integral `∫|s|^{-19} dv < 500`), with the `L`-function input supplied by piece 2. -/
def RoughSWContourPremise : Prop := LBorelCaratheodoryBound → SmoothedRoughCharSumBound

/-- **Assembly.** The two residual premises give `RoughSWSmoothedPremise`. -/
theorem roughSWSmoothedPremise_of_residual (hBC : RoughSWBorelCaratheodoryPremise)
    (hC : RoughSWContourPremise) : RoughSWSmoothedPremise :=
  fun hZ => hC (hBC hZ)

/-- The two residual premises plus the zero theorem give Lemma `dist-rough-sw`. -/
theorem roughSWLemma_of_residual (hBC : RoughSWBorelCaratheodoryPremise)
    (hC : RoughSWContourPremise) (hZ : DirichletZeroTheorem) : RoughSWLemma :=
  roughSWLemma_of_smoothed (roughSWSmoothedPremise_of_residual hBC hC) hZ

/-- Sanity check tying piece 1 to the zero-theorem regime: on `3/4 ≤ Re s`,
`‖L(s,χ)‖ ≤ (4/3) j ‖s‖` (the upper half of piece 2 up to the shape of the constant). -/
theorem norm_LFunction_le_of_three_quarters {j : ℕ} [NeZero j] (χ : DirichletCharacter ℂ j)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 3 / 4 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 4 / 3 * j * ‖s‖ := by
  have h := norm_LFunction_le_mul_norm_div_re χ hχ (by linarith : 0 < s.re)
  refine h.trans ?_
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ (j : ℝ) * ‖s‖ := by positivity
  nlinarith

end GoldbachBelowTwo.Distribution.RoughSWProof.Contour
