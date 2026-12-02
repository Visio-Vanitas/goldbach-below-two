import GoldbachBelowTwo.Distribution.RoughSWProof.Perron.LineBound

/-!
# Piece (e): from the shifted-line representation to `SmoothedRoughCharSumBound`

`smoothed_bound_of_line_repr`: if `S̃(N) = (1/2π) ∫ F(σ_w+iv) K_h(σ_w+iv) N^{σ_w+iv} dv`, then
`‖S̃(N)‖ ≤ 10^22 τ(k) j^6 (1+log w)^19 h^{-24} N e^{-log N/log w}` (pointwise bound
`norm_integrand_le` and `∫ (1+v^2)^{-1} dv = π`).

The representation is split into the residual premises
* `RoughSWPerronPremise` (pieces (a)+(c)): Perron/Mellin inversion of the box weight at
  `Re s = 3/2`, with the Dirichlet series of the coefficients;
* `RoughSWDirichletIdentity` (piece (b)): that Dirichlet series equals `roughDirichletFn` on
  `Re s > 1` (proved in `Perron/DirichletIdentity` when available);
* `RoughSWShiftPremise` (piece (d)): given piece 2, the vertical integral of
  `F·K_h·N^s` on `Re s = 3/2` equals the one on `Re s = σ_w`.
-/

namespace GoldbachBelowTwo.Distribution.RoughSWProof.Perron

open Complex MeasureTheory GoldbachBelowTwo GoldbachBelowTwo.Distribution
  GoldbachBelowTwo.Distribution.RoughSWProof

/-- The coefficients `g(n) 1_{P^-(n)>w} 1_{(n,k)=1} χ(n)` of the smoothed sum. -/
noncomputable def roughCoeff (g : ℕ → ℝ) (w : ℝ) (k : ℕ) {j : ℕ} (χ : DirichletCharacter ℂ j)
    (n : ℕ) : ℂ :=
  ((if n.Coprime k then roughSeq g w n else 0 : ℝ) : ℂ) * χ n

/-- The vertical-line integral `(1/2π) ∫ F(σ+iv) K_h(σ+iv) N^{σ+iv} dv`. -/
noncomputable def lineIntegral (F : ℂ → ℂ) (h σ : ℝ) (N : ℕ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ))) *
    ∫ v : ℝ, F ((σ : ℂ) + v * I) * boxKernel h 24 ((σ : ℂ) + v * I) *
      (N : ℂ) ^ ((σ : ℂ) + v * I)

/-- **Residual premise (a)+(c)**: Perron/Mellin inversion of the 24-fold box weight at
`Re s = 3/2` (uses `∫_0^∞ W_24(t)e^{-st}dt = boxKernel h 24 s` and absolute convergence). -/
def RoughSWPerronPremise : Prop :=
  ∀ (j : ℕ) [NeZero j] (χ : DirichletCharacter ℂ j) (k : ℕ) (g : ℕ → ℝ), IsSWWeight g →
    ∀ (w h : ℝ), Real.exp 4 ≤ w → 0 < h → h ≤ 1 → ∀ N : ℕ, 1 ≤ N →
      smoothedSum (roughSeq g w) k h 24 χ N =
        lineIntegral (LSeries (roughCoeff g w k χ)) h (3 / 2) N

/-- **Piece (b)**: the Dirichlet series identity on `Re s > 1`. -/
def RoughSWDirichletIdentity : Prop :=
  ∀ (j : ℕ) [NeZero j] (χ : DirichletCharacter ℂ j) (k : ℕ), 0 < k → ∀ (g : ℕ → ℝ),
    IsSWWeight g → ∀ (w : ℝ), Real.exp 4 ≤ w → ∀ s : ℂ, 1 < s.re →
      LSeries (roughCoeff g w k χ) s = roughDirichletFn g χ w k s

/-- **Residual premise (d)**: the contour shift from `Re s = 3/2` to `Re s = σ_w`
(no pole since `χ ≠ 1`; `L ≠ 0` on the strip by piece 2; horizontal segments vanish by the
decay `‖K_h(s)‖ ≤ 2^24/(h^24‖s‖^25)`, `norm_boxKernel_le`). -/
def RoughSWShiftPremise : Prop :=
  Contour.LBorelCaratheodoryBound →
  ∀ (j : ℕ) [NeZero j] (χ : DirichletCharacter ℂ j), χ ≠ 1 → ∀ (k : ℕ), 0 < k →
    ∀ (g : ℕ → ℝ), IsSWWeight g → ∀ (w h : ℝ), Real.exp 4 ≤ w → 0 < h → h ≤ 1 →
      ∀ N : ℕ, 1 ≤ N →
        lineIntegral (roughDirichletFn g χ w k) h (3 / 2) N =
          lineIntegral (roughDirichletFn g χ w k) h (sigmaW w) N

/-- **Piece (e).** The bound from the representation on the shifted line. -/
theorem norm_lineIntegral_sigmaW_le (hBC : Contour.LBorelCaratheodoryBound) {j : ℕ} [NeZero j]
    (χ : DirichletCharacter ℂ j) (hχ : χ ≠ 1) {k : ℕ} (hk : 0 < k) (g : ℕ → ℝ) {w h : ℝ}
    (hw : Real.exp 4 ≤ w) (hh : 0 < h) {N : ℕ} (hN : 1 ≤ N) :
    ‖lineIntegral (roughDirichletFn g χ w k) h (sigmaW w) N‖ ≤
      10 ^ 22 * tau k * (j : ℝ) ^ 6 * (1 + Real.log w) ^ 19 / h ^ 24 *
        ((N : ℝ) * Real.exp (-Real.log N / Real.log w)) := by
  set X : ℝ := tau k * (j : ℝ) ^ 6 * (1 + Real.log w) ^ 19 / h ^ 24 *
        ((N : ℝ) * Real.exp (-Real.log N / Real.log w)) with hX
  have hbd := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul (2 * 10 ^ 22 * X))
    (Filter.Eventually.of_forall (fun v => norm_integrand_le hBC χ hχ hk g hw hh hN v))
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at hbd
  unfold lineIntegral
  rw [norm_mul]
  have hc : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [hc]
  calc 1 / (2 * Real.pi) * ‖∫ v : ℝ, _‖ ≤ 1 / (2 * Real.pi) * (2 * 10 ^ 22 * X * Real.pi) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = 10 ^ 22 * X := by field_simp
    _ = _ := by rw [hX]; ring

/-- **Assembly of the contour premise** from its three residual pieces. -/
theorem roughSWContourPremise_of_pieces (hP : RoughSWPerronPremise)
    (hD : RoughSWDirichletIdentity) (hS : RoughSWShiftPremise) :
    Contour.RoughSWContourPremise := by
  intro hBC j _ χ hχ k hk g hg w h hw hh hh1 N hN
  rw [hP j χ k g hg w h hw hh hh1 N hN]
  have hL : lineIntegral (LSeries (roughCoeff g w k χ)) h (3 / 2) N =
      lineIntegral (roughDirichletFn g χ w k) h (3 / 2) N := by
    have hpt : ∀ v : ℝ, LSeries (roughCoeff g w k χ) (((3 / 2 : ℝ) : ℂ) + v * I) =
        roughDirichletFn g χ w k (((3 / 2 : ℝ) : ℂ) + v * I) := fun v =>
      hD j χ k hk g hg w hw _ (by
        rw [add_re, ofReal_re, mul_re, I_re, I_im, ofReal_re, ofReal_im]; norm_num)
    unfold lineIntegral
    simp_rw [hpt]
  rw [hL, hS hBC j χ hχ k hk g hg w h hw hh hh1 N hN]
  exact norm_lineIntegral_sigmaW_le hBC χ hχ hk g hw hh hN

end GoldbachBelowTwo.Distribution.RoughSWProof.Perron
