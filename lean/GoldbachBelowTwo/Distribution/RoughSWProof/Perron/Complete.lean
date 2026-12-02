import GoldbachBelowTwo.Distribution.RoughSWProof.Perron.PerronProof
import GoldbachBelowTwo.Distribution.RoughSWProof.Perron.ShiftProof
import GoldbachBelowTwo.Distribution.RoughSWProof.BC.Bound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Complete Discharge of `RoughSWSmallModuliPremise` and `RoughSWLemma`

Combines:
- `roughSWPerronPremise` (`PerronProof.lean`): Perron/Mellin inversion of the 24-fold box weight;
- `roughSWDirichletIdentity` (`DirichletIdentityRough.lean`): Dirichlet series identity on `Re s > 1`;
- `roughSWShiftPremise` (`ShiftProof.lean`): Cauchy rectangle contour shift to `Re s = σ_w`;
- `BC.roughSWBorelCaratheodoryPremise` (`BC/Bound.lean`): Borel–Carathéodory bound for `log L(s, χ)`;
- `Assembly.lean`: unsmoothing, orthogonality, numerics, and large-moduli assembly;

to discharge `RoughSWContourPremise`, `RoughSWSmoothedPremise`, `RoughSWSmallModuliPremise`, and
`RoughSWLemma` directly from `DirichletZeroTheorem` with zero remaining C-class premises and only
standard Lean axioms.
-/

namespace GoldbachBelowTwo.Distribution.RoughSWProof.Perron

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.RoughSWProof

/-- **Contour premise proved** (no remaining residual premises). -/
theorem roughSWContourPremise : Contour.RoughSWContourPremise :=
  roughSWContourPremise_of_perron_shift roughSWPerronPremise roughSWShiftPremise

/-- **Smoothed character-sum premise proved** from `DirichletZeroTheorem`. -/
theorem roughSWSmoothedPremise : RoughSWSmoothedPremise :=
  Contour.roughSWSmoothedPremise_of_residual BC.roughSWBorelCaratheodoryPremise
    roughSWContourPremise

/-- **Small-moduli premise proved** (`DirichletZeroTheorem → RoughSWSmallModuli`). -/
theorem roughSWSmallModuliPremise : RoughSWSmallModuliPremise :=
  roughSWSmallModuliPremise_of_smoothed roughSWSmoothedPremise

/-- **Lemma `dist-rough-sw` (all moduli)** directly from `DirichletZeroTheorem` with zero
remaining C-class premises. -/
theorem roughSWLemma_of_dirichletZeroTheorem (hZ : DirichletZeroTheorem) : RoughSWLemma :=
  roughSWLemma_of_smoothed roughSWSmoothedPremise hZ

end GoldbachBelowTwo.Distribution.RoughSWProof.Perron
