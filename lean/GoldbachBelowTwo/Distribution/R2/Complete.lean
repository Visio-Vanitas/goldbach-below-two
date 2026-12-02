import GoldbachBelowTwo.Distribution.R2.Assembly
import GoldbachBelowTwo.Distribution.R2.SmoothingMain
import GoldbachBelowTwo.Distribution.R2.CrossMain
import GoldbachBelowTwo.Distribution.R2.VarianceMain
import GoldbachBelowTwo.Distribution.R2.KernelReduction.ShortAPDivisor
import GoldbachBelowTwo.Distribution.R2.KernelReduction.SmoothRough
import GoldbachBelowTwo.External.Spectral.R1b.Complete

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# R2 complete assembly and `DistLocalPremise` from minimal literature premises

Three of the four fields of `R2Residual` (`SmoothingMainPremise`, `CrossMainPremise`,
`VarianceMainPremise`) are proved in Lean (`SmoothingMain.lean`, `CrossMain.lean`,
`VarianceMain.lean`), together with the short-AP divisor and smooth/rough helper bounds
(`KernelReduction/{ShortAPDivisor,SmoothRough}.lean`).

Packaging the remaining fourth field (`KernelReductionPremise`: explicit dispersion kernel
reduction, Fouvry–Iwaniec / Bombieri–Friedlander–Iwaniec / Drappeau 2015 / Chan Appendix A)
as `DispersionKernelReductionPremise` yields:
* `dispersionMajorant_of_kernelReduction : DispersionKernelReductionPremise → DispersionMajorantPremise`
* `distLocal_of_lit : SpectralPremises → DeshouillersIwaniecBesselPlusPremise →
    DispersionKernelReductionPremise → DistLocalPremise`
-/

namespace GoldbachBelowTwo.Distribution.R2

open GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.SpectralSplit
  GoldbachBelowTwo.Spectral GoldbachBelowTwo.Spectral.R1b

/-- **Literature premise (explicit dispersion kernel reduction; Fouvry–Iwaniec / BFI /
Drappeau 2015 / Chan Appendix A).**
Reduces the off-diagonal congruence error `congErr` after Cauchy–Schwarz to the spectral
Kloosterman kernel `kernelMajorant` plus valid `MonoTerm` remainders.
(The other three `R2Residual` fields — `SmoothingMain`, `CrossMain`, `VarianceMain` — are
proved in Lean.) -/
structure DispersionKernelReductionPremise : Prop where
  kernelReduction : ∀ ψ, Bump ψ → KernelReductionPremise ψ

/-- Complete R2 reduction: `DispersionMajorantPremise` from `DispersionKernelReductionPremise`
and the three proved main-term bounds (`SmoothingMain`, `CrossMain`, `VarianceMain`). -/
theorem dispersionMajorant_of_kernelReduction (hKR : DispersionKernelReductionPremise) :
    DispersionMajorantPremise :=
  dispersionMajorant_of_residual fun ψ hψ =>
    ⟨smoothingMain_of_bump hψ, crossMain_of_bump hψ, varianceMain_of_bump hψ,
      hKR.kernelReduction ψ hψ⟩

/-- **Complete `DistLocalPremise`** from the three minimal literature premises:
`SpectralPremises` (Kuznetsov, Hecke, Kim–Sarnak, Deligne, Weil, spectral large sieves),
`DeshouillersIwaniecBesselPlusPremise` (the two `plusTransform` Bessel bounds), and
`DispersionKernelReductionPremise` (explicit dispersion kernel reduction). -/
theorem distLocal_of_lit
    (hS : SpectralPremises)
    (hB : DeshouillersIwaniecBesselPlusPremise)
    (hKR : DispersionKernelReductionPremise) :
    DistLocalPremise :=
  distLocal_of_spectral hS (spectralToKernel_of_besselPlus hB)
    (dispersionMajorant_of_kernelReduction hKR)

end GoldbachBelowTwo.Distribution.R2
