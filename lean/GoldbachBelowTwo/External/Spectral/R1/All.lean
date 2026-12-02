import GoldbachBelowTwo.External.Spectral.R1.ExplicitBump
import GoldbachBelowTwo.External.Spectral.R1.PoissonAP
import GoldbachBelowTwo.External.Spectral.R1.Split
import GoldbachBelowTwo.External.Spectral.R1.TrivialBounds

/-!
# R1 (`SpectralToKernelPremise`): narrowed residual for the explicit bump `ψ₀`

`spectralToKernel_of_ψ₀`: `SpectralToKernelPremise` follows from
* `BumpDerivBound ψ₀` (Gevrey bound of the explicit `ContDiffBump`),
* `PoissonTailBound ψ₀`, `ZeroFreqBound ψ₀` (spectral-free), and
* `SpectralPremises → MidFreqBound ψ₀` (the spectral cell bounds).
-/

namespace GoldbachBelowTwo.Spectral.R1

open GoldbachBelowTwo.Spectral

/-- The residual R1 premises, instantiated at `ψ₀`. -/
structure R1Residual : Prop where
  deriv : BumpDerivBound ψ₀
  tail : PoissonTailBound ψ₀
  zero : ZeroFreqBound ψ₀
  mid : SpectralPremises → MidFreqBound ψ₀

theorem splitKernelPremise_of_residual (h : R1Residual) : SplitKernelPremise :=
  ⟨ψ₀, bump_ψ₀ h.deriv, h.tail, h.zero, h.mid⟩

theorem spectralToKernel_of_ψ₀ (h : R1Residual) : SpectralToKernelPremise :=
  spectralToKernel_of_split (splitKernelPremise_of_residual h)

end GoldbachBelowTwo.Spectral.R1
