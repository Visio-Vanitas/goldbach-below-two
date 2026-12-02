import GoldbachBelowTwo.External.Spectral.R1.All
import GoldbachBelowTwo.External.Spectral.R1b.ZeroFreq
import GoldbachBelowTwo.External.Spectral.R1b.TailPerC

/-!
# R1b: narrowed residual for the explicit majorant `ψ₁`

`R1.ψ₀` (a `ContDiffBump`) has a choice-defined profile, so `BumpDerivBound ψ₀` and
`ZeroFreqBound ψ₀` are not provable for it. For the explicit `ψ₁ = s(2x-1) s(5-2x)`:
* `ZeroFreqBound ψ₁` is **proved** (`zeroFreqBound_ψ₁`: Ramanujan, `∫ψ₁ = 3/2`, divisor sums);
* `PoissonTailBound ψ₁` is reduced to the per-modulus premise `PoissonTailPerC ψ₁`.
Remaining premises: `BumpDerivBound ψ₁`, `PoissonTailPerC ψ₁`, `SpectralPremises → MidFreqBound ψ₁`.
-/

namespace GoldbachBelowTwo.Spectral.R1b

open GoldbachBelowTwo.Spectral GoldbachBelowTwo.Spectral.R1

/-- The residual R1 premises, instantiated at the explicit `ψ₁`. -/
structure R1Residual₁ : Prop where
  deriv : BumpDerivBound ψ₁
  tailPerC : PoissonTailPerC ψ₁
  mid : SpectralPremises → MidFreqBound ψ₁

theorem poissonTailBound_ψ₁ (h : PoissonTailPerC ψ₁) : PoissonTailBound ψ₁ :=
  poissonTailBound_of_perC (fun t => ⟨ψ₁_nonneg t, ψ₁_le_one t⟩) h

theorem splitKernelPremise_of_residual₁ (h : R1Residual₁) : SplitKernelPremise :=
  ⟨ψ₁, bump_ψ₁ h.deriv, poissonTailBound_ψ₁ h.tailPerC, zeroFreqBound_ψ₁, h.mid⟩

theorem spectralToKernel_of_ψ₁ (h : R1Residual₁) : SpectralToKernelPremise :=
  spectralToKernel_of_split (splitKernelPremise_of_residual₁ h)

end GoldbachBelowTwo.Spectral.R1b
