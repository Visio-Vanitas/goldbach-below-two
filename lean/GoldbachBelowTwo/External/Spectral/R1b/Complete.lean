import GoldbachBelowTwo.External.Spectral.R1b.All
import GoldbachBelowTwo.External.Spectral.R1b.DerivBound
import GoldbachBelowTwo.External.Spectral.R1b.PoissonTailProof
import GoldbachBelowTwo.External.Spectral.R1b.MidFreq
import GoldbachBelowTwo.External.Spectral.R1b.MidFreq.BesselHoloMinus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# R1b complete assembly: `SpectralToKernelPremise` from the two `plusTransform` Bessel bounds

All geometric, Fourier-tail, zero-frequency, Kloosterman-cusp, separation, regular-spectrum,
exceptional-spectrum, holomorphic-transform, and `minusTransform` bounds are proved in Lean.
The sole remaining analytic input is `DeshouillersIwaniecBesselPlusPremise` (the two
`plusTransform` (`J`-Bessel) decay bounds of Deshouillers–Iwaniec 1982 §2 / Pascadi
(3.25)–(3.27)).
-/

open Complex

namespace GoldbachBelowTwo.Spectral.R1b

open GoldbachBelowTwo.Spectral GoldbachBelowTwo.Spectral.R1 GoldbachBelowTwo.Spectral.R1b.MidFreq

/-- **Literature premise (Deshouillers–Iwaniec 1982 §2 / Pascadi (3.25)–(3.27)).**
The two `plusTransform` (`J`-Bessel) decay bounds (regular and exceptional spectrum) for
compactly supported Kuznetsov test functions with bounded Euler derivatives up to order `4`.
(The holomorphic and `minusTransform` bounds are proved in `MidFreq/BesselBounds.lean` and
`MidFreq/BesselHoloMinus.lean`.) -/
structure DeshouillersIwaniecBesselPlusPremise : Prop where
  plus_reg_bound : ∀ {φ : ℝ → ℂ} {a b V r : ℝ},
    EulerBound φ a b V →
    ‖plusTransform φ (r : ℂ)‖ / 4 ≤
      2000 * Real.log (b / a) * V *
        (1 + max |Real.log a| |Real.log b| + Real.log (2 + |r|)) *
        (if r = 0 then 1 else min 1 (10 * (1 + b) ^ 4 / |r| ^ 4))
  plus_exc_bound : ∀ {φ : ℝ → ℂ} {a b V ν : ℝ},
    EulerBound φ a b V → 0 < |ν| → |ν| ≤ 7 / 64 →
    ‖plusTransform φ (I * (ν : ℂ))‖ / 4 ≤
      2 * 10 ^ 4 * Real.log (b / a) * V *
        (1 + max |Real.log a| |Real.log b|) * (1 + b) * (1 + a ^ (-2 * |ν|))

/-- `KlInfOnePoissonEq` holds unconditionally from the fixed cusp-pair definition in
`Kloosterman.lean`. -/
theorem klInfOne_eq_poissonKl : KlInfOnePoissonEq := by
  intro z c m n hc _hcz
  have : NeZero c := ⟨hc.ne'⟩
  unfold klInfOne kloostermanInfOne
  rw [dite_eq_right hc.ne', poissonKl_eq_sum_units]
  congr 1
  unfold e
  congr 1
  push_cast
  ring

/-- `EisLocalL2` follows directly from `SpectralData.ρE_localL2`. -/
theorem eisLocalL2_proved : EisLocalL2 :=
  fun _ D d 𝔠 m T hT => D.ρE_localL2 d 𝔠 m T hT

/-- `KuznetsovParens` follows directly from `SpectralData.kuznetsov_same` and
`SpectralData.kuznetsov_opp`. -/
theorem kuznetsovParens_proved : KuznetsovParens :=
  fun _ D φ hφ m n hm hn => ⟨D.kuznetsov_same φ hφ m n hm hn, D.kuznetsov_opp φ hφ m n hm hn⟩

/-- Assemble all four `BesselTransformBounds` from the two proved bounds (`holo`, `minus_reg`)
and the two `plusTransform` literature bounds. -/
theorem besselTransformBounds_of_plus (hB : DeshouillersIwaniecBesselPlusPremise) :
    BesselTransformBounds where
  holo_bound := fun hE hk hev => holo_bound_proved hE hk hev
  plus_reg_bound := fun hE => hB.plus_reg_bound hE
  minus_reg_bound := fun hE => minus_reg_bound_proved hE
  plus_exc_bound := fun hE hν0 hν1 => hB.plus_exc_bound hE hν0 hν1

/-- Assemble `MidFreqAnalyticHyp` from `DeshouillersIwaniecBesselPlusPremise`. -/
theorem midFreqAnalyticHyp_of_besselPlus (hB : DeshouillersIwaniecBesselPlusPremise) :
    MidFreqAnalyticHyp where
  bessel := besselTransformBounds_of_plus hB
  klEq := klInfOne_eq_poissonKl
  eisL2 := eisLocalL2_proved
  kuzParens := kuznetsovParens_proved

/-- Complete R1b reduction: `SpectralToKernelPremise` follows from
`DeshouillersIwaniecBesselPlusPremise`. -/
theorem spectralToKernel_of_besselPlus (hB : DeshouillersIwaniecBesselPlusPremise) :
    SpectralToKernelPremise :=
  spectralToKernel_of_ψ₁
    { deriv := bumpDerivBound_ψ₁
      tailPerC := poissonTailPerC_ψ₁
      mid := fun hS => midFreqBound_of_analyticHyp hS (midFreqAnalyticHyp_of_besselPlus hB) }

end GoldbachBelowTwo.Spectral.R1b
