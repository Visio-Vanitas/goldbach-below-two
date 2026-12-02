import GoldbachBelowTwo.Distribution.R2.MainTerms

/-!
# R2, step 4: the nonzero frequencies of `S_cong` via the Kloosterman kernel (R1 output)

After `congPart_sq` (proved), the `m`-sum of `S_cong` is
`∑_m ψ(m/V) 1_{n₁m≡N(d₁)} 1_{n₂m≡N(d₂)}`, a single class mod `lcm(d₁,d₂)` on the
compatibility set (`congr_iff_class`, `congr_compat`, proved). Poisson in `m`
(`Spectral.R1.poisson_ap`, proved) splits it into the zero frequency (`S3zero`) and nonzero
frequencies. The residual (stated, not proved) bounds `S_cong - S3zero` given the consumed
spectral inputs **exactly as R1 delivers them** (`KernelBound ψ` for the same majorant `ψ`,
and Weil). Contents (medium.md (4)–(8), phase.md, coprime.md, multiplicity.md): first
exponential sum `E₁` with Weil; reciprocity phase removal (phase.md, cost
`10^{28}(1+|a|/x)^{3/2}`); cross-coprime separation (coprime.md, cost
`2^{1+⌊log(16x)t³/l⌋}`); second Cauchy; the `(z,y)` coefficient norm (multiplicity.md);
`KernelBound` for `𝒦`; `u = 0` diagonal; Fourier tails.
-/

open Finset Real

namespace GoldbachBelowTwo.Distribution.R2

open GoldbachBelowTwo.Distribution GoldbachBelowTwo.Spectral

/-- **Residual (4): Kloosterman-kernel reduction of `S_cong - S3zero`.** -/
def KernelReductionPremise (ψ : ℝ → ℝ) : Prop :=
  KernelBound ψ → WeilKloostermanBound →
    ∀ σ κ c₀ A B : ℝ, AdmissibleParams σ κ c₀ A B →
      ErrorMajorant σ κ c₀ A B (fun N _ U V Q S R α _ _ γ₂ γ₃ =>
        Scong ψ N U V Q S R α γ₂ γ₃ - S3zero ψ N U V Q S R α γ₂ γ₃)

end GoldbachBelowTwo.Distribution.R2
