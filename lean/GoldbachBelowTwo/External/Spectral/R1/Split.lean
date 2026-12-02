import GoldbachBelowTwo.External.Spectral.KernelPremise

/-!
# R1, step 2: splitting `KernelBound` after Poisson in `b`

After Poisson summation in `b` (`R1/PoissonAP.lean`), the `b`-sum at modulus `c` becomes
`(D/c) ∑_h ψ̂(hD/c) K(h; c)`, `K(h;c) = ∑_{x mod c, (x,c)=1} e((h x + 𝔞u \overline{z x})/c)`.
We split frequencies into `h = 0` (Ramanujan sum), `1 ≤ |h| ≤ H` (spectral part) and
`|h| > H` (Fourier tail), `H = ⌊(5C/(2D)) T_J⌋`, and prove (`kernelBound_of_split`) that
`KernelBound ψ` follows from three narrower premises:

* `PoissonTailBound ψ` — Poisson identity + `ψ̂` tail (`kernel.md`: `|S| ≤ c`,
  `(D/c)∑_{|m|D/c>T_J}|ψ̂(mD/c)| ≤ 1536 x^{-J}`, `∑ c ≤ 6C²`); spectral-free real analysis.
* `ZeroFreqBound ψ` — Ramanujan bound `|c_c(n)| ≤ (c,n)`, `ψ̂(0) ≤ 3/2`,
  `∑_{C/2≤c≤5C/2} (A|u|,c)/c ≤ 5τ(A|u|)`; spectral-free, finite arithmetic.
* `MidFreqBound ψ` — the cell bounds (1) for the retained frequencies; this is the only part
  using `SpectralPremises` (Kuznetsov at `∞,1`, Cauchy–Schwarz, Hecke extraction, large
  sieve, `dist-exceptional`, Bessel-transform bounds, dyadic bookkeeping).
-/

open Complex Finset
open scoped FourierTransform

namespace GoldbachBelowTwo.Spectral.R1

open GoldbachBelowTwo.Spectral

/-- `ψ̂(ξ) = ∫ ψ(t) e(-tξ) dt`. -/
noncomputable def psiHat (ψ : ℝ → ℝ) (ξ : ℝ) : ℂ := 𝓕 (fun t => (ψ t : ℂ)) ξ

/-- `K(h; c) = ∑_{x mod c, (x,c)=1} e((h x + n \overline{z x})/c)` (a Kloosterman sum
`S(h, n \bar z; c)`; for `h = 0` the Ramanujan sum `c_c(n)` when `(z,c)=1`). -/
noncomputable def poissonKl (n : ℤ) (z c : ℕ) (h : ℤ) : ℂ :=
  ∑ x ∈ (range c).filter (fun x => x.Coprime c),
    ePhase c ((h : ZMod c) * (x : ZMod c) + (n : ZMod c) * ((z * x : ℕ) : ZMod c)⁻¹)

/-- The Poisson-transformed kernel restricted to a finite set `Hs` of frequencies. -/
noncomputable def poissonSum (ψ : ℝ → ℝ) (a : ℤ) (C D : ℝ) (Sβ : Finset (ℤ × ℕ))
    (β : ℤ × ℕ → ℂ) (Hs : Finset ℤ) : ℂ :=
  ∑ uz ∈ Sβ, β uz * ∑ c ∈ Icc 1 ⌊5 * C / 2⌋₊,
    if c.Coprime uz.2 then
      ((ψ (c / C) : ℝ) : ℂ) * ∑ h ∈ Hs,
        ((D / c : ℝ) : ℂ) * psiHat ψ (h * D / c) * poissonKl (a * uz.1) uz.2 c h
    else 0

/-- Frequency cutoff `H = ⌊(5C/(2D)) T_J⌋`, `T_J = (8 J log x)²`. -/
noncomputable def freqCut (x J C D : ℝ) : ℕ := ⌊5 * C / (2 * D) * (8 * J * Real.log x) ^ 2⌋₊

/-- Retained nonzero frequencies `1 ≤ |h| ≤ H`. -/
def midFreqs (H : ℕ) : Finset ℤ := (Icc (-(H : ℤ)) H).erase 0

/-- Hypotheses of `KernelBound` on the data. -/
def KernelHyp (a : ℤ) (x J Y Z C D : ℝ) (sgn : ℤ) (Sβ : Finset (ℤ × ℕ)) : Prop :=
  a ≠ 0 ∧ Real.exp 1 ≤ x ∧ 1 ≤ J ∧ 1 / 2 ≤ Y ∧ 1 / 2 ≤ Z ∧ 1 / 2 ≤ C ∧ 1 / 2 ≤ D ∧
    (sgn = 1 ∨ sgn = -1) ∧
    (∀ uz ∈ Sβ, Y < |(uz.1 : ℝ)| ∧ |(uz.1 : ℝ)| ≤ 2 * Y ∧ Z < uz.2 ∧ (uz.2 : ℝ) ≤ 2 * Z ∧
      uz.2.Coprime a.natAbs ∧ 0 < sgn * uz.1)

/-- The cell part of `kernelMajorant` (both signs, all dyadic cells). -/
noncomputable def cellPart (A : ℕ) (x J Y Z C D : ℝ) (Sβ : Finset (ℤ × ℕ))
    (β : ℤ × ℕ → ℂ) : ℝ :=
  let TJ := (8 * J * Real.log x) ^ 2
  let Pmax := 5 * C / (2 * D) * TJ
  2 * ∑ k ∈ (range (⌈Real.logb 2 (2 * Pmax)⌉₊ + 1)).filter (fun k => (2 : ℝ) ^ k / 2 < Pmax),
      kernelCell A Y Z C D ((2 : ℝ) ^ k / 2) Sβ β

theorem kernelMajorant_eq (A : ℕ) (x J Y Z C D : ℝ) (Sβ : Finset (ℤ × ℕ))
    (β : ℤ × ℕ → ℂ) :
    kernelMajorant A x J Y Z C D Sβ β = cellPart A x J Y Z C D Sβ β
      + 15 * D / 2 * ∑ uz ∈ Sβ, ‖β uz‖ * tauR (A * uz.1.natAbs)
      + 10 ^ 4 * C ^ 2 * x ^ (-J) * ∑ uz ∈ Sβ, ‖β uz‖ := rfl

/-- **Premise (Poisson + `ψ̂` tail).** -/
def PoissonTailBound (ψ : ℝ → ℝ) : Prop :=
  ∀ (a : ℤ) (x J Y Z C D : ℝ) (sgn : ℤ) (Sβ : Finset (ℤ × ℕ)) (β : ℤ × ℕ → ℂ),
    KernelHyp a x J Y Z C D sgn Sβ →
    ‖kernelSum ψ a C D Sβ β - poissonSum ψ a C D Sβ β {0}
        - poissonSum ψ a C D Sβ β (midFreqs (freqCut x J C D))‖
      ≤ 10 ^ 4 * C ^ 2 * x ^ (-J) * ∑ uz ∈ Sβ, ‖β uz‖

/-- **Premise (zero frequency, Ramanujan).** -/
def ZeroFreqBound (ψ : ℝ → ℝ) : Prop :=
  ∀ (a : ℤ) (x J Y Z C D : ℝ) (sgn : ℤ) (Sβ : Finset (ℤ × ℕ)) (β : ℤ × ℕ → ℂ),
    KernelHyp a x J Y Z C D sgn Sβ →
    ‖poissonSum ψ a C D Sβ β {0}‖ ≤ 15 * D / 2 * ∑ uz ∈ Sβ, ‖β uz‖ * tauR (a.natAbs * uz.1.natAbs)

/-- **Premise (retained frequencies; the spectral part).** -/
def MidFreqBound (ψ : ℝ → ℝ) : Prop :=
  ∀ (a : ℤ) (x J Y Z C D : ℝ) (sgn : ℤ) (Sβ : Finset (ℤ × ℕ)) (β : ℤ × ℕ → ℂ),
    KernelHyp a x J Y Z C D sgn Sβ →
    ‖poissonSum ψ a C D Sβ β (midFreqs (freqCut x J C D))‖ ≤ cellPart a.natAbs x J Y Z C D Sβ β

/-- **Assembly (proved):** the three pieces give `KernelBound ψ`. -/
theorem kernelBound_of_split {ψ : ℝ → ℝ} (hT : PoissonTailBound ψ) (h0 : ZeroFreqBound ψ)
    (hM : MidFreqBound ψ) : KernelBound ψ := by
  intro a x J Y Z C D sgn Sβ β ha hx hJ hY hZ hC hD hs hS
  have hH : KernelHyp a x J Y Z C D sgn Sβ := ⟨ha, hx, hJ, hY, hZ, hC, hD, hs, hS⟩
  rw [kernelMajorant_eq]
  set K := kernelSum ψ a C D Sβ β
  set P0 := poissonSum ψ a C D Sβ β {0}
  set PM := poissonSum ψ a C D Sβ β (midFreqs (freqCut x J C D))
  have hK : K = PM + P0 + (K - P0 - PM) := by ring
  rw [hK]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_
  · exact hM a x J Y Z C D sgn Sβ β hH
  · exact h0 a x J Y Z C D sgn Sβ β hH
  · exact hT a x J Y Z C D sgn Sβ β hH

/-- **The narrowed residual R1.** `SpectralToKernelPremise` follows from a bump `ψ` with the two
spectral-free bounds and the spectral cell bound. -/
def SplitKernelPremise : Prop :=
  ∃ ψ, Bump ψ ∧ PoissonTailBound ψ ∧ ZeroFreqBound ψ ∧ (SpectralPremises → MidFreqBound ψ)

theorem spectralToKernel_of_split (h : SplitKernelPremise) : SpectralToKernelPremise := by
  intro hS
  obtain ⟨ψ, hB, hT, h0, hM⟩ := h
  exact ⟨ψ, hB, kernelBound_of_split hT h0 (hM hS)⟩

end GoldbachBelowTwo.Spectral.R1
