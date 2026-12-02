import GoldbachBelowTwo.External.Spectral.Kuznetsov

/-!
# The consumed-level spectral input: the explicit Kloosterman-kernel bound

The automorphic inputs (`SpectralData`, Weil) enter the proof of Prop. `dist-local` at one
place only: the bound for the trilinear Kloosterman kernel of Chan's Appendix A
(`kernel.md`, eqs. (1)–(2) of the supplement `analytic-proofs.zip/01-distribution`):
for a fixed sign of `𝔞` and of `u`, dyadic sizes `Y, Z, C, D ≥ 1/2` and weights `β(u,z)`
supported on `Y < |u| ≤ 2Y`, `Z < z ≤ 2Z`, `(z, 𝔞) = 1`,
```
𝒦 = ∑_{u,z} β(u,z) ∑_{b,c ≥ 1, (c,bz)=1} ψ(c/C) ψ(b/D) e(𝔞 u \overline{zb} / c)
```
is bounded by the sum over both signs and all dyadic frequency cells `P = 1/2, 1, 2, …`,
`P < (5C/(2D)) T_J`, `T_J = (8 J log x)²`, of the cell bound (1)
```
10^77 D Z √P (1+4Y₀)² [1 + max(|log(Y₀/4)|, |log(4Y₀)|) + log(3+4Y₀)]
  · [1 + max(1, C/(π√(AZ)))^{7/32}] √(1+P/Z)
  · ∑_{ν | A^∞, ν ≤ 2Y} τ(Aν)(Aν)^{7/64} √(1+Y/(νZ)) B_ν,     Y₀ = 4π√(APY)/(C√Z),
```
`B_ν² = ∑_z ∑_{(n,A)=1} |β(±νn, z)|²`, plus the zero frequency and Fourier tail (2)
`(15D/2) ∑ |β(u,z)| τ(A|u|) + 10⁴ C² x^{-J} ∑ |β(u,z)|`, where `A = |𝔞|`.

Its derivation (`kernel.md`): Poisson in `b`; Ramanujan bound at frequency `0`; `ψ̂` tail;
Kuznetsov at the cusps `∞, 1` (`SpectralData.kuznetsov_same/opp`); Cauchy–Schwarz in the two
coefficient columns; Hecke extraction of `Aν` (`hecke_*`, Kim–Sarnak, Deligne); the regular
large sieve and Lemma `dist-exceptional` with the weights `X_m = max(1,z/P)`,
`X_n = max(1,zν/Y)`; and the Bessel-transform bounds (`lit-dist.md`, Pascadi (3.18),
(3.25)–(3.27)), with total constant `< 6.4·10^75 < 10^77`.

* `Bump ψ` — the smooth majorant class of `spectral.md` (the convolution of boxes of widths
  `1/(2j(j+1))` with `1_{[3/4,9/4]}`): smooth, `= 1` on `[1,2]`, support in `[1/2,5/2]`,
  `0 ≤ ψ ≤ 1`, `‖ψ^{(j)}‖_∞ ≤ 4^j j!(j+1)!`.
* `KernelBound ψ` — **premise at the consumed level** (kernel.md (1)–(2)).
* `SpectralToKernelPremise` — the (unproved, class A + E) reduction
  `SpectralPremises → ∃ ψ, Bump ψ ∧ KernelBound ψ`.
-/

open Complex Finset

namespace GoldbachBelowTwo.Spectral

open scoped ContDiff

/-- The smooth majorant class of `spectral.md`. -/
structure Bump (ψ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  one_on : ∀ x, 1 ≤ x → x ≤ 2 → ψ x = 1
  supp : ∀ x, ψ x ≠ 0 → 1 / 2 ≤ x ∧ x ≤ 5 / 2
  nonneg : ∀ x, 0 ≤ ψ x
  le_one : ∀ x, ψ x ≤ 1
  deriv_bound : ∀ (j : ℕ) (x : ℝ),
    |iteratedDeriv j ψ x| ≤ 4 ^ j * (j.factorial : ℝ) * ((j + 1).factorial : ℝ)

/-- The kernel `𝒦` of `kernel.md`. Weights `β` on a finite set `Sβ` of pairs `(u, z)`. -/
noncomputable def kernelSum (ψ : ℝ → ℝ) (a : ℤ) (C D : ℝ) (Sβ : Finset (ℤ × ℕ))
    (β : ℤ × ℕ → ℂ) : ℂ :=
  ∑ uz ∈ Sβ, β uz * ∑ b ∈ Icc 1 ⌊5 * D / 2⌋₊, ∑ c ∈ Icc 1 ⌊5 * C / 2⌋₊,
    if c.Coprime (b * uz.2) then
      ((ψ (c / C) * ψ (b / D) : ℝ) : ℂ) *
        ePhase c ((a : ZMod c) * (uz.1 : ZMod c) * ((b * uz.2 : ℕ) : ZMod c)⁻¹)
    else 0

/-- `B_ν = (∑_{z} ∑_{(n,A)=1} |β(±νn, z)|²)^{1/2}` (the sign of `u` is fixed by the support). -/
noncomputable def Bnu (A ν : ℕ) (Sβ : Finset (ℤ × ℕ)) (β : ℤ × ℕ → ℂ) : ℝ :=
  Real.sqrt (∑ uz ∈ Sβ.filter (fun uz => (ν : ℤ) ∣ uz.1 ∧ (uz.1.natAbs / ν).Coprime A),
    ‖β uz‖ ^ 2)

/-- The cell bound `kernel.md` (1) for one sign and one frequency cell `(P, 2P]`. -/
noncomputable def kernelCell (A : ℕ) (Y Z C D P : ℝ) (Sβ : Finset (ℤ × ℕ))
    (β : ℤ × ℕ → ℂ) : ℝ :=
  let Y₀ := 4 * Real.pi * Real.sqrt (A * P * Y) / (C * Real.sqrt Z)
  10 ^ 77 * D * Z * Real.sqrt P * (1 + 4 * Y₀) ^ 2 *
    (1 + max |Real.log (Y₀ / 4)| |Real.log (4 * Y₀)| + Real.log (3 + 4 * Y₀)) *
    (1 + (max 1 (C / (Real.pi * Real.sqrt (A * Z)))) ^ (7 / 32 : ℝ)) * Real.sqrt (1 + P / Z) *
    ∑ ν ∈ (Icc 1 ⌊2 * Y⌋₊).filter (fun ν => ν.primeFactors ⊆ A.primeFactors),
      tauR (A * ν) * ((A * ν : ℕ) : ℝ) ^ (7 / 64 : ℝ) * Real.sqrt (1 + Y / (ν * Z)) *
        Bnu A ν Sβ β

/-- The complete majorant: both signs of `m`, all dyadic cells `P = 2^k/2 < (5C/(2D))T_J`,
plus the zero frequency and the Fourier tail (`kernel.md` (2)). -/
noncomputable def kernelMajorant (A : ℕ) (x J Y Z C D : ℝ) (Sβ : Finset (ℤ × ℕ))
    (β : ℤ × ℕ → ℂ) : ℝ :=
  let TJ := (8 * J * Real.log x) ^ 2
  let Pmax := 5 * C / (2 * D) * TJ
  2 * ∑ k ∈ (range (⌈Real.logb 2 (2 * Pmax)⌉₊ + 1)).filter (fun k => (2 : ℝ) ^ k / 2 < Pmax),
      kernelCell A Y Z C D ((2 : ℝ) ^ k / 2) Sβ β
  + 15 * D / 2 * ∑ uz ∈ Sβ, ‖β uz‖ * tauR (A * uz.1.natAbs)
  + 10 ^ 4 * C ^ 2 * x ^ (-J) * ∑ uz ∈ Sβ, ‖β uz‖

/-- **Premise (consumed level): the explicit Kloosterman-kernel bound**, `kernel.md` (1)–(2),
for the majorant `ψ`. -/
def KernelBound (ψ : ℝ → ℝ) : Prop :=
  ∀ (a : ℤ) (x J Y Z C D : ℝ) (sgn : ℤ) (Sβ : Finset (ℤ × ℕ)) (β : ℤ × ℕ → ℂ),
    a ≠ 0 → Real.exp 1 ≤ x → 1 ≤ J → 1 / 2 ≤ Y → 1 / 2 ≤ Z → 1 / 2 ≤ C → 1 / 2 ≤ D →
    (sgn = 1 ∨ sgn = -1) →
    (∀ uz ∈ Sβ, Y < |(uz.1 : ℝ)| ∧ |(uz.1 : ℝ)| ≤ 2 * Y ∧ Z < uz.2 ∧ (uz.2 : ℝ) ≤ 2 * Z ∧
      uz.2.Coprime a.natAbs ∧ 0 < sgn * uz.1) →
    ‖kernelSum ψ a C D Sβ β‖ ≤ kernelMajorant a.natAbs x J Y Z C D Sβ β

/-- The consumed spectral inputs of Prop. `dist-local`. -/
structure ConsumedSpectral : Prop where
  weil : WeilKloostermanBound
  kernel : ∃ ψ, Bump ψ ∧ KernelBound ψ

/-- **Residual (analytic reduction, not formalised):** the automorphic premises imply the
kernel bound. Contents (`kernel.md`, `spectral.md`, `regular-review.md`, `hecke.md`,
`lit-dist.md`): Poisson summation, `ψ̂` decay, the Ramanujan-sum bound, the Bessel-transform
estimates for the Kuznetsov transforms, Cauchy–Schwarz and the dyadic bookkeeping. Every step
is real analysis or finite arithmetic once `SpectralData` is given. -/
def SpectralToKernelPremise : Prop :=
  SpectralPremises → ∃ ψ, Bump ψ ∧ KernelBound ψ

theorem consumedSpectral_of (hS : SpectralPremises) (h : SpectralToKernelPremise) :
    ConsumedSpectral :=
  ⟨hS.weil, h hS⟩

end GoldbachBelowTwo.Spectral
