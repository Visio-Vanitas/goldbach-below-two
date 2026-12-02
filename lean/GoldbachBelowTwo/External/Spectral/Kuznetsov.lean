import GoldbachBelowTwo.External.Spectral.Kloosterman

/-!
# Spectral data of `Γ₀(z)` at the cusps `∞` and `1` (spectral inputs, part 2)

Mathlib has no Maaß forms, no spectral decomposition of `L²(Γ₀(z)\ℍ)`, no Eisenstein
series at general cusps and no `K`-Bessel function. We therefore state the automorphic
inputs **abstractly**: a structure `SpectralData z` carries an (enumerated) orthonormal Hecke
eigenbasis of Maaß cusp forms, orthonormal bases of holomorphic cusp forms of each even
weight, and the Eisenstein coefficients at each singular cusp, *only through their Fourier
coefficients at the two cusps* `∞` and `1`, together with the facts about them that the
paper uses. The premise is `∀ z ≥ 1, Nonempty (SpectralData z)`.

Normalisations are those of Drappeau, *Sums of Kloosterman sums in arithmetic progressions,
and the error term in the dispersion method*, Proc. LMS 114 (2017), arXiv 1504.05549, §4.1,
with trivial character (`κ = 0`, `q₀ = 1`), level `q = z`:
`u_f(σ_𝔞 w) = ∑_{n≠0} ρ_{f𝔞}(n) W_{0,it_f}(4π|n|y) e(nx)`, `W_{0,it}(4πy) = 2√y K_{it}(2πy)`.
Chan's / the paper's coefficient `R_{f,𝔠}(m)` (Fourier factor `√y K_{it}(2π|m|y) e(mv)`) is
therefore `R = 2√|m| ρ` (`kernel.md`: "√mn times two Drappeau coefficients is our product
divided by 4").

Fields (all **external**, cited):
* `kuznetsov_same`, `kuznetsov_opp` — Drappeau **Lemma 4.5**, eqs. (4.13)–(4.19), for the
  cusp pair `(𝔞,𝔟) = (∞,1)`, scaling matrices `σ_∞ = 1`, `σ₁ = (√z,0;√z,1/√z)` (Drappeau
  Lemma 4.3 with `r = z, s = 1`), restricted to smooth test functions with compact support
  in `(0,∞)`. The opposite-sign formula has no holomorphic term; the first coefficient is
  conjugated and the second index is negative.
* `hecke_maass`, `hecke_holo`, `hecke_eis` — good Hecke operators `T_m`, `(m,z)=1`, at the
  cusp `1` (they commute with the Fricke involution; `hecke.md`). For Eisenstein series the
  operator-norm form on the vector of cusp coefficients.
* `kimSarnak_exc`, `kimSarnak_hecke` — Kim–Sarnak (J. AMS 16 (2003), Appendix 2):
  `θ ≤ 7/64`, i.e. exceptional `t_f = iν` has `|ν| ≤ 7/64`, and `|λ_f(m)| ≤ τ(m) m^{7/64}`.
* `deligne_holo` — Deligne: `|λ_f(m)| ≤ τ(m)` for holomorphic Hecke eigenforms.
* `regular_large_sieve` — the regular-spectrum large sieve with the paper's constant
  `4·10^8 T²(1+M/z)` (`distribution.tex` before the proof of Prop. `dist-local`;
  `spectral.md` (4), `regular-review.md`), converted to Drappeau normalisation.
* `exceptional_bessel` — the Bessel inequality for the projected seed in the proof of Lemma
  `dist-exceptional` (unfolding at either cusp + multiplicity `1 + 3/(z y₀)`).

**Proved here:** `distExceptional_of_bessel` — Lemma `dist-exceptional` (the `60000` bound)
from `exceptional_bessel` and the `K`-Bessel lower bound
`∫_{1/8}^{1/4} K_ν(2πt/X) dt/t ≥ (log 2) e^{-πe/2} X^ν / 2`; and the numerical facts
`e^{-πe/2}/2 > 1/200`, `40000/log 2 < 60000`.
-/

open Complex MeasureTheory Finset
open scoped ContDiff

namespace GoldbachBelowTwo.Spectral

/-! ### Bessel functions and the Kuznetsov transforms -/

/-- `K_ν(x) = ∫₀^∞ e^{-x cosh u} cosh(νu) du` (DLMF 10.32.9), for `x > 0`. -/
noncomputable def besselK (ν : ℂ) (x : ℝ) : ℂ :=
  ∫ u in Set.Ioi (0 : ℝ), ((Real.exp (-x * Real.cosh u) : ℝ) : ℂ) * Complex.cosh (ν * u)

/-- Kuznetsov test functions: smooth, compactly supported in `(0, ∞)`. -/
structure KuzTest (φ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  pos : ∀ x, φ x ≠ 0 → 0 < x

/-- `φ̇(k) = 4 i^k ∫₀^∞ J_{k-1}(x) φ(x) dx/x` (Drappeau (4.9)). -/
noncomputable def holoTransform (φ : ℝ → ℂ) (k : ℕ) : ℂ :=
  4 * I ^ k * ∫ x in Set.Ioi (0 : ℝ), besselJ ((k : ℂ) - 1) x * φ x / x

/-- The right side of Drappeau (4.10) for `κ = 0`, before removing the singularity at 0. -/
noncomputable def plusTransformRaw (φ : ℝ → ℂ) (t : ℂ) : ℂ :=
  2 * Real.pi * I / Complex.sinh (Real.pi * t) *
    ∫ x in Set.Ioi (0 : ℝ), (besselJ (2 * I * t) x - besselJ (-2 * I * t) x) * φ x / x

/-- `φ̃(t)` (Drappeau (4.10), `κ = 0`), extended by continuity to `t = 0`. -/
noncomputable def plusTransform (φ : ℝ → ℂ) (t : ℂ) : ℂ :=
  if t = 0 then Filter.limUnder (nhdsWithin (0 : ℂ) {0}ᶜ) (plusTransformRaw φ) else plusTransformRaw φ t

/-- `φ̌(t) = 8 cosh(πt) ∫₀^∞ K_{2it}(x) φ(x) dx/x` (Drappeau (4.11), `κ = 0`). -/
noncomputable def minusTransform (φ : ℝ → ℂ) (t : ℂ) : ℂ :=
  8 * Complex.cosh (Real.pi * t) * ∫ x in Set.Ioi (0 : ℝ), besselK (2 * I * t) x * φ x / x

/-! ### Spectral data -/

/-- The two cusps used: `∞` and `1`. -/
inductive Cusp
  | inf
  | one
  deriving DecidableEq

/-- `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * (x : ℂ))

/-- `S_{∞,1}(m,n;c√z)` as a function of `c : ℕ` (zero at `c = 0`). -/
noncomputable def klInfOne (z : ℕ) (m n : ℤ) (c : ℕ) : ℂ :=
  if h : c = 0 then 0 else @kloostermanInfOne z m n c ⟨h⟩

/-- The geometric (Kloosterman) side of Kuznetsov at `(∞,1)`:
term `c ↦ 1_{(c,z)=1} (c√z)⁻¹ S_{∞,1}(m, ±n; c√z) φ(4π√(mn)/(c√z))`. -/
noncomputable def kuzGeomTerm (z : ℕ) (φ : ℝ → ℂ) (m n : ℤ) (c : ℕ) : ℂ :=
  if 0 < c ∧ c.Coprime z then
    (1 / ((c : ℝ) * Real.sqrt z) : ℝ) * klInfOne z m n c *
      φ (4 * Real.pi * Real.sqrt ((m.natAbs : ℝ) * n.natAbs) / ((c : ℝ) * Real.sqrt z))
  else 0

/-- `τ(m)` as a real number. -/
noncomputable def tauR (m : ℕ) : ℝ := (m.divisors.card : ℝ)

/-- **Spectral data for `Γ₀(z)`, trivial character, at the cusps `∞, 1`.** See the module
docstring for the citations of each field. Maaß forms are enumerated by `ℕ` (the cuspidal
spectrum is infinite). -/
structure SpectralData (z : ℕ) where
  /-- spectral parameters `t_j` (`λ_j = 1/4 + t_j²`) of an orthonormal Hecke eigenbasis of
  Maaß cusp forms (old forms included) -/
  t : ℕ → ℂ
  /-- Maaß coefficients `ρ_{j𝔠}(n)`, `n ≠ 0` -/
  ρ : ℕ → Cusp → ℤ → ℂ
  /-- Hecke eigenvalues `λ_j(m)`, `(m,z) = 1` -/
  lam : ℕ → ℕ → ℂ
  /-- dimension of the space of holomorphic cusp forms of weight `k` -/
  dimH : ℕ → ℕ
  /-- holomorphic coefficients `ρ_{f𝔠}(n)`, `n ≥ 1` (Drappeau (4.7)) -/
  ρH : (k : ℕ) → Fin (dimH k) → Cusp → ℕ → ℂ
  lamH : (k : ℕ) → Fin (dimH k) → ℕ → ℂ
  /-- number of singular cusps (Eisenstein series) -/
  nE : ℕ
  /-- Eisenstein coefficients `ρ_{𝔡𝔠}(n,t)` -/
  ρE : Fin nE → Cusp → ℤ → ℝ → ℂ
  /-- Local `L²` membership of Eisenstein Fourier coefficients on compact intervals `[-T, T]`. -/
  ρE_localL2 : ∀ (d : Fin nE) (𝔠 : Cusp) (m : ℤ) (T : ℝ),
    0 ≤ T → MeasureTheory.MemLp (ρE d 𝔠 m) 2 (MeasureTheory.volume.restrict (Set.Icc (-T) T))
  /-- `t_j ∈ ℝ ∪ i[-1/2,1/2]` -/
  t_range : ∀ j, (t j).im = 0 ∨ ((t j).re = 0 ∧ |(t j).im| ≤ 1 / 2)
  /-- **Kuznetsov, same sign** (Drappeau (4.13), `𝔞 = ∞`, `𝔟 = 1`). -/
  kuznetsov_same : ∀ φ : ℝ → ℂ, KuzTest φ → ∀ m n : ℕ, 0 < m → 0 < n →
    let w : ℂ := (Real.sqrt ((m : ℝ) * n) : ℂ)
    let M := fun j => plusTransform φ (t j) * w / Complex.cosh (Real.pi * t j) *
      (starRingEnd ℂ) (ρ j Cusp.inf m) * ρ j Cusp.one n
    let Hk := fun k : ℕ => if 0 < k ∧ Even k then
      ∑ f : Fin (dimH k), holoTransform φ k * (Real.Gamma k : ℂ) * w *
        (starRingEnd ℂ) (ρH k f Cusp.inf m) * ρH k f Cusp.one n else 0
    let Ed := fun (d : Fin nE) (s : ℝ) => (1 / (4 * Real.pi) : ℝ) *
      (plusTransform φ s * w / Complex.cosh (Real.pi * s) *
        (starRingEnd ℂ) (ρE d Cusp.inf m s) * ρE d Cusp.one n s)
    Summable M ∧ Summable Hk ∧ (∀ d, Integrable (Ed d)) ∧
      HasSum (kuzGeomTerm z φ m n) ((∑' k, Hk k) + (∑ d, ∫ s, Ed d s) + (∑' j, M j))
  /-- **Kuznetsov, opposite sign** (Drappeau (4.14), (4.18), (4.19)). -/
  kuznetsov_opp : ∀ φ : ℝ → ℂ, KuzTest φ → ∀ m n : ℕ, 0 < m → 0 < n →
    let w : ℂ := (Real.sqrt ((m : ℝ) * n) : ℂ)
    let M := fun j => minusTransform φ (t j) * w / Complex.cosh (Real.pi * t j) *
      (starRingEnd ℂ) (ρ j Cusp.inf m) * ρ j Cusp.one (-(n : ℤ))
    let Ed := fun (d : Fin nE) (s : ℝ) => (1 / (4 * Real.pi) : ℝ) *
      (minusTransform φ s * w / Complex.cosh (Real.pi * s) *
        (starRingEnd ℂ) (ρE d Cusp.inf m s) * ρE d Cusp.one (-(n : ℤ)) s)
    Summable M ∧ (∀ d, Integrable (Ed d)) ∧
      HasSum (kuzGeomTerm z φ m (-(n : ℤ))) ((∑ d, ∫ s, Ed d s) + (∑' j, M j))
  /-- Hecke relation at the cusp `1` (Fricke-translated coefficients `e(-n/z) R₁(n)`). -/
  hecke_maass : ∀ j (m : ℕ) (n : ℤ), 0 < m → m.Coprime z → m.Coprime n.natAbs → n ≠ 0 →
    e (-((m : ℝ) * n) / z) * (Real.sqrt ((m : ℝ) * n.natAbs) : ℂ) * ρ j Cusp.one (m * n) =
      lam j m * (e (-(n : ℝ) / z) * (Real.sqrt (n.natAbs : ℝ) : ℂ) * ρ j Cusp.one n)
  hecke_holo : ∀ k f (m n : ℕ), 0 < m → 0 < n → m.Coprime z → m.Coprime n →
    e (-((m : ℝ) * n) / z) * (Real.sqrt ((m : ℝ) * n) : ℂ) * ρH k f Cusp.one (m * n) =
      lamH k f m * (e (-(n : ℝ) / z) * (Real.sqrt (n : ℝ) : ℂ) * ρH k f Cusp.one n)
  /-- Hecke operators on the continuous spectrum: operator-norm form (`hecke.md`). -/
  hecke_eis : ∀ (m : ℕ) (s : ℝ), 0 < m → m.Coprime z → ∃ Λ : Fin nE → Fin nE → ℂ,
    (∀ v : Fin nE → ℂ, ∑ d, ‖∑ d', Λ d d' * v d'‖ ^ 2 ≤ tauR m ^ 2 * ∑ d, ‖v d‖ ^ 2) ∧
    ∀ (n : ℤ), n ≠ 0 → m.Coprime n.natAbs → ∀ d,
      e (-((m : ℝ) * n) / z) * (Real.sqrt ((m : ℝ) * n.natAbs) : ℂ) * ρE d Cusp.one (m * n) s =
        ∑ d', Λ d d' * (e (-(n : ℝ) / z) * (Real.sqrt (n.natAbs : ℝ) : ℂ) * ρE d' Cusp.one n s)
  /-- **Kim–Sarnak**, exceptional eigenvalues: `t_j = iν` with `|ν| ≤ 7/64`. -/
  kimSarnak_exc : ∀ j, (t j).re = 0 → |(t j).im| ≤ 7 / 64
  /-- **Kim–Sarnak**, Hecke eigenvalues: `|λ_j(m)| ≤ τ(m) m^{7/64}`, `(m,z)=1`. -/
  kimSarnak_hecke : ∀ j (m : ℕ), 0 < m → m.Coprime z →
    ‖lam j m‖ ≤ tauR m * (m : ℝ) ^ (7 / 64 : ℝ)
  /-- **Deligne**: `|λ_f(m)| ≤ τ(m)` for holomorphic Hecke eigenforms, `(m,z)=1`. -/
  deligne_holo : ∀ k f (m : ℕ), 0 < m → m.Coprime z → ‖lamH k f m‖ ≤ tauR m
  /-- **Regular-spectrum large sieve** (paper: `4·10^8 T²(1+M/z)` in Chan's normalisation;
  here converted with `R = 2√|m| ρ`, Chan's holomorphic weight `1/(2π)` = Drappeau's
  `Γ(k)·2`, continuous weight `dt/π`). Stated for every finite set of Maaß indices with real
  `|t_j| ≤ T`, so no summability is needed. `b` is supported on `bs ⊆ {M < |m| ≤ 2M}`, one
  sign. -/
  regular_large_sieve : ∀ (𝔠 : Cusp) (T M : ℝ) (bs : Finset ℤ) (b : ℤ → ℂ) (J : Finset ℕ),
    1 ≤ T → 1 / 2 ≤ M →
    (∀ m ∈ bs, M < |(m : ℝ)| ∧ |(m : ℝ)| ≤ 2 * M) →
    ((∀ m ∈ bs, 0 < m) ∨ (∀ m ∈ bs, m < 0)) →
    (∀ j ∈ J, (t j).im = 0 ∧ |(t j).re| ≤ T) →
    ∑ j ∈ J, 4 / ‖Complex.cosh (Real.pi * t j)‖ *
        ‖∑ m ∈ bs, b m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * ρ j 𝔠 m‖ ^ 2 +
      ∑ k ∈ (Finset.range (⌊T⌋₊ + 2)).filter (fun k => 0 < k ∧ Even k),
        2 * Real.Gamma k * ∑ f : Fin (dimH k),
          ‖∑ m ∈ bs.filter (fun m => 0 < m),
            b m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * ρH k f 𝔠 m.natAbs‖ ^ 2 +
      ∑ d : Fin nE, ∫ s in (-T)..T, 4 / Real.pi *
        ‖∑ m ∈ bs, b m * (Real.sqrt (m.natAbs : ℝ) : ℂ) * ρE d 𝔠 m s‖ ^ 2
      ≤ 4 * 10 ^ 8 * T ^ 2 * (1 + M / z) * ∑ m ∈ bs, ‖b m‖ ^ 2
  /-- **Bessel inequality for the exceptional spectrum** (unfolding the seed
  `√y ∑ b̄_m e(mv) 1_{[1/8,1/4]}(|m|Xy)` at the cusp `𝔠`, multiplicity `1 + 48MX/z`):
  `∑_{exc} |I_j(X)|² |∑ b_m R_j(m)|² ≤ (1 + 48MX/z) log 2 ∑|b_m|²`, where
  `R_j(m) = 2√|m|ρ_j(m)` and `I_j(X) = ∫_{1/8}^{1/4} K_{ν_j}(2πt/X) dt/t`. -/
  exceptional_bessel : ∀ (𝔠 : Cusp) (X M : ℝ) (bs : Finset ℤ) (b : ℤ → ℂ) (J : Finset ℕ),
    1 ≤ X → 1 / 2 ≤ M →
    (∀ m ∈ bs, M < |(m : ℝ)| ∧ |(m : ℝ)| ≤ 2 * M) →
    ((∀ m ∈ bs, 0 < m) ∨ (∀ m ∈ bs, m < 0)) →
    (∀ j ∈ J, (t j).re = 0 ∧ (t j).im ≠ 0) →
    ∑ j ∈ J, ‖∫ s in (1 / 8 : ℝ)..(1 / 4), besselK ((|(t j).im| : ℝ) : ℂ) (2 * Real.pi * s / X) / s‖ ^ 2 *
        ‖∑ m ∈ bs, b m * (2 * Real.sqrt (m.natAbs : ℝ) : ℂ) * ρ j 𝔠 m‖ ^ 2
      ≤ (1 + 48 * M * X / z) * Real.log 2 * ∑ m ∈ bs, ‖b m‖ ^ 2

/-- **The automorphic premises**: Weil–Estermann, and spectral data for every level. -/
structure SpectralPremises : Prop where
  weil : WeilKloostermanBound
  data : ∀ z : ℕ, 0 < z → Nonempty (SpectralData z)

/-! ### Lemma `dist-exceptional` from the Bessel inequality (proved) -/

/-- `e^{-πe/2}/2 > 1/200`. -/
theorem exp_neg_pi_e_half : (1 : ℝ) / 200 < Real.exp (-(Real.pi * Real.exp 1 / 2)) / 2 := by
  have hpi := Real.pi_lt_d2
  have he := Real.exp_one_lt_d9
  have h1 : Real.pi * Real.exp 1 / 2 < 43 / 10 := by
    have := mul_lt_mul hpi he.le (Real.exp_pos 1) (by norm_num)
    norm_num at this ⊢; linarith
  -- `e^{4.3} < 100`: `e^{4.3} = e^4 · e^{0.3}`, `e < 2.7183`, `e^{0.3} ≤ 1/(1-0.3)`
  have h2 : Real.exp (43 / 10) < 100 := by
    have e4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have e4' : Real.exp 4 < 2.7182818286 ^ 4 := by
      rw [e4]; exact pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    have e03 : Real.exp (3 / 10) ≤ 10 / 7 := by
      have := Real.exp_bound_div_one_sub_of_interval' (x := 3 / 10) (by norm_num) (by norm_num)
      norm_num at this ⊢; linarith
    have : Real.exp (43 / 10) = Real.exp 4 * Real.exp (3 / 10) := by
      rw [← Real.exp_add]; norm_num
    rw [this]
    calc Real.exp 4 * Real.exp (3 / 10) ≤ 2.7182818286 ^ 4 * (10 / 7) :=
          mul_le_mul e4'.le e03 (Real.exp_pos _).le (by norm_num)
      _ < 100 := by norm_num
  have h3 : Real.exp (-(43 / 10)) < Real.exp (-(Real.pi * Real.exp 1 / 2)) :=
    Real.exp_lt_exp.2 (by linarith)
  have h4 : (1 : ℝ) / 100 < Real.exp (-(43 / 10)) := by
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]; norm_num; linarith
  linarith

/-- `40000/log 2 < 60000`. -/
theorem forty_thousand_div_log_two : 40000 / Real.log 2 < 60000 := by
  have := Real.log_two_gt_d9
  rw [div_lt_iff₀ (by linarith)]; linarith

/-- **Lemma `dist-exceptional`** (finite step). If the Bessel inequality holds and every
common factor satisfies `|I_j| ≥ (log 2) e^{-πe/2} X^{ν_j}/2`, then
`∑ X^{2ν_j}|∑ b_m R_j(m)|² ≤ 60000(1+48MX/z)∑|b_m|²`. Stated for abstract finite families:
`I j` is the common factor, `S j = ∑ b_m R_j(m)`, `ν j` the exceptional parameter. -/
theorem distExceptional_of_bessel {ι : Type*} (J : Finset ι) (I S : ι → ℂ) (ν : ι → ℝ)
    {X M z B2 : ℝ} (hX : 1 ≤ X) (hB2 : 0 ≤ B2) (hz : 0 < z) (hM : 0 ≤ M)
    (hbessel : ∑ j ∈ J, ‖I j‖ ^ 2 * ‖S j‖ ^ 2 ≤ (1 + 48 * M * X / z) * Real.log 2 * B2)
    (hI : ∀ j ∈ J, Real.log 2 * Real.exp (-(Real.pi * Real.exp 1 / 2)) * X ^ ν j / 2 ≤ ‖I j‖) :
    ∑ j ∈ J, X ^ (2 * ν j) * ‖S j‖ ^ 2 ≤ 60000 * (1 + 48 * M * X / z) * B2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc := exp_neg_pi_e_half
  have hpt : ∀ j ∈ J, X ^ (2 * ν j) * ‖S j‖ ^ 2 ≤
      40000 / Real.log 2 ^ 2 * (‖I j‖ ^ 2 * ‖S j‖ ^ 2) := by
    intro j hj
    have hXν : 0 < X ^ ν j := Real.rpow_pos_of_pos (by linarith) _
    have h1 : Real.log 2 * X ^ ν j / 200 ≤ ‖I j‖ := by
      refine le_trans ?_ (hI j hj)
      have : Real.log 2 * X ^ ν j / 200 = Real.log 2 * X ^ ν j * (1 / 200) := by ring
      rw [this, show Real.log 2 * Real.exp (-(Real.pi * Real.exp 1 / 2)) * X ^ ν j / 2 =
        Real.log 2 * X ^ ν j * (Real.exp (-(Real.pi * Real.exp 1 / 2)) / 2) by ring]
      exact mul_le_mul_of_nonneg_left hc.le (by positivity)
    have h2 : (Real.log 2 * X ^ ν j / 200) ^ 2 ≤ ‖I j‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have hX2 : X ^ (2 * ν j) = (X ^ ν j) ^ 2 := by
      rw [mul_comm, Real.rpow_mul (by linarith)]; norm_cast
    rw [hX2]
    have hS : 0 ≤ ‖S j‖ ^ 2 := by positivity
    have : (X ^ ν j) ^ 2 = 40000 / Real.log 2 ^ 2 * (Real.log 2 * X ^ ν j / 200) ^ 2 := by
      field_simp; ring
    rw [this, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul_of_nonneg_right h2 hS
  have hfac : 0 ≤ 1 + 48 * M * X / z := by positivity
  calc ∑ j ∈ J, X ^ (2 * ν j) * ‖S j‖ ^ 2
      ≤ ∑ j ∈ J, 40000 / Real.log 2 ^ 2 * (‖I j‖ ^ 2 * ‖S j‖ ^ 2) := Finset.sum_le_sum hpt
    _ = 40000 / Real.log 2 ^ 2 * ∑ j ∈ J, ‖I j‖ ^ 2 * ‖S j‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ 40000 / Real.log 2 ^ 2 * ((1 + 48 * M * X / z) * Real.log 2 * B2) :=
        mul_le_mul_of_nonneg_left hbessel (by positivity)
    _ = 40000 / Real.log 2 * ((1 + 48 * M * X / z) * B2) := by field_simp
    _ ≤ 60000 * ((1 + 48 * M * X / z) * B2) :=
        mul_le_mul_of_nonneg_right forty_thousand_div_log_two.le (mul_nonneg hfac hB2)
    _ = 60000 * (1 + 48 * M * X / z) * B2 := by ring

/-- **Lemma `dist-exceptional`** for the spectral data, given the `K`-Bessel lower bound
(a real-analysis fact, `distribution.tex` proof of the lemma: restrict the `u`-integral of
`K_ν` to `[log X, log X + 1]`). -/
theorem SpectralData.distExceptional {z : ℕ} (D : SpectralData z) (hz : 0 < z) (𝔠 : Cusp)
    (X M : ℝ) (bs : Finset ℤ) (b : ℤ → ℂ) (J : Finset ℕ) (hX : 1 ≤ X) (hM : 1 / 2 ≤ M)
    (hbs : ∀ m ∈ bs, M < |(m : ℝ)| ∧ |(m : ℝ)| ≤ 2 * M)
    (hsign : (∀ m ∈ bs, 0 < m) ∨ (∀ m ∈ bs, m < 0))
    (hJ : ∀ j ∈ J, (D.t j).re = 0 ∧ (D.t j).im ≠ 0)
    (hK : ∀ j ∈ J, Real.log 2 * Real.exp (-(Real.pi * Real.exp 1 / 2)) * X ^ |(D.t j).im| / 2 ≤
      ‖∫ s in (1 / 8 : ℝ)..(1 / 4), besselK ((|(D.t j).im| : ℝ) : ℂ) (2 * Real.pi * s / X) / s‖) :
    ∑ j ∈ J, X ^ (2 * |(D.t j).im|) *
        ‖∑ m ∈ bs, b m * (2 * Real.sqrt (m.natAbs : ℝ) : ℂ) * D.ρ j 𝔠 m‖ ^ 2
      ≤ 60000 * (1 + 48 * M * X / z) * ∑ m ∈ bs, ‖b m‖ ^ 2 :=
  distExceptional_of_bessel J _ _ (fun j => |(D.t j).im|) hX (by positivity)
    (by exact_mod_cast hz) (by linarith)
    (D.exceptional_bessel 𝔠 X M bs b J hX hM hbs hsign hJ) hK

end GoldbachBelowTwo.Spectral
