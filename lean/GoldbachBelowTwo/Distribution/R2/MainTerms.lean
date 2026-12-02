import GoldbachBelowTwo.Distribution.R2.Expand
import GoldbachBelowTwo.Distribution.DistLocalSplit

/-!
# R2, step 3: the common main term and the premise shape of the error bounds

Fix the outer modulus `q`; the inner moduli are `d_i = q s_i r_i`. With `h₀ = ∫ψ`:

* `Mgram` — the common main term: `S_main`, `S_cross` and the zero frequency of `S_cong`
  all equal it up to admissible error. It replaces the `m`-count
  `∑_m ψ(m/V) 1_{(m,d₁d₂)=1}` by `h₀ V φ(L)/L`, `L = lcm(d₁,d₂)`.
* `S3zero` — the Poisson zero frequency of `S_cong`: the `m`-count
  `∑_m ψ(m/V) 1_{n₁m ≡ N (d₁)} 1_{n₂m ≡ N (d₂)}` replaced by `h₀V/L` on the compatibility
  set `(n_i,d_i)=1`, `n₁ ≡ n₂ (gcd(d₁,d₂))` (necessity proved: `congr_compat`).

`ErrorMajorant σ κ c₀ A B err` is the uniform shape every residual error bound must have:
a list of *valid* classified monomials (`SpectralSplit.MonoTerm.Valid`) and a base threshold
such that on every admissible instance (`DistRanges`, `DistSequences` = `dist-aux` input)
`outerMoment · |err| ≤ (x (log x)^{-A})² · ∑ τ(log log x)`.

Residual premises of step (3) (stated, not proved):
* `SmoothingMainPremise ψ` (`S_main - Mgram`; medium.md S₁ "计数误差", divisor.md (10)):
  elementary — `∑_{k|m} ψ(m/V) - h₀V/k = O(‖ψ'‖₁)`, Möbius over coprimality.
* `CrossMainPremise ψ` (`S_cross - Mgram`; medium.md 2S'₂, divisor.md (5), (11), (12)):
  single-congruence counting (`congr_iff_class`), rough common factors, equal products.
* `VarianceMainPremise ψ` (`S3zero - Mgram ≥ 0`, the principal variance 𝒫; medium.md
  (1)–(3)): Parseval over characters mod `gcd(d₁,d₂)` and `dist-aux`
  (`DistSequences.α_interval`'s `AuxBound`) — the only place GRH enters.
-/

open Finset Real MeasureTheory

namespace GoldbachBelowTwo.Distribution.R2

open GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.SpectralSplit

/-- `h₀ = ∫ ψ`. -/
noncomputable def psiMass (ψ : ℝ → ℝ) : ℝ := ∫ t, ψ t

/-- The common (Gram) main term (restricted to `(q, N) = 1`). -/
noncomputable def Mgram (ψ : ℝ → ℝ) (N : ℕ) (U V Q S R : ℝ) (α γ₂ γ₃ : ℕ → ℝ) : ℝ :=
  ∑ q ∈ smoothQ N Q, ψ (q / Q) *
    ∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R, ∑ n₁ ∈ dyadic U, ∑ n₂ ∈ dyadic U,
      (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
        (mainInd n₁ (q * k₁.1 * k₁.2) * mainInd n₂ (q * k₂.1 * k₂.2) *
          (psiMass ψ * V * (Nat.totient (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)) : ℝ) /
            (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2) : ℝ)))

open Classical in
/-- The Poisson zero frequency of `S_cong` (restricted to `(q, N) = 1`). -/
noncomputable def S3zero (ψ : ℝ → ℝ) (N : ℕ) (U V Q S R : ℝ) (α γ₂ γ₃ : ℕ → ℝ) : ℝ :=
  ∑ q ∈ smoothQ N Q, ψ (q / Q) *
    ∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R, ∑ n₁ ∈ dyadic U, ∑ n₂ ∈ dyadic U,
      (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
        (if n₁.Coprime (q * k₁.1 * k₁.2) ∧ n₂.Coprime (q * k₂.1 * k₂.2) ∧
            n₁ ≡ n₂ [MOD Nat.gcd (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)]
          then psiMass ψ * V / (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2) : ℝ) else 0)

/-- The admissible parameter range of `DistLocalPremise`. -/
def AdmissibleParams (σ κ c₀ A B : ℝ) : Prop :=
  0 < σ ∧ σ < 1 / 100 ∧ 0 < κ ∧ κ ≤ σ / 100 ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 ≤ A ∧ 0 ≤ B

/-- An instance-dependent real quantity. -/
abbrev InstanceQty := ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) →
  (ℕ → ℝ) → ℝ

/-- **The uniform shape of a residual error bound** (normalised by the Cauchy factor). -/
def ErrorMajorant (σ κ c₀ A B : ℝ) (err : InstanceQty) : Prop :=
  ∃ (L : List MonoTerm) (tb : ℝ), (∀ τ ∈ L, τ.Valid) ∧
    ∀ (N : ℕ) (x U V Q S R : ℝ) (α β γ₁ γ₂ γ₃ : ℕ → ℝ),
      DistRanges σ κ c₀ N x U V Q S R → tb ≤ Real.log (Real.log x) → 1 < x →
      DistSequences N x U B (auxPrecision A B) α β γ₁ γ₂ γ₃ →
      outerMoment Q V B * |err N x U V Q S R α β γ₁ γ₂ γ₃| ≤
        (x * Real.log x ^ (-A)) ^ 2 * (L.map (fun τ => τ.eval (Real.log (Real.log x)))).sum

/-- **Residual (3a): `S_main ≈ Mgram`** (smoothing / counting error). -/
def SmoothingMainPremise (ψ : ℝ → ℝ) : Prop :=
  ∀ σ κ c₀ A B : ℝ, AdmissibleParams σ κ c₀ A B →
    ErrorMajorant σ κ c₀ A B (fun N _ U V Q S R α _ _ γ₂ γ₃ =>
      Smain ψ N U V Q S R α γ₂ γ₃ - Mgram ψ N U V Q S R α γ₂ γ₃)

/-- **Residual (3b): `S_cross ≈ Mgram`.** -/
def CrossMainPremise (ψ : ℝ → ℝ) : Prop :=
  ∀ σ κ c₀ A B : ℝ, AdmissibleParams σ κ c₀ A B →
    ErrorMajorant σ κ c₀ A B (fun N _ U V Q S R α _ _ γ₂ γ₃ =>
      Scross ψ N U V Q S R α γ₂ γ₃ - Mgram ψ N U V Q S R α γ₂ γ₃)

/-- **Residual (3c): the principal variance `S3zero - Mgram`** (uses `dist-aux`). -/
def VarianceMainPremise (ψ : ℝ → ℝ) : Prop :=
  ∀ σ κ c₀ A B : ℝ, AdmissibleParams σ κ c₀ A B →
    ErrorMajorant σ κ c₀ A B (fun N _ U V Q S R α _ _ γ₂ γ₃ =>
      S3zero ψ N U V Q S R α γ₂ γ₃ - Mgram ψ N U V Q S R α γ₂ γ₃)

end GoldbachBelowTwo.Distribution.R2
