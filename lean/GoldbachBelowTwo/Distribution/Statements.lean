import GoldbachBelowTwo.Distribution.RoughSW
import GoldbachBelowTwo.Distribution.Threshold
import GoldbachBelowTwo.Core.SingularSeries
import GoldbachBelowTwo.Sieve.BuchstabFunctions

/-!
# Precise statements of the distribution estimates of §3.1–3.2

Everything here is a `Prop` (a statement), never assumed globally. Unproved ones are named
`…Premise` / `…Statement` and are meant to be taken as hypotheses. Proved reductions are
`theorem`s.

| Lean name | paper | status |
|---|---|---|
| `DistLocalPremise` | Prop. `dist-local` (Chan Prop. 3.2, effective) | premise (spectral, external + finite) |
| `BSLemma3Premise` | Bordignon–Starichkova Lemma 3 (GRH) | premise; superseded by k2 GRH theorem |
| `TransferPPStatement deepColumn` | Lemma `transfer-pp`, deep column | premise |
| `TransferEulerStatement` | Lemma `transfer-euler` | premise (main part) |
| `transferEuler_requestedCutoff_upper/lower` | Lemma `transfer-euler`, cutoff clause | **proved** from the main part |
| `upperCost_eq` | "costs `4/ℓ`" | **proved** |
-/

open Finset Real

namespace GoldbachBelowTwo.Distribution

/-! ## Prop. `dist-local` -/

/-- `ϑ = 7/32` (Kim–Sarnak exponent `7/64`, doubled). -/
noncomputable def θKS : ℝ := 7 / 32

/-- The integers in the dyadic range `[Y, 2Y)`. -/
noncomputable def dyadic (Y : ℝ) : Finset ℕ := Finset.Ico ⌈Y⌉₊ ⌈2 * Y⌉₊

/-- The range conditions (`dist-ranges-a`)–(`dist-ranges-b`) together with the local-residue
condition `c₀ x ≤ N ≤ x^{1+κ}`, `x = UV`. -/
structure DistRanges (σ κ c₀ N x U V Q S R : ℝ) : Prop where
  hx : x = U * V
  hc₀ : c₀ * x ≤ N
  hN : N ≤ x ^ (1 + κ)
  a1 : Q < U * x ^ (-σ)
  a2 : U ^ 2 * S * R ^ 2 < x ^ (1 - 8 * σ)
  b1 : N ^ θKS * U * Q * S ^ 5 * R ^ 2 < x ^ (2 - 15 * σ)
  b2 : U ^ (1 + 2 * θKS) * Q * S ^ (5 - 2 * θKS) * R ^ (2 + 2 * θKS) < x ^ (2 - 15 * σ)

open Classical in
/-- The convolution (`dist-convolution`). -/
noncomputable def localConvolution (N : ℕ) (U V Q S R : ℝ) (α β γ₁ γ₂ γ₃ : ℕ → ℝ) : ℝ :=
  ∑ q ∈ dyadic Q, ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, γ₁ q * γ₂ s * γ₃ r *
    ∑ n ∈ dyadic U, ∑ m ∈ dyadic V, α n * β m *
      ((if n * m ≡ N [MOD q * s * r] then 1 else 0)
        - (if (n * m).Coprime (q * s * r) then 1 else 0) / (Nat.totient (q * s * r) : ℝ))

/-- The precision of (`dist-aux`) required at local accuracy `A` and divisor exponent `B`
(`distribution.tex`, "Here are the numerical substitutions"):
`j_β = A+20+2^{5(2B+4)}+2^{30}+2^{B+2}`, `p = 4(A+B j_β+25)+40`, `b = 17p+8840`. -/
noncomputable def auxPrecision (A B : ℝ) : ℝ :=
  let jβ := A + 20 + (2 : ℝ) ^ (5 * (2 * B + 4)) + 2 ^ (30 : ℝ) + (2 : ℝ) ^ (B + 2)
  let p := 4 * (A + B * jβ + 25) + 40
  17 * p + 8840

/-- The hypotheses on the five sequences in Prop. `dist-local`. The short sequence `α` is
one-bounded, supported on an interval `[A₀, B₀) ⊂ [U, 2U]`, `x^{1/(log log x)^3}`-rough, and
satisfies (`dist-aux`) at exponent `b`; `|β_m| ≤ τ(m)^B`; each `γᵢ` is one-bounded and
supported on integers coprime to `N`. -/
structure DistSequences (N : ℕ) (x U B b : ℝ) (α β γ₁ γ₂ γ₃ : ℕ → ℝ) : Prop where
  α_bound : ∀ n, |α n| ≤ 1
  α_interval : ∃ A₀ B₀ : ℕ, U ≤ A₀ ∧ (B₀ : ℝ) ≤ 2 * U + 1 ∧ ∀ n, α n ≠ 0 → A₀ ≤ n ∧ n < B₀ ∧
    AuxBound (Finset.Ico A₀ B₀) α U x b (fun _ => True)
  α_rough : ∀ n, α n ≠ 0 → RoughAbove (x ^ (1 / (Real.log (Real.log x)) ^ 3)) n
  β_bound : ∀ m, |β m| ≤ tau m ^ B
  γ₁_bound : ∀ n, |γ₁ n| ≤ 1
  γ₂_bound : ∀ n, |γ₂ n| ≤ 1
  γ₃_bound : ∀ n, |γ₃ n| ≤ 1
  γ₁_cop : ∀ n, γ₁ n ≠ 0 → n.Coprime N
  γ₂_cop : ∀ n, γ₂ n ≠ 0 → n.Coprime N
  γ₃_cop : ∀ n, γ₃ n ≠ 0 → n.Coprime N

/-- Prop. `dist-local` with an explicit local threshold `t₀` (on `log log x`). -/
def DistLocalStatement (σ κ c₀ A B t₀ : ℝ) : Prop :=
  ∀ (N : ℕ) (x U V Q S R : ℝ) (α β γ₁ γ₂ γ₃ : ℕ → ℝ),
    DistRanges σ κ c₀ N x U V Q S R → t₀ ≤ Real.log (Real.log x) →
    DistSequences N x U B (auxPrecision A B) α β γ₁ γ₂ γ₃ →
    |localConvolution N U V Q S R α β γ₁ γ₂ γ₃| ≤ x * (Real.log x) ^ (-A)

/-- **Premise (Prop. `dist-local`).** For `0 < σ < 1/100`, `0 < κ ≤ σ/100`, `0 < c₀ ≤ 1` and
every `A, B ≥ 0` there is a local threshold. (The explicit `t₀` is the maximum of the four
monomial thresholds of `medium.md` (11), proved in `Threshold.lean`, of `100/σ`, and of the
`dist-rough-sw` threshold; the monomial list itself is not yet transcribed.) Inputs:
Kuznetsov at the cusps `∞, 1` of `Γ₀(z)` (Drappeau Lemma 4.5), Kim–Sarnak, Deligne/Weil
Kloosterman bound — external citations — plus finite inequalities. -/
def DistLocalPremise : Prop :=
  ∀ σ κ c₀ A B : ℝ, 0 < σ → σ < 1 / 100 → 0 < κ → κ ≤ σ / 100 → 0 < c₀ → c₀ ≤ 1 →
    0 ≤ A → 0 ≤ B → ∃ t₀ : ℝ, DistLocalStatement σ κ c₀ A B t₀

/-! ## Bordignon–Starichkova, Lemma 3 (GRH) -/

open Classical in
/-- `π(X; d, a)`. -/
noncomputable def primeCountAP (X : ℝ) (d a : ℕ) : ℕ :=
  ((Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≡ a [MOD d])).card

/-- Bordignon–Starichkova (arXiv 2211.08844v1), Lemma 3, with their numerical evaluation
`q_G(X₂) ≤ 0.640` for `X₂ ≥ 4·10^18`, for some normalisation `li = c + ∫₂ˣ dt/log t`
(only differences of `li` are used, so the offset `c = li(2)` is left existential). -/
def BSLemma3Premise : Prop :=
  DirichletZeroTheorem → ∃ c : ℝ, ∀ (X₂ X : ℝ) (d a : ℕ), 4 * 10 ^ 18 ≤ X₂ → X₂ ≤ X →
    3 ≤ d → (d : ℝ) ≤ Real.sqrt X₂ → a.Coprime d →
    |(primeCountAP X d a : ℝ) - (c + ∫ t in (2 : ℝ)..X, 1 / Real.log t) / (Nat.totient d : ℝ)|
      ≤ (640 / 1000) * Real.sqrt X * Real.log X

/-! ## Lemma `transfer-pp` -/

/-- A region in logarithmic coordinates with one-sided affine walls
`∑ aᵢ log tᵢ < c log N` (largest slope normalised to one). -/
structure LogRegion (k : ℕ) where
  walls : List ((Fin k → ℝ) × ℝ)

/-- Membership of an ordered tuple in a `LogRegion`. -/
def LogRegion.mem {k : ℕ} (R : LogRegion k) (N : ℕ) (t : Fin k → ℕ) : Prop :=
  ∀ w ∈ R.walls, ∑ i, w.1 i * Real.log (t i) < w.2 * Real.log N

/-- One tensor atom of a modulus coefficient: `c · (γ₁ * γ₂ * γ₃)(d)` with dyadic lengths. -/
structure ModAtom where
  c : ℝ
  γ₁ : ℕ → ℝ
  γ₂ : ℕ → ℝ
  γ₃ : ℕ → ℝ
  Q : ℝ
  S : ℝ
  R : ℝ

/-- Triple Dirichlet convolution `(γ₁ * γ₂ * γ₃)(d)`. -/
noncomputable def tripleConv (γ₁ γ₂ γ₃ : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ qe ∈ d.divisorsAntidiagonal, γ₁ qe.1 *
    ∑ sr ∈ qe.2.divisorsAntidiagonal, γ₂ sr.1 * γ₃ sr.2

noncomputable def ModAtom.eval (a : ModAtom) (d : ℕ) : ℝ := a.c * tripleConv a.γ₁ a.γ₂ a.γ₃ d

/-- Admissibility of an atom (`transfer.tex`, before Lemma `transfer-pp`): one-bounded factors on
their dyadic ranges, coprime to `N`, and (`dist-ranges-a`)–(`dist-ranges-b`) for every local
scale `x ∈ [N/(K(1+L)^12), KN]` and every medium length `U ∈ [x^{2ζ}, x^{1/3+ζ/2}]`. -/
structure ModAtom.Admissible (a : ModAtom) (N : ℕ) (ζ K : ℝ) : Prop where
  bound : ∀ n, |a.γ₁ n| ≤ 1 ∧ |a.γ₂ n| ≤ 1 ∧ |a.γ₃ n| ≤ 1
  supp₁ : ∀ n, a.γ₁ n ≠ 0 → n ∈ dyadic a.Q ∧ n.Coprime N
  supp₂ : ∀ n, a.γ₂ n ≠ 0 → n ∈ dyadic a.S ∧ n.Coprime N
  supp₃ : ∀ n, a.γ₃ n ≠ 0 → n ∈ dyadic a.R ∧ n.Coprime N
  ranges : ∀ x U : ℝ,
    N / (K * (1 + Real.log N) ^ 12) ≤ x → x ≤ K * N →
    x ^ (2 * ζ) ≤ U → U ≤ x ^ (1 / 3 + ζ / 2) →
    let σ := ζ / 2000
    a.Q < U * x ^ (-σ) ∧ U ^ 2 * a.S * a.R ^ 2 < x ^ (1 - 8 * σ) ∧
    (N : ℝ) ^ θKS * U * a.Q * a.S ^ 5 * a.R ^ 2 < x ^ (2 - 15 * σ) ∧
    U ^ (1 + 2 * θKS) * a.Q * a.S ^ (5 - 2 * θKS) * a.R ^ (2 + 2 * θKS) < x ^ (2 - 15 * σ)

/-- A prime-product chart: `k` ordered original primes restricted to a `LogRegion`, with a
signed modulus coefficient given as a finite list of tensor atoms. -/
structure PPChart where
  k : ℕ
  region : LogRegion k
  atoms : List ModAtom

/-- The modulus coefficient `λ_d = ∑_atoms c·(γ₁*γ₂*γ₃)(d)`. -/
noncomputable def PPChart.lam (C : PPChart) (d : ℕ) : ℝ := (C.atoms.map (fun a => a.eval d)).sum

/-- The coefficient norm `∑ |c|`. -/
noncomputable def PPChart.norm (C : PPChart) : ℝ := (C.atoms.map (fun a => |a.c|)).sum

open Classical in
/-- The signed progression error (`transfer-ap`) of a chart for the residue `N`:
`∑_{prime tuples t ∈ region, ∏t < N} ∑_{d < N, (d,N)=1} λ_d (1_{∏t ≡ N (d)} - 1_{(∏t,d)=1}/φ(d))`. -/
noncomputable def PPChart.error (C : PPChart) (N : ℕ) : ℝ :=
  ∑ t ∈ (Fintype.piFinset (fun _ : Fin C.k => (Finset.range N).filter Nat.Prime)).filter
      (fun t => C.region.mem N t ∧ ∏ i, t i < N),
    ∑ d ∈ (Finset.range N).filter (fun d => d.Coprime N), C.lam d *
      ((if (∏ i, t i) ≡ N [MOD d] then 1 else 0)
        - (if (∏ i, t i).Coprime d then 1 else 0) / (Nat.totient d : ℝ))

/-- The parameter columns of the table in Lemma `transfer-pp`. -/
structure PPColumn where
  N₀ : ℕ
  α : ℝ
  kmax : ℕ
  mmax : ℕ
  ζ : ℝ
  Aprec : ℕ
  F : ℝ
  walls : ℕ

/-- Deep column (at most 430 updates). -/
noncomputable def deepColumn : PPColumn where
  N₀ := E 7 14000
  α := 1 / 10 ^ 320
  kmax := 20900
  mmax := 125400
  ζ := 1 / 10 ^ 400
  Aprec := 501634
  F := (10 : ℝ) ^ ((10 : ℕ) ^ 13007)
  walls := 10 ^ 10

/-- Shallow column (six updates). -/
noncomputable def shallowColumn : PPColumn where
  N₀ := E 7 500
  α := 7 / 10 ^ 19
  kmax := 573
  mmax := 3438
  ζ := 1 / 10 ^ 50
  Aprec := 13786
  F := (10 : ℝ) ^ ((10 : ℕ) ^ 968)
  walls := 10 ^ 1001

/-- `K = 2^{m+14}`. -/
noncomputable def PPColumn.K (P : PPColumn) : ℝ := 2 ^ (P.mmax + 14)

/-- **Lemma `transfer-pp`** for a column: every admissible chart has
`|error| ≤ N / (log N)^10`. Hypotheses: even `N ≥ N₀`; `1 ≤ k ≤ kmax`; every original prime of a
tuple in the region is `≥ N^α`; at most `walls` walls with slopes `≤ 1`; admissible atoms with
`∑|c| ≤ F`. -/
def TransferPPStatement (P : PPColumn) : Prop :=
  ∀ (N : ℕ) (C : PPChart), Even N → P.N₀ ≤ N → 1 ≤ C.k → C.k ≤ P.kmax →
    (∀ t : Fin C.k → ℕ, C.region.mem N t → ∀ i, (N : ℝ) ^ P.α ≤ t i) →
    C.region.walls.length ≤ P.walls →
    (∀ w ∈ C.region.walls, ∀ i, |w.1 i| ≤ 1) →
    (∀ a ∈ C.atoms, a.Admissible N P.ζ P.K) → C.norm ≤ P.F →
    |C.error N| ≤ N / Real.log N ^ 10

/-- Premise: Lemma `transfer-pp`, deep column, from the zero theorem (through
`RoughSWLemma` and Bordignon–Starichkova / k2's GRH progression theorem) and Prop.
`dist-local`. -/
def TransferPPDeepPremise : Prop :=
  DirichletZeroTheorem → DistLocalPremise → TransferPPStatement deepColumn

/-- Consistency of the table (`A' = 10 + 4m + 24`, `m = 6k`). -/
theorem deepColumn_table : deepColumn.Aprec = 10 + 4 * deepColumn.mmax + 24 ∧
    deepColumn.mmax = 6 * deepColumn.kmax := by
  simp [deepColumn]

theorem shallowColumn_table : shallowColumn.Aprec = 10 + 4 * shallowColumn.mmax + 24 ∧
    shallowColumn.mmax = 6 * shallowColumn.kmax := by
  simp [shallowColumn]

/-! ## Lemma `transfer-euler` -/

/-- `n` is coprime to `∏_{p < z, p ∤ BN} p`. -/
def SiftedBy (B N : ℕ) (z : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬ p ∣ B * N → ¬ p ∣ n

open Classical in
noncomputable def siftedInd (B N : ℕ) (z : ℝ) (n : ℕ) : ℝ := if SiftedBy B N z n then 1 else 0

/-- Divisor-sum `∑_{d ∣ n} λ_d`. -/
noncomputable def divSum (lam : ℕ → ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, lam d

/-- Density `∑_{d < N} λ_d / φ(d)`. -/
noncomputable def density (N : ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Finset.range N, lam d / (Nat.totient d : ℝ)

/-- Upper/lower divisor sums for the sifting range `N^v`, level `N^ℓ`, marked product `B`. -/
structure EulerWeights (B N : ℕ) (v ℓ : ℝ) (lamP lamM : ℕ → ℝ) : Prop where
  bound : ∀ d, |lamP d| ≤ 1 ∧ |lamM d| ≤ 1
  support : ∀ d, (lamP d ≠ 0 ∨ lamM d ≠ 0) →
    Squarefree d ∧ 0 < d ∧ (d : ℝ) < (N : ℝ) ^ ℓ ∧ d.Coprime (B * N)
  upper : ∀ n, 0 < n → siftedInd B N ((N : ℝ) ^ v) n ≤ divSum lamP n
  lower : ∀ n, 0 < n → divSum lamM n ≤ siftedInd B N ((N : ℝ) ^ v) n

/-- The linear sieve functions `F, f` (`buchstabF`, `buchstabf` with `c = 2e^γ`). -/
noncomputable def Flin (s : ℝ) : ℝ := GoldbachBelowTwo.Sieve.buchstabF GoldbachBelowTwo.Sieve.cBuchstab s
noncomputable def flin (s : ℝ) : ℝ := GoldbachBelowTwo.Sieve.buchstabf GoldbachBelowTwo.Sieve.cBuchstab s

/-- **Lemma `transfer-euler`** (main clause) with parameters `N₀, v_min, ε`. Densities are in
units `C_{BN}/L` with `C_{BN} = CN (B*N)`. -/
def TransferEulerStatement (N₀ : ℕ) (vmin ε : ℝ) : Prop :=
  ∀ (N B : ℕ) (v ℓ : ℝ), Even N → N₀ ≤ N → Odd B → Squarefree B → B ≤ N → B.Coprime N →
    vmin ≤ v → v ≤ 1 → 2 * v ≤ ℓ → ℓ ≤ 1 →
    ∃ lamP lamM : ℕ → ℝ, EulerWeights B N v ℓ lamP lamM ∧
      density N lamP ≤ CN (B * N) / Real.log N *
        (2 * Real.exp (-Real.eulerMascheroniConstant) / v * Flin (ℓ / v) + ε) ∧
      CN (B * N) / Real.log N *
        (2 * Real.exp (-Real.eulerMascheroniConstant) / v * flin (ℓ / v) - ε) ≤ density N lamM

/-- Premise: deep column `v_min = 10^-320`, `ε = 10^-9000`, `N ≥ E_7(14000)`. Inputs:
first-exit randomisation of the Euler labels, Mertens with explicit error
(Rosser–Schoenfeld / Dusart), the linear-sieve delay equations (ported `BuchstabFunctions`). -/
def TransferEulerDeepPremise : Prop :=
  TransferEulerStatement (E 7 14000) (1 / 10 ^ 320) (1 / 10 ^ 9000)

/-- `F(2) = e^γ`. -/
theorem Flin_two : Flin 2 = Real.exp Real.eulerMascheroniConstant := by
  unfold Flin
  rw [GoldbachBelowTwo.Sieve.buchstabF_on_zero_two _ (by norm_num) le_rfl]
  unfold GoldbachBelowTwo.Sieve.cBuchstab; ring

/-- `f(s) = 0` for `s ≤ 2`. -/
theorem flin_le_two {s : ℝ} (hs : s ≤ 2) : flin s = 0 :=
  GoldbachBelowTwo.Sieve.buchstabf_le_two _ hs

/-- "The upper-sieve assertion applies with `v := ℓ/2` … It costs `4/ℓ + ε`." -/
theorem upperCost_eq {ℓ : ℝ} (hℓ : 0 < ℓ) :
    2 * Real.exp (-Real.eulerMascheroniConstant) / (ℓ / 2) * Flin (ℓ / (ℓ / 2)) = 4 / ℓ := by
  have h2 : ℓ / (ℓ / 2) = 2 := by field_simp
  rw [h2, Flin_two]
  have := Real.exp_pos Real.eulerMascheroniConstant
  rw [Real.exp_neg]
  field_simp
  ring

/-- Sifting is monotone in the range: `z' ≤ z` and `n` sifted to `z` ⟹ sifted to `z'`. -/
theorem siftedInd_mono {B N : ℕ} {z z' : ℝ} (hz : z' ≤ z) (n : ℕ) :
    siftedInd B N z n ≤ siftedInd B N z' n := by
  unfold siftedInd
  by_cases h : SiftedBy B N z n
  · have h' : SiftedBy B N z' n := fun p hp hpz => h p hp (lt_of_lt_of_le hpz hz)
    simp [h, h']
  · split_ifs <;> norm_num

/-- **Lemma `transfer-euler`, requested cutoff, upper clause (proved from the main clause).**
For a requested cutoff `N^{v₀}` with `1 ≤ ℓ/v₀ < 2` and `ℓ/2 ≥ v_min`, the upper weights at
`v := ℓ/2` majorize the original indicator and cost `4/ℓ + ε`. -/
theorem transferEuler_requestedCutoff_upper {N₀ : ℕ} {vmin ε : ℝ}
    (hE : TransferEulerStatement N₀ vmin ε) {N B : ℕ} {v₀ ℓ : ℝ} (hN : Even N) (hN₀ : N₀ ≤ N)
    (hB : Odd B) (hBs : Squarefree B) (hBN : B ≤ N) (hcop : B.Coprime N)
    (hv₀ : v₀ ≤ 1) (hℓ1 : ℓ ≤ 1) (hlo : v₀ ≤ ℓ) (hhi : ℓ < 2 * v₀) (hmin : vmin ≤ ℓ / 2)
    (hN1 : 1 ≤ N) :
    ∃ lamP : ℕ → ℝ, (∀ d, |lamP d| ≤ 1) ∧
      (∀ n, 0 < n → siftedInd B N ((N : ℝ) ^ v₀) n ≤ divSum lamP n) ∧
      density N lamP ≤ CN (B * N) / Real.log N * (4 / ℓ + ε) := by
  have hv0pos : 0 < v₀ := by linarith
  have hℓpos : 0 < ℓ := by linarith
  obtain ⟨lamP, lamM, hw, hup, -⟩ := hE N B (ℓ / 2) ℓ hN hN₀ hB hBs hBN hcop hmin (by linarith)
    (by linarith) hℓ1
  refine ⟨lamP, fun d => (hw.bound d).1, fun n hn => ?_, ?_⟩
  · have hz : (N : ℝ) ^ (ℓ / 2) ≤ (N : ℝ) ^ v₀ :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
    exact le_trans (siftedInd_mono hz n) (hw.upper n hn)
  · rwa [upperCost_eq hℓpos] at hup

/-- **Lemma `transfer-euler`, requested cutoff, lower clause (proved):** for `ℓ/v₀ < 2` the
identically zero divisor sum is a valid lower sieve, and its density `0` meets the lower
density bound since `f(ℓ/v₀) = 0`. -/
theorem transferEuler_requestedCutoff_lower {B N : ℕ} {v₀ ℓ ε : ℝ} (hv₀ : 0 < v₀)
    (hhi : ℓ < 2 * v₀) (hε : 0 ≤ ε) (hL : 0 ≤ Real.log N) :
    (∀ n, divSum (fun _ => 0) n ≤ siftedInd B N ((N : ℝ) ^ v₀) n) ∧
      CN (B * N) / Real.log N *
        (2 * Real.exp (-Real.eulerMascheroniConstant) / v₀ * flin (ℓ / v₀) - ε)
        ≤ density N (fun _ => 0) := by
  refine ⟨fun n => ?_, ?_⟩
  · unfold divSum siftedInd; simp only [Finset.sum_const_zero]; split_ifs <;> norm_num
  · have hs : ℓ / v₀ ≤ 2 := by rw [div_le_iff₀ hv₀]; linarith
    rw [flin_le_two hs]
    unfold density
    simp only [mul_zero, zero_sub, zero_div, Finset.sum_const_zero]
    have hC := CN_pos (B * N)
    have : 0 ≤ CN (B * N) / Real.log N := div_nonneg hC.le hL
    nlinarith

end GoldbachBelowTwo.Distribution
