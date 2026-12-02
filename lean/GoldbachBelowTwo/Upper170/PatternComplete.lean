import GoldbachBelowTwo.Upper170.PatternUpper
import GoldbachBelowTwo.Upper170.MicroComplete

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Complete `Pos170Premises.pattern_upper` discharge across all 15,629 patterns `e ∈ Pos170.posPats`

Discharges `Pos170Premises.pattern_upper` across all 15,629 positive angular patterns
`e ∈ Pos170.posPats` from:
* `TransferPPStatement deepColumn` (bounding admissible prime-product chart remainders via
  `ppCharts_abs_sum_le_1e80` from `MicroComplete.lean`);
* `Pos170ReplayCert`, a minimal Class-B certificate structure packaging the per-pattern
  `(Kc, mass)` replay numbers from `advance-replay.py` (`Kc e * mass e ≤ e.cost + eMain e`
  with `eMain e ≤ 10⁻⁵¹`), the covering family / upper-sieve realization (`PatternSieveInputs`),
  and admissible `deepColumn` `PPChart` decompositions of `familyRem`.

Wires directly through `PatternSieveInputs.main_of_uniform` and `pattern_upper_of_inputs`,
producing the explicit uniform error bound `errPat e.b ≤ 1 / 10 ^ 50`.
-/

open Real Finset

namespace GoldbachBelowTwo.Upper170

open Pos170 SignedWeight
open GoldbachBelowTwo.Distribution

/-! ### Section 1: Minimal Class-B certificate for the 15,629 positive patterns -/

/-- Minimal Class-B certificate for the 15,629 positive angular patterns `e ∈ Pos170.posPats`:
* `(Kc, mass, eMain)`: per-pattern upper-sieve density coefficient and family mass from
  `advance-replay.py`, certifying `Kc e * mass e ≤ e.cost + eMain e` with `eMain e ≤ 10⁻⁵¹`;
* `(A, m, ω, Ds, lam, corr)`: covering factorization family and upper sieve majorizing
  `1_{N - m a prime}` with uniform density `≤ Kc e · C_N / log N`, mass `≤ mass e · N / log N`,
  and small-complement contribution `≤ 10⁻⁶⁰ · H_N`;
* `charts`: admissible `deepColumn` `PPChart` decomposition of `familyRem` into at most
  `10^20` charts plus a `10⁻⁶⁰ · H_N` residual. -/
structure Pos170ReplayCert where
  Kc : PosPat → ℝ
  mass : PosPat → ℝ
  eMain : PosPat → ℝ
  Kc_nonneg : ∀ e ∈ posPats, 0 ≤ Kc e
  eMain_le : ∀ e ∈ posPats, eMain e ≤ 1 / 10 ^ 51
  replay_cert : ∀ e ∈ posPats, Kc e * mass e ≤ (e.cost : ℝ) + eMain e
  A : PosPat → ℕ → Finset (List ℕ)
  m : PosPat → ℕ → List ℕ → ℕ
  ω : PosPat → ℕ → List ℕ → ℝ
  Ds : PosPat → ℕ → Finset ℕ
  lam : PosPat → ℕ → ℕ → ℝ
  corr : PosPat → ℕ → List ℕ → ℝ
  ω_nonneg : ∀ e ∈ posPats, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    ∀ a ∈ A e N, 0 ≤ ω e N a
  cover : ∀ e ∈ posPats, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    ∀ p ∈ primesNT N, patF e N (N - p) ≤ ∑ a ∈ (A e N).filter (fun a => m e N a = N - p), ω e N a
  upper : ∀ e ∈ posPats, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    ∀ a ∈ A e N, (if (N - m e N a).Prime then (1 : ℝ) else 0)
      ≤ divSumOn (Ds e N) (lam e N) (N - m e N a) + corr e N a
  density_le : ∀ e ∈ posPats, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    ∀ a ∈ A e N, mainDensity (Ds e N) (lam e N) (m e N a) ≤ Kc e * (CN N / Real.log N)
  mass_le : ∀ e ∈ posPats, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    ∑ a ∈ A e N, ω e N a ≤ mass e * (N / Real.log N)
  small_le : ∀ e ∈ posPats, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    ∑ a ∈ A e N, ω e N a * corr e N a ≤ (1 / 10 ^ 60 : ℝ) * H N
  charts : PosPat → ℕ → List PPChart
  charts_len : ∀ e ∈ posPats, ∀ N : ℕ, Even N → E 7 14000 ≤ N → (charts e N).length ≤ 10 ^ 20
  charts_adm : ∀ e ∈ posPats, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    ∀ C ∈ charts e N, AdmissiblePPChart N C
  rem_decomp : ∀ e ∈ posPats, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    familyRem N (A e N) (m e N) (ω e N) (Ds e N) (lam e N)
      ≤ ((charts e N).map fun C => |C.error N|).sum + (1 / 10 ^ 60 : ℝ) * H N

/-! ### Section 2: `PatternSieveInputs` construction & `Pos170Premises.pattern_upper` discharge -/

namespace Pos170ReplayCert

/-- Build `PatternSieveInputs e N` from `TransferPPStatement deepColumn` and `Pos170ReplayCert`,
discharging `main` via `PatternSieveInputs.main_of_uniform` and `remainder` via
`ppCharts_abs_sum_le_1e80`. -/
noncomputable def toSieveInputs (C : Pos170ReplayCert) (hPP : TransferPPStatement deepColumn)
    {e : PosPat} (he : e ∈ posPats) {N : ℕ} (hN : Even N) (hN0 : E 7 14000 ≤ N) :
    PatternSieveInputs e N where
  A := C.A e N
  m := C.m e N
  ω := C.ω e N
  Ds := C.Ds e N
  lam := C.lam e N
  s := C.corr e N
  eMain := C.eMain e
  eRem := 1 / 10 ^ 80 + 1 / 10 ^ 60
  eSmall := 1 / 10 ^ 60
  ω_nonneg := C.ω_nonneg e he N hN hN0
  cover := C.cover e he N hN hN0
  upper := C.upper e he N hN hN0
  main := PatternSieveInputs.main_of_uniform (C.A e N) (C.m e N) (C.ω e N) (C.Ds e N) (C.lam e N)
    (C.Kc e) (C.mass e) (C.eMain e)
    (C.ω_nonneg e he N hN hN0)
    (C.Kc_nonneg e he)
    (C.density_le e he N hN hN0)
    (C.mass_le e he N hN hN0)
    (C.replay_cert e he)
    (H_pos (le_trans Pos170Premises.two_le_E7 hN0)).le
  remainder := by
    have h1 := C.rem_decomp e he N hN hN0
    have h2 := ppCharts_abs_sum_le_1e80 hPP hN hN0 (C.charts_len e he N hN hN0)
      (C.charts_adm e he N hN hN0)
    linarith only [h1, h2]
  small := C.small_le e he N hN hN0

/-- Explicit per-pattern total error bound: `eMain + eRem + eSmall ≤ 1 / 10 ^ 50`. -/
theorem errTotal_le (C : Pos170ReplayCert) {e : PosPat} (he : e ∈ posPats) :
    C.eMain e + (1 / 10 ^ 80 + 1 / 10 ^ 60) + 1 / 10 ^ 60 ≤ 1 / 10 ^ 50 := by
  have h1 : C.eMain e ≤ 1 / (10 : ℝ) ^ 51 := C.eMain_le e he
  have h2 : (1 / (10 : ℝ) ^ 80) ≤ 1 / (10 : ℝ) ^ 51 := inv_pow10_le (by omega)
  have h3 : (1 / (10 : ℝ) ^ 60) ≤ 1 / (10 : ℝ) ^ 51 := inv_pow10_le (by omega)
  have h4 : (4 : ℝ) * (1 / (10 : ℝ) ^ 51) ≤ 1 / (10 : ℝ) ^ 50 :=
    mul_inv_pow10_le (a := 51) (b := 50) (by omega) (by norm_num)
  linarith only [h1, h2, h3, h4]

/-- Sharp per-pattern upper bound before uniformizing the error to `1 / 10 ^ 50`. -/
theorem patSum_le_exact (C : Pos170ReplayCert) (hPP : TransferPPStatement deepColumn)
    {e : PosPat} (he : e ∈ posPats) {N : ℕ} (hN : Even N) (hN0 : E 7 14000 ≤ N) :
    Pos170.patSum e N
      ≤ ((e.cost : ℝ) + (C.eMain e + (1 / 10 ^ 80 + 1 / 10 ^ 60) + 1 / 10 ^ 60)) * H N :=
  (C.toSieveInputs hPP he hN hN0).patSum_le_of_inputs

end Pos170ReplayCert

/-- Uniform per-pattern error bound `1 / 10 ^ 50` (units `H_N`) for `Pos170Premises.errPat`. -/
noncomputable def errPatUniform : List ℕ → ℝ := fun _ => 1 / 10 ^ 50

theorem errPatUniform_le (b : List ℕ) : errPatUniform b ≤ 1 / 10 ^ 50 := le_rfl

/-- **`Pos170Premises.pattern_upper` discharged across all 15,629 positive patterns** via
`pattern_upper_of_inputs`, with explicit uniform error `errPatUniform e.b = 1 / 10 ^ 50`. -/
theorem pattern_upper_of_cert (hPP : TransferPPStatement deepColumn) (C : Pos170ReplayCert) :
    ∀ e ∈ posPats, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      Pos170.patSum e N ≤ ((e.cost : ℝ) + errPatUniform e.b) * H N :=
  pattern_upper_of_inputs errPatUniform
    (fun _ he _ hN hN0 => C.toSieveInputs hPP he hN hN0)
    (fun _ he _ _ _ => C.errTotal_le he)

end GoldbachBelowTwo.Upper170
