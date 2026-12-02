import GoldbachBelowTwo.Upper170.RestUpper
import GoldbachBelowTwo.Upper170.MicroComplete
import GoldbachBelowTwo.Upper170.ExcludedComplete
import GoldbachBelowTwo.Upper170.PatternComplete
import GoldbachBelowTwo.Arithmetic.ErrorBudget
import GoldbachBelowTwo.Main.SignedThresholdPos

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Complete `Upper170` Assembly (`Pos170Premises` + `excluded_upper_angle` + error budget)

Assembles the full `Upper170` side of the `1 + 1.70` theorem:
* `RestUpper.restSum_le` — **unconditional** `Pos170.restSum N ≤ 10⁻¹⁰⁰ · H_N`;
* `MicroComplete.micro_upper_of_cert` — all 20 band-15 subintervals `s ∈ Pos170.segs`
  with `errMicOfCert cMic s ≤ 10⁻⁵⁰`;
* `PatternComplete.pattern_upper_of_cert` — all 15,629 positive patterns `e ∈ Pos170.posPats`
  with `errPatUniform e.b = 10⁻⁵⁰`;
* `ExcludedComplete.excluded_upper_angle_of_cert` — excluded semiprimes `B b170 N` with
  `eBadChan cEx ≤ 2 · 10⁻⁸⁰`.

Exports:
* `pos170Premises_of_certs` producing `P : Pos170Premises` with `P.ePos = 10⁻⁴⁰` and
  explicitly proved `P.err_budget`;
* `ePos_add_eBad_le_budget` proving `P.ePos + eBadChan cEx ≤ ePosBadBudget` (`= 10⁻⁵`);
* `toSignedSievePremises_of_certs` and `signed_pointwise_of_upper170_certs` linking directly
  into `Pos170Premises.toSignedSievePremises` and `Main/SignedThresholdPos.lean`.
-/

open Real Finset

namespace GoldbachBelowTwo.Upper170

open Pos170 SignedWeight
open GoldbachBelowTwo.Distribution
open GoldbachBelowTwo.Distribution.TransferEuler.Inputs

/-! ### Section 1: Kernel-checked list size & penalty bounds (no large-list unfolding) -/

/-- Exact count of positive angular patterns (`posPats.length = 15629`), via the 20 chunk lengths
proved in `RestUpper.ValidA` / `RestUpper.ValidB`. -/
theorem posPats_length : Pos170.posPats.length = 15629 := by
  simp only [Pos170.posPats, List.length_append,
    RestUpper.chunk01_len, RestUpper.chunk02_len, RestUpper.chunk03_len, RestUpper.chunk04_len,
    RestUpper.chunk05_len, RestUpper.chunk06_len, RestUpper.chunk07_len, RestUpper.chunk08_len,
    RestUpper.chunk09_len, RestUpper.chunk10_len, RestUpper.chunk11_len, RestUpper.chunk12_len,
    RestUpper.chunk13_len, RestUpper.chunk14_len, RestUpper.chunk15_len, RestUpper.chunk16_len,
    RestUpper.chunk17_len, RestUpper.chunk18_len, RestUpper.chunk19_len, RestUpper.chunk20_len]

/-- Every band-15 subinterval penalty `pen_s` satisfies `pen_s ≤ 2` (max is `495283/312500`). -/
theorem segs_pen_le_two : ∀ s ∈ Pos170.segs, s.2.2.1 ≤ (2 : ℚ) := by decide +kernel

theorem segs_pen_le_two_real {s : ℚ × ℚ × ℚ × ℚ} (hs : s ∈ Pos170.segs) :
    ((s.2.2.1 : ℚ) : ℝ) ≤ 2 := by
  have h : ((s.2.2.1 : ℚ) : ℝ) ≤ ((2 : ℚ) : ℝ) := Rat.cast_le.2 (segs_pen_le_two s hs)
  simpa using h

/-! ### Section 2: Explicit `Pos170Premises.err_budget` and `ePos + eBad ≤ ePosBadBudget` -/

/-- Total positive-part error budget `ePos = 10⁻⁴⁰` (after division by 18). -/
noncomputable def ePosCert : ℝ := 1 / 10 ^ 40

/-- Explicit proof of `Pos170Premises.err_budget` without unfolding `posPats` or large powers. -/
theorem pos170_err_budget_proved (cMic : MicroSubintervalCert) :
    (Pos170.posPats.map fun e => errPatUniform e.b).sum
      + (Pos170.segs.map fun s => ((s.2.2.1 : ℚ) : ℝ) * errMicOfCert cMic s).sum
      + (1 / 10 ^ 100 : ℝ) ≤ 18 * ePosCert := by
  -- 1. Pattern sum: `15629 · 10⁻⁵⁰`
  have hpat : (Pos170.posPats.map fun e => errPatUniform e.b).sum
      = 15629 * (1 / (10 : ℝ) ^ 50) := by
    change (Pos170.posPats.map fun _ => (1 / (10 : ℝ) ^ 50)).sum = _
    rw [list_sum_map_const, posPats_length]
    norm_num
  -- 2. Micro-subinterval sum: `≤ 20 · (2 · 10⁻⁵⁰) = 40 · 10⁻⁵⁰`
  have hmic : (Pos170.segs.map fun s => ((s.2.2.1 : ℚ) : ℝ) * errMicOfCert cMic s).sum
      ≤ 40 * (1 / (10 : ℝ) ^ 50) := by
    have hpt : (Pos170.segs.map fun s => ((s.2.2.1 : ℚ) : ℝ) * errMicOfCert cMic s).sum
        ≤ (Pos170.segs.map fun _ => (2 : ℝ) * (1 / (10 : ℝ) ^ 50)).sum := by
      refine List.sum_le_sum fun s hs => ?_
      have hpen0 : (0 : ℝ) ≤ ((s.2.2.1 : ℚ) : ℝ) := Pos170.segs_pen_nonneg' s hs
      have hpen2 : ((s.2.2.1 : ℚ) : ℝ) ≤ 2 := segs_pen_le_two_real hs
      have herr : errMicOfCert cMic s ≤ 1 / (10 : ℝ) ^ 50 := errMicOfCert_le cMic s hs
      calc ((s.2.2.1 : ℚ) : ℝ) * errMicOfCert cMic s
          ≤ ((s.2.2.1 : ℚ) : ℝ) * (1 / (10 : ℝ) ^ 50) :=
            mul_le_mul_of_nonneg_left herr hpen0
        _ ≤ 2 * (1 / (10 : ℝ) ^ 50) :=
            mul_le_mul_of_nonneg_right hpen2 (by positivity)
    rw [list_sum_map_const, Pos170.segs_length] at hpt
    have heq : ((20 : ℕ) : ℝ) * ((2 : ℝ) * (1 / (10 : ℝ) ^ 50)) = 40 * (1 / (10 : ℝ) ^ 50) := by
      push_cast; ring
    linarith only [hpt, heq]
  -- 3. Unconditional remainder `10⁻¹⁰⁰ ≤ 10⁻⁵⁰`
  have hrest : (1 / (10 : ℝ) ^ 100) ≤ 1 / (10 : ℝ) ^ 50 := inv_pow10_le (by omega)
  -- 4. Combine: `15670 · 10⁻⁵⁰ ≤ 18 · 10⁻¹⁰ · 10⁻⁴⁰ · 10¹⁰ = 18 · 10⁻⁴⁰`
  have h15670 : (15670 : ℝ) ≤ 18 * (10 : ℝ) ^ 10 := by
    have h1 : (15670 : ℝ) ≤ 18 * (10 : ℝ) ^ 4 := by norm_num
    have h2 : (10 : ℝ) ^ 4 ≤ (10 : ℝ) ^ 10 := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith only [h1, h2]
  have hstep : (15670 : ℝ) * (1 / (10 : ℝ) ^ 50) ≤ 18 * (1 / (10 : ℝ) ^ 40) := by
    have hmul : (15670 : ℝ) * (1 / (10 : ℝ) ^ 50)
        ≤ (18 * (10 : ℝ) ^ 10) * (1 / (10 : ℝ) ^ 50) :=
      mul_le_mul_of_nonneg_right h15670 (by positivity)
    have hpow : (10 : ℝ) ^ 10 * (1 / (10 : ℝ) ^ 50) ≤ 1 / (10 : ℝ) ^ 40 :=
      mul_inv_pow10_le (a := 50) (b := 40) (by omega) le_rfl
    have hassoc : (18 * (10 : ℝ) ^ 10) * (1 / (10 : ℝ) ^ 50)
        = 18 * ((10 : ℝ) ^ 10 * (1 / (10 : ℝ) ^ 50)) := by ring
    linarith only [hmul, hpow, hassoc]
  unfold ePosCert
  linarith only [hpat, hmic, hrest, hstep]

/-! ### Section 3: Master `Pos170Premises` assembly & full `Upper170` wiring -/

/-- **Master `Pos170Premises` constructor**: assembles `RestUpper.restSum_le` (unconditional
`eRest = 10⁻¹⁰⁰`), `MicroComplete.micro_upper_of_cert` (20 subintervals), and
`PatternComplete.pattern_upper_of_cert` (15,629 positive patterns) with `ePos = 10⁻⁴⁰`. -/
noncomputable def pos170Premises_of_certs (hM : MertensRSPremise)
    (hPP : TransferPPStatement deepColumn)
    (cMic : MicroSubintervalCert) (cPat : Pos170ReplayCert) : Pos170Premises where
  ePos := ePosCert
  errPat := errPatUniform
  errMic := errMicOfCert cMic
  eRest := 1 / 10 ^ 100
  err_budget := pos170_err_budget_proved cMic
  pattern_upper := pattern_upper_of_cert hPP cPat
  micro_upper := micro_upper_of_cert hM hPP cMic
  rest_upper := RestUpper.restSum_le

theorem pos170Premises_of_certs_ePos (hM : MertensRSPremise)
    (hPP : TransferPPStatement deepColumn)
    (cMic : MicroSubintervalCert) (cPat : Pos170ReplayCert) :
    (pos170Premises_of_certs hM hPP cMic cPat).ePos = 1 / 10 ^ 40 := rfl

/-- **Combined positive + excluded error budget (`P.ePos + eBad ≤ ePosBadBudget`)**:
`10⁻⁴⁰ + eBadChan cEx ≤ 2 · 10⁻⁴⁰ ≤ 10⁻⁵ = ePosBadBudget`. -/
theorem ePos_add_eBad_le_budget (hM : MertensRSPremise)
    (hPP : TransferPPStatement deepColumn)
    (cMic : MicroSubintervalCert) (cPat : Pos170ReplayCert)
    (cEx : ChanOrderedSieveCert) :
    (pos170Premises_of_certs hM hPP cMic cPat).ePos + eBadChan cEx ≤ ePosBadBudget := by
  rw [pos170Premises_of_certs_ePos]
  have hbad1 : eBadChan cEx ≤ 1 / (10 : ℝ) ^ 79 := eBadChan_le_1e79 cEx
  have hbad2 : (1 / (10 : ℝ) ^ 79) ≤ 1 / (10 : ℝ) ^ 40 := inv_pow10_le (by omega)
  have h2le : (2 : ℝ) ≤ (10 : ℝ) ^ 35 :=
    le_trans (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ 35))
  have hsum : (2 : ℝ) * (1 / (10 : ℝ) ^ 40) ≤ 1 / (10 : ℝ) ^ 5 :=
    mul_inv_pow10_le (a := 40) (b := 5) (by omega) h2le
  have hbud : (1 / (10 : ℝ) ^ 5 : ℝ) = ePosBadBudget := by
    unfold ePosBadBudget; norm_num
  linarith only [hbad1, hbad2, hsum, hbud]

/-- Direct assembly of `SignedSievePremises` from `Rows170Premises` and the complete `Upper170`
certificates. -/
noncomputable def toSignedSievePremises_of_certs (R : Rows170Premises)
    (eRow_le : R.eRow ≤ eRowBudget)
    (hD : DusartBounds) (hM : MertensRSPremise) (hPP : TransferPPStatement deepColumn)
    (cMic : MicroSubintervalCert) (cPat : Pos170ReplayCert) (cEx : ChanOrderedSieveCert) :
    SignedSievePremises :=
  (pos170Premises_of_certs hM hPP cMic cPat).toSignedSievePremises R (eBadChan cEx) eRow_le
    (ePos_add_eBad_le_budget hM hPP cMic cPat cEx)
    (excluded_upper_log_of_cert hD hPP cEx)

/-- Direct end-to-end instantiation of `Main/SignedThresholdPos.lean` (`signed_pointwise_pos`)
using `pos170Premises_of_certs`, `excluded_upper_angle_of_cert`, and `ePos_add_eBad_le_budget`. -/
theorem signed_pointwise_of_upper170_certs (R : Rows170Premises)
    (eRow_le : R.eRow ≤ eRowBudget)
    (hD : DusartBounds) (hM : MertensRSPremise) (hPP : TransferPPStatement deepColumn)
    (cMic : MicroSubintervalCert) (cPat : Pos170ReplayCert) (cEx : ChanOrderedSieveCert)
    (N : ℕ) (hN : Even N) (hN0 : E 7 14000 ≤ N) :
    (3439258 / 10 ^ 12 : ℝ) * H N < D b170 N :=
  signed_pointwise_pos R
    (pos170Premises_of_certs hM hPP cMic cPat)
    (eBadChan cEx)
    eRow_le
    (ePos_add_eBad_le_budget hM hPP cMic cPat cEx)
    (excluded_upper_angle_of_cert hD hPP cEx)
    N hN hN0

end GoldbachBelowTwo.Upper170
