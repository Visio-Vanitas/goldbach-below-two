import GoldbachBelowTwo.Upper170.MicroUpper
import GoldbachBelowTwo.Distribution.Statements
import GoldbachBelowTwo.Distribution.Elementary

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Complete `Pos170Premises.micro_upper` discharge for all 20 band-15 subintervals

Discharges `Pos170Premises.micro_upper` across all 20 subintervals `s ∈ Pos170.segs` from:
* `MertensRSPremise` (for the presieved Rosser–Iwaniec linear upper sieve in `MicroUpper.lean`);
* `TransferPPStatement deepColumn` (bounding admissible prime-product chart remainders by
  `N / (log N)^10 ≤ 10⁻¹⁰⁰ · H_N`);
* `MicroSubintervalCert`, a minimal Class-B certificate structure supplying per-subinterval
  level exponents `θ s N q ≥ 17959/64000 + 100/1149`, main-term numerical bounds
  (`eMain s ≤ 10⁻⁵¹`), and admissible `PPChart` realizations of the sieve remainders.

Also provides reusable `AdmissiblePPChart` / `TransferPPStatement deepColumn` error bridges
(`ppChart_error_le_H`, `ppCharts_abs_sum_le_1e80`) and geometric admissibility of the 1-prime
subinterval log region `segLogRegion s` for every `s ∈ Pos170.segs`.
-/

open Real Finset

namespace GoldbachBelowTwo.Upper170

open Pos170 SignedWeight
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp GoldbachBelowTwo.Lower170.Wire
open GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.Elementary
open GoldbachBelowTwo.Distribution.TransferEuler.Inputs

/-! ### Section 1: Reusable `TransferPPStatement deepColumn` error bridges -/

/-- The hypotheses of `TransferPPStatement deepColumn` for a single prime-product chart `C`
at modulus `N`. -/
structure AdmissiblePPChart (N : ℕ) (C : PPChart) : Prop where
  k_pos : 1 ≤ C.k
  k_le : C.k ≤ deepColumn.kmax
  lower : ∀ t : Fin C.k → ℕ, C.region.mem N t → ∀ i, (N : ℝ) ^ deepColumn.α ≤ (t i : ℝ)
  walls_le : C.region.walls.length ≤ deepColumn.walls
  slopes_le : ∀ w ∈ C.region.walls, ∀ i, |w.1 i| ≤ 1
  atoms_adm : ∀ a ∈ C.atoms, a.Admissible N deepColumn.ζ deepColumn.K
  norm_le : C.norm ≤ deepColumn.F

/-- Elementary list helper: `∑_{x ∈ L} c = L.length * c`. -/
theorem list_sum_map_const {α : Type*} (L : List α) (c : ℝ) :
    (L.map fun _ => c).sum = (L.length : ℝ) * c := by
  induction L with
  | nil => simp
  | cons _ t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; push_cast; ring

/-- Power-of-10 comparison helper without expanding large exponents: `c * 10⁻ᵃ ≤ 10⁻ᵇ`
whenever `c ≤ 10^(a - b)` and `b ≤ a`. -/
theorem mul_inv_pow10_le {c : ℝ} {a b : ℕ} (hba : b ≤ a) (hc : c ≤ (10 : ℝ) ^ (a - b)) :
    c * (1 / (10 : ℝ) ^ a) ≤ 1 / (10 : ℝ) ^ b := by
  have h10a : (0 : ℝ) < (10 : ℝ) ^ a := pow_pos (by norm_num) a
  have h10b : (0 : ℝ) < (10 : ℝ) ^ b := pow_pos (by norm_num) b
  have hsplit : (10 : ℝ) ^ (a - b) * (10 : ℝ) ^ b = (10 : ℝ) ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hba]
  rw [mul_one_div, div_le_div_iff₀ h10a h10b, one_mul]
  exact (mul_le_mul_of_nonneg_right hc h10b.le).trans_eq hsplit

/-- `1 / 10^a ≤ 1 / 10^b` for `b ≤ a`. -/
theorem inv_pow10_le {a b : ℕ} (hba : b ≤ a) :
    (1 / (10 : ℝ) ^ a) ≤ 1 / (10 : ℝ) ^ b :=
  one_div_le_one_div_of_le (pow_pos (by norm_num) b) (pow_le_pow_right₀ (by norm_num) hba)

/-- On `E 7 14000 ≤ N`, the `TransferPPStatement deepColumn` error scale `N / (log N)^10`
is at most `10⁻¹⁰⁰ · H_N`. -/
theorem transferPP_scale_le_H {N : ℕ} (hN0 : E 7 14000 ≤ N) :
    (N : ℝ) / Real.log N ^ 10 ≤ (1 / 10 ^ 100 : ℝ) * H N := by
  have hL := log_ge_of_range hN0
  clear hN0
  have hH := H_ge N
  have hL8 : 2 * (10 : ℝ) ^ 100 ≤ Real.log N ^ 8 := by
    have h1 : 2 * (10 : ℝ) ^ 100 ≤ (10 : ℝ) ^ 200 := by
      have h2 : (2 : ℝ) ≤ (10 : ℝ) ^ 100 :=
        le_trans (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ 1)
          (pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ 100))
      have hadd : (10 : ℝ) ^ 100 * (10 : ℝ) ^ 100 = (10 : ℝ) ^ 200 := by rw [← pow_add]
      exact (mul_le_mul_of_nonneg_right h2 (pow_nonneg (by norm_num) 100)).trans_eq hadd
    have hL1 : (1 : ℝ) ≤ Real.log N := le_trans (one_le_pow₀ (by norm_num)) hL
    have hpow : Real.log N ≤ Real.log N ^ 8 := le_self_pow₀ hL1 (by norm_num)
    exact le_trans h1 (le_trans hL hpow)
  have hL0 : 0 < Real.log N := lt_of_lt_of_le (by positivity) hL
  have hstep : (N : ℝ) / Real.log N ^ 10 ≤ (1 / 10 ^ 100 : ℝ) * ((N : ℝ) / (2 * Real.log N ^ 2)) := by
    rw [show (1 / 10 ^ 100 : ℝ) * ((N : ℝ) / (2 * Real.log N ^ 2))
        = (N : ℝ) / (2 * 10 ^ 100 * Real.log N ^ 2) by ring]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity)
    have hL2 : 0 ≤ Real.log N ^ 2 := sq_nonneg _
    have h10 : Real.log N ^ 10 = Real.log N ^ 8 * Real.log N ^ 2 := by ring
    rw [h10]
    exact mul_le_mul_of_nonneg_right hL8 hL2
  have hHmul := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 100)
  linarith only [hstep, hHmul]

/-- Any admissible `deepColumn` prime-product chart has `|C.error N| ≤ 10⁻¹⁰⁰ · H_N`. -/
theorem ppChart_error_le_H (hPP : TransferPPStatement deepColumn)
    {N : ℕ} (hN : Even N) (hN0 : E 7 14000 ≤ N) {C : PPChart} (hC : AdmissiblePPChart N C) :
    |C.error N| ≤ (1 / 10 ^ 100 : ℝ) * H N := by
  have hErr := hPP N C hN hN0 hC.k_pos hC.k_le hC.lower hC.walls_le hC.slopes_le
    hC.atoms_adm hC.norm_le
  exact le_trans hErr (transferPP_scale_le_H hN0)

/-- Sum of absolute errors over a list of admissible `deepColumn` charts. -/
theorem ppCharts_abs_sum_error_le_H (hPP : TransferPPStatement deepColumn)
    {N : ℕ} (hN : Even N) (hN0 : E 7 14000 ≤ N) {Cs : List PPChart}
    (hCs : ∀ C ∈ Cs, AdmissiblePPChart N C) :
    (Cs.map fun C => |C.error N|).sum ≤ (Cs.length : ℝ) * (1 / 10 ^ 100 : ℝ) * H N := by
  have h1 : (Cs.map fun C => |C.error N|).sum
      ≤ (Cs.map fun _ => (1 / 10 ^ 100 : ℝ) * H N).sum :=
    List.sum_le_sum fun C hC => ppChart_error_le_H hPP hN hN0 (hCs C hC)
  rw [list_sum_map_const, ← mul_assoc] at h1
  exact h1

/-- At most `10^20` admissible `deepColumn` charts contribute at most `10⁻⁸⁰ · H_N`. -/
theorem ppCharts_abs_sum_le_1e80 (hPP : TransferPPStatement deepColumn)
    {N : ℕ} (hN : Even N) (hN0 : E 7 14000 ≤ N) {Cs : List PPChart}
    (hLen : Cs.length ≤ 10 ^ 20) (hCs : ∀ C ∈ Cs, AdmissiblePPChart N C) :
    (Cs.map fun C => |C.error N|).sum ≤ (1 / 10 ^ 80 : ℝ) * H N := by
  have hH : 0 ≤ H N := (H_pos (le_trans Pos170Premises.two_le_E7 hN0)).le
  have h1 := ppCharts_abs_sum_error_le_H hPP hN hN0 hCs
  have hlenR : (Cs.length : ℝ) ≤ (10 : ℝ) ^ 20 := by exact_mod_cast hLen
  have hcoeff : (Cs.length : ℝ) * (1 / (10 : ℝ) ^ 100) ≤ 1 / (10 : ℝ) ^ 80 :=
    mul_inv_pow10_le (a := 100) (b := 80) (by omega) hlenR
  exact le_trans h1 (mul_le_mul_of_nonneg_right hcoeff hH)

/-! ### Section 2: Geometric `LogRegion 1` for each band-15 subinterval `s ∈ Pos170.segs` -/

/-- The 1-prime, 2-wall logarithmic region `(s.1, s.2.1)` for a band-15 subinterval `s`:
1. `-log q < -s.1 · log N` (`N^{s.1} < q`);
2. `log q < s.2.1 · log N` (`q < N^{s.2.1}`). -/
noncomputable def segLogRegion (s : ℚ × ℚ × ℚ × ℚ) : LogRegion 1 where
  walls := [
    (fun _ => (-1 : ℝ), -((s.1 : ℚ) : ℝ)),
    (fun _ => (1 : ℝ), ((s.2.1 : ℚ) : ℝ))
  ]

/-- The 1-prime `PPChart` on `segLogRegion s` with tensor-atom list `atoms`. -/
noncomputable def segPPChart (s : ℚ × ℚ × ℚ × ℚ) (atoms : List ModAtom) : PPChart where
  k := 1
  region := segLogRegion s
  atoms := atoms

theorem segLogRegion_walls_le (s : ℚ × ℚ × ℚ × ℚ) :
    (segLogRegion s).walls.length ≤ deepColumn.walls := by
  change 2 ≤ 10 ^ 10; norm_num

theorem segLogRegion_slopes (s : ℚ × ℚ × ℚ × ℚ) :
    ∀ w ∈ (segLogRegion s).walls, ∀ i : Fin 1, |w.1 i| ≤ 1 := by
  intro w hw _
  unfold segLogRegion at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl <;> norm_num

/-- Every 1-tuple in `segLogRegion s` (`s ∈ Pos170.segs`) satisfies `(N : ℝ) ^ deepColumn.α ≤ t i`,
since `deepColumn.α = 10⁻³²⁰ ≤ roughExp = 100/1149 ≤ s.1`. -/
theorem segLogRegion_lower {s : ℚ × ℚ × ℚ × ℚ} (hs : s ∈ segs) {N : ℕ} (hN : E 7 14000 ≤ N)
    (t : Fin 1 → ℕ) (ht : (segLogRegion s).mem N t) (i : Fin 1) :
    (N : ℝ) ^ deepColumn.α ≤ (t i : ℝ) := by
  have hN2 : 2 ≤ N := le_trans Pos170Premises.two_le_E7 hN
  have hL := log_ge_of_range hN
  clear hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hL0 : 0 < Real.log N := lt_of_lt_of_le (by positivity) hL
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  unfold LogRegion.mem segLogRegion at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Fin.sum_univ_one, neg_mul, one_mul] at ht
  have hw1 : ((s.1 : ℚ) : ℝ) * Real.log N < Real.log (t 0) := by linarith only [ht.1]
  have hr : ((roughExp : ℚ) : ℝ) ≤ ((s.1 : ℚ) : ℝ) := segs_roughExp_le_real hs
  have hr_pos : (0 : ℝ) < ((roughExp : ℚ) : ℝ) := by
    have : (0 : ℚ) < roughExp := by unfold roughExp; norm_num
    exact_mod_cast this
  have hlog_pos : 0 < Real.log (t 0) := by
    have h1 : 0 < ((s.1 : ℚ) : ℝ) * Real.log N := mul_pos (lt_of_lt_of_le hr_pos hr) hL0
    linarith only [h1, hw1]
  have ht0p : (0 : ℝ) < (t 0 : ℝ) := by
    rcases Nat.eq_zero_or_pos (t 0) with h0 | hp
    · exfalso; rw [h0, Nat.cast_zero, Real.log_zero] at hlog_pos; linarith only [hlog_pos]
    · exact_mod_cast hp
  have hs1 : (N : ℝ) ^ ((s.1 : ℚ) : ℝ) < (t 0 : ℝ) := by
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hNr _) ht0p, Real.log_rpow hNr]
    exact hw1
  have hα : deepColumn.α ≤ ((s.1 : ℚ) : ℝ) := by
    refine le_trans ?_ hr
    have h1 : deepColumn.α ≤ 1 / (10 : ℝ) ^ 2 := by
      unfold deepColumn
      dsimp only
      exact inv_pow10_le (by omega)
    have h2 : (1 / (10 : ℝ) ^ 2 : ℝ) ≤ ((roughExp : ℚ) : ℝ) := by
      unfold roughExp; norm_num
    linarith only [h1, h2]
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hN1 hα) hs1.le

/-- Any tensor-atom list `atoms` admissible for `deepColumn` at `N` produces an
`AdmissiblePPChart N (segPPChart s atoms)` for every `s ∈ Pos170.segs`. -/
theorem segPPChart_admissible {s : ℚ × ℚ × ℚ × ℚ} (hs : s ∈ segs) {N : ℕ} (hN0 : E 7 14000 ≤ N)
    (atoms : List ModAtom)
    (hadm : ∀ a ∈ atoms, a.Admissible N deepColumn.ζ deepColumn.K)
    (hnorm : (segPPChart s atoms).norm ≤ deepColumn.F) :
    AdmissiblePPChart N (segPPChart s atoms) where
  k_pos := le_rfl
  k_le := by change 1 ≤ 20900; norm_num
  lower := segLogRegion_lower hs hN0
  walls_le := segLogRegion_walls_le s
  slopes_le := segLogRegion_slopes s
  atoms_adm := hadm
  norm_le := hnorm

/-! ### Section 3: Minimal Class-B certificate & `Pos170Premises.micro_upper` discharge -/

/-- Minimal Class-B certificate for the 20 band-15 subintervals `s ∈ Pos170.segs`:
* `θ`: level exponent per subinterval `s` and prime `q`, with `17959/64000 + 100/1149 ≤ θ s N q`
  (discharging `zRough N ≤ segLevelD (θ s) N q` via `Upper170.zRough_le_segLevelD`);
* `eMain`, `main_bound`: finite numerical verification of the presieved Rosser–Iwaniec main term
  against `s.2.2.2 = fee_s` up to `eMain s ≤ 10⁻⁵¹`;
* `charts`, `rem_decomp`: admissible `deepColumn` `PPChart` realization of the weighted sieve
  remainder sum up to at most `10^20` charts plus a `10⁻⁶⁰ · H_N` residual (e.g. boundary prime). -/
structure MicroSubintervalCert where
  θ : (ℚ × ℚ × ℚ × ℚ) → ℕ → ℕ → ℝ
  θ_ge : ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N → ∀ q ∈ segPrimes s N,
    (17959 : ℝ) / 64000 + 100 / 1149 ≤ θ s N q
  eMain : (ℚ × ℚ × ℚ × ℚ) → ℝ
  eMain_le : ∀ s ∈ segs, eMain s ≤ 1 / 10 ^ 51
  main_bound : ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    ∑ q ∈ segPrimes s N, mainMicro (1 / 1000) (segLevelD (θ s)) N q
      ≤ (((s.2.2.2 : ℚ) : ℝ) + eMain s) * H N
  charts : (ℚ × ℚ × ℚ × ℚ) → ℕ → List PPChart
  charts_len : ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N → (charts s N).length ≤ 10 ^ 20
  charts_adm : ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    ∀ C ∈ charts s N, AdmissiblePPChart N C
  rem_decomp : ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    |∑ q ∈ segPrimes s N, wRem (markedI N {q}) (fun _ => 1) gShift (siftPrimes N)
      (lamMicro w₀ (segLevelD (θ s)) N q)|
      ≤ ((charts s N).map fun C => |C.error N|).sum + (1 / 10 ^ 60 : ℝ) * H N

namespace MicroSubintervalCert

/-- Constructor for a uniform level exponent `θ₀ ≥ 17959/64000 + 100/1149` (e.g. `1/2` or `4/7`). -/
noncomputable def ofUniformLevel (θ₀ : ℝ) (hθ₀ : (17959 : ℝ) / 64000 + 100 / 1149 ≤ θ₀)
    (eMain : (ℚ × ℚ × ℚ × ℚ) → ℝ)
    (eMain_le : ∀ s ∈ segs, eMain s ≤ 1 / 10 ^ 51)
    (main_bound : ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      ∑ q ∈ segPrimes s N, mainMicro (1 / 1000) (segLevelD (fun _ _ => θ₀)) N q
        ≤ (((s.2.2.2 : ℚ) : ℝ) + eMain s) * H N)
    (charts : (ℚ × ℚ × ℚ × ℚ) → ℕ → List PPChart)
    (charts_len : ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N → (charts s N).length ≤ 10 ^ 20)
    (charts_adm : ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      ∀ C ∈ charts s N, AdmissiblePPChart N C)
    (rem_decomp : ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      |∑ q ∈ segPrimes s N, wRem (markedI N {q}) (fun _ => 1) gShift (siftPrimes N)
        (lamMicro w₀ (segLevelD (fun _ _ => θ₀)) N q)|
        ≤ ((charts s N).map fun C => |C.error N|).sum + (1 / 10 ^ 60 : ℝ) * H N) :
    MicroSubintervalCert where
  θ := fun _ _ _ => θ₀
  θ_ge := fun _ _ _ _ _ _ _ => hθ₀
  eMain := eMain
  eMain_le := eMain_le
  main_bound := main_bound
  charts := charts
  charts_len := charts_len
  charts_adm := charts_adm
  rem_decomp := rem_decomp

/-- Explicit level admissibility: `zRough N ≤ segLevelD (C.θ s) N q` for every subinterval prime. -/
theorem level_admissible (C : MicroSubintervalCert) {s : ℚ × ℚ × ℚ × ℚ} (hs : s ∈ segs)
    {N : ℕ} (hN : Even N) (hN0 : E 7 14000 ≤ N) {q : ℕ} (hq : q ∈ segPrimes s N) :
    zRough N ≤ segLevelD (C.θ s) N q :=
  zRough_le_segLevelD hs (lt_of_lt_of_le (by norm_num) (le_trans E7_ge hN0)) hq
    (C.θ_ge s hs N hN hN0 q hq)

/-- Remainder bound discharged from `TransferPPStatement deepColumn`. -/
theorem rem_bound (C : MicroSubintervalCert) (hPP : TransferPPStatement deepColumn)
    {s : ℚ × ℚ × ℚ × ℚ} (hs : s ∈ segs) {N : ℕ} (hN : Even N) (hN0 : E 7 14000 ≤ N) :
    |∑ q ∈ segPrimes s N, wRem (markedI N {q}) (fun _ => 1) gShift (siftPrimes N)
      (lamMicro w₀ (segLevelD (C.θ s)) N q)|
      ≤ (1 / 10 ^ 80 + 1 / 10 ^ 60 : ℝ) * H N := by
  have h1 := C.rem_decomp s hs N hN hN0
  have h2 := ppCharts_abs_sum_le_1e80 hPP hN hN0 (C.charts_len s hs N hN hN0)
    (C.charts_adm s hs N hN hN0)
  linarith only [h1, h2]

end MicroSubintervalCert

/-- Explicit per-subinterval error term produced by `MicroSubintervalCert`. -/
noncomputable def errMicOfCert (C : MicroSubintervalCert) (s : ℚ × ℚ × ℚ × ℚ) : ℝ :=
  C.eMain s + (1 / 10 ^ 80 + 1 / 10 ^ 60) + ηx

/-- Explicit error bound `errMicOfCert C s ≤ 1 / 10 ^ 50` for all 20 subintervals `s ∈ segs`. -/
theorem errMicOfCert_le (C : MicroSubintervalCert) :
    ∀ s ∈ segs, errMicOfCert C s ≤ 1 / 10 ^ 50 := by
  intro s hs
  unfold errMicOfCert ηx
  have h1 : C.eMain s ≤ 1 / (10 : ℝ) ^ 51 := C.eMain_le s hs
  have h2 : (1 / (10 : ℝ) ^ 80) ≤ 1 / (10 : ℝ) ^ 51 := inv_pow10_le (by omega)
  have h3 : (1 / (10 : ℝ) ^ 60) ≤ 1 / (10 : ℝ) ^ 51 := inv_pow10_le (by omega)
  have h4 : (1 / (10 : ℝ) ^ 100) ≤ 1 / (10 : ℝ) ^ 51 := inv_pow10_le (by omega)
  have h5 : (4 : ℝ) * (1 / (10 : ℝ) ^ 51) ≤ 1 / (10 : ℝ) ^ 50 :=
    mul_inv_pow10_le (a := 51) (b := 50) (by omega) (by norm_num)
  linarith only [h1, h2, h3, h4, h5]

/-- **`Pos170Premises.micro_upper` discharged for all 20 band-15 subintervals** with explicit
per-subinterval error `errMicOfCert C s` (`≤ 1 / 10 ^ 50`). -/
theorem micro_upper_of_cert (hM : MertensRSPremise) (hPP : TransferPPStatement deepColumn)
    (C : MicroSubintervalCert) :
    ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      Pos170.microSum s N ≤ (((s.2.2.2 : ℚ) : ℝ) + errMicOfCert C s) * H N :=
  micro_upper_of_presieve_level hM C.θ C.θ_ge C.eMain
    (fun _ => (1 / 10 ^ 80 + 1 / 10 ^ 60 : ℝ)) (errMicOfCert C)
    C.main_bound
    (fun _ hs _ hN hN0 => C.rem_bound hPP hs hN hN0)
    (fun _ _ => le_rfl)

/-- **`Pos170Premises.micro_upper` discharged with uniform error `1 / 10 ^ 50`** across all
20 band-15 subintervals `s ∈ Pos170.segs`. -/
theorem micro_upper_of_cert_uniform (hM : MertensRSPremise) (hPP : TransferPPStatement deepColumn)
    (C : MicroSubintervalCert) :
    ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      Pos170.microSum s N ≤ (((s.2.2.2 : ℚ) : ℝ) + (1 / 10 ^ 50 : ℝ)) * H N :=
  micro_upper_of_presieve_level hM C.θ C.θ_ge C.eMain
    (fun _ => (1 / 10 ^ 80 + 1 / 10 ^ 60 : ℝ)) (fun _ => (1 / 10 ^ 50 : ℝ))
    C.main_bound
    (fun _ hs _ hN hN0 => C.rem_bound hPP hs hN hN0)
    (fun s hs => errMicOfCert_le C s hs)

end GoldbachBelowTwo.Upper170
