import ChenSections.UpperBranchComplete
import ChenSections.IntegratedZetaPerronFormula

/-!
# Sharpened Section 3 proposition on `log N ≥ 4600` (coefficient `0.0127`)

This file is an addition to Our-Proof's Section 2–3 Lean development (used with the
authors' permission). No existing declaration is modified. It re-runs the constant chain
of the ordinary AP error

  `4.02 → 4.05 → 4.1 → 4.2 → 4.4`

using `log x ≥ 4600` (instead of `log x ≥ 400`) in the final numeric step, which gives

  `3.818 → 3.848 → 3.853 → 3.854 → 3.855`

and hence the ordinary AP cost `E = 0.03516` in place of `0.0402`. The rest of the proof of
`UpperBranchSmallConductor.upper_proposition` is reused verbatim, yielding the
coefficient `0.0127` (net margin `11.2273 − 9.0704 − 0.03516 − 2.109 − 0.000007 − 0.0000003
= 0.0127327`).

Two private helpers of `UpperErrorCharacterNumeric.lean` (`sqrt_large`,
`normalized_zero_sum`) are copied verbatim below (as `sqrt_large'`,
`normalized_zero_sum'`), since private declarations cannot be used from another file.
-/

namespace ChenSections.UpperErrorCharacterZeros

open Finset Real UpperErrorCharacterDifference
noncomputable section

/-- Verbatim copy of the private `sqrt_large` in `UpperErrorCharacterNumeric.lean`. -/
private theorem sqrt_large' {x : ℝ} (hx : 0<x) (hL : 200≤log x) : 1000 ≤ sqrt x := by
  have he : (1000:ℝ)≤exp 10 := by
    calc
      _ ≤ 2^10 := by norm_num
      _ ≤ (exp 1)^10 := pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = _ := by rw [←exp_nat_mul]; norm_num
  calc
    _ ≤ _ := he
    _ ≤ _ := (le_log_iff_exp_le (sqrt_pos.mpr hx)).mp (by rw [log_sqrt hx.le]; linarith)

/-- Verbatim copy of the private `normalized_zero_sum` in `UpperErrorCharacterNumeric.lean`. -/
private theorem normalized_zero_sum' {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hn : χ≠1) (F : Finset ℂ) (hF : ∀ ρ ∈ F, ρ.re=1/2) {x Q : ℝ}
    (hx : 0<x) (hL : 200≤log x) (hQ : log (q:ℝ)≤Q) :
    let A := Q+8
    let V := log x/2+1
    ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat:ℝ)*‖zeroDifference ρ x (sqrt x)‖ ≤
      sqrt x*(10.13*(2*A+A*(1+V)+(1/2)*V^2+1+2.01*(A+2+V))) := by
  let M := ⌈sqrt x⌉₊
  have hs := sqrt_large' hx hL
  have hp := sqrt_pos.mpr hx
  have hm : sqrt x≤(M:ℝ) := Nat.le_ceil _
  have hm' : (M:ℝ)<sqrt x+1 := Nat.ceil_lt_add_one hp.le
  have hM : 1≤M := by exact_mod_cast (show (1:ℝ)≤M by linarith)
  have hm0 : 0<(M:ℝ) := hp.trans_le hm
  have hq : (1:ℝ)≤q := by exact_mod_cast NeZero.pos q
  have hq0 : 0<(q:ℝ) := by linarith
  have ha : log ((q:ℝ)+1)+7≤Q+8 := by
    have h := log_le_log (by positivity : 0<(q:ℝ)+1) (show (q:ℝ)+1≤2*q by linarith)
    rw [log_mul (by norm_num) hq0.ne'] at h
    linarith [log_two_lt_d9]
  have hav : 0≤log ((q:ℝ)+1)+7 := by linarith [log_nonneg (show 1≤(q:ℝ)+1 by linarith)]
  have hv : log M≤log x/2+1 := by
    have h := log_le_log hm0 (show (M:ℝ)≤2*sqrt x by linarith)
    rw [log_mul (by norm_num) hp.ne',log_sqrt hx.le] at h
    linarith [log_two_lt_d9]
  have hv0 := log_nonneg (show (1:ℝ)≤M by exact_mod_cast hM)
  have hs' : sqrt (x+sqrt x) ≤ 1.001*sqrt x := by
    have h := mul_le_mul_of_nonneg_right hs hp.le
    nlinarith only [sq_sqrt (x:=x) hx.le,sq_sqrt (x:=x+sqrt x) (by positivity),
      h,hp,sqrt_nonneg (x+sqrt x)]
  have hrat : 2*(x+sqrt x)/(sqrt x*M)≤2.01 := by
    rw [div_le_iff₀ (mul_pos hp hm0)]
    nlinarith only [mul_le_mul_of_nonneg_left hm hp.le,mul_le_mul_of_nonneg_left hs hp.le,
      sq_sqrt hx.le]
  have hr0 : 0≤2*(x+sqrt x)/(sqrt x*M) := by positivity
  have h' := finite_zero_difference_sum χ hn F hF hx hp M hM
  apply h'.trans
  let a := log ((q:ℝ)+1)+7
  let v := log (M:ℝ)
  let C := 2*a+a*(1+v)+(1/2)*v^2+1+(2*(x+sqrt x)/(sqrt x*M))*(a+2+v)
  let D := 2*(Q+8)+(Q+8)*(1+(log x/2+1))+(1/2)*(log x/2+1)^2+1+2.01*((Q+8)+2+(log x/2+1))
  have hc : 0≤C := by dsimp [C,a,v]; positivity
  have hcd : C≤D := by
    dsimp [C,D,a,v]
    gcongr
    exact hav.trans ha
  calc
    _ = ((2/0.1978)*sqrt (x+sqrt x))*C := by dsimp [C,a,v]; ring
    _ ≤ (10.13*sqrt x)*D := by
      apply mul_le_mul _ hcd hc (by positivity)
      linarith only [hs',hp]
    _ = _ := by dsimp [D]; ring

/-- `finite_low_conductor_sum` on `log x ≥ 4600`: constant `3.818` instead of `4.02`.
(The polynomial divided by `L²` is decreasing; at `L = 4600` it equals `3.8175…`.) -/
theorem finite_low_conductor_sum_large {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hn : χ≠1) (F : Finset ℂ) (hF : ∀ ρ ∈ F, ρ.re=1/2) {x : ℝ}
    (hx : 0<x) (hL : 4600≤log x) (hq : log (q:ℝ)≤log x/2) :
    ∑ ρ ∈ F, ((analyticOrderAt χ.LFunction ρ).toNat:ℝ)*‖zeroDifference ρ x (sqrt x)‖ ≤
      3.818*sqrt x*log x^2 := by
  apply (normalized_zero_sum' χ hn F hF hx (by linarith) hq).trans
  have h : 10.13*(2*(log x/2+8)+(log x/2+8)*(1+(log x/2+1))+
      (1/2)*(log x/2+1)^2+1+2.01*((log x/2+8)+2+(log x/2+1))) ≤ 3.818*log x^2 := by
    nlinarith only [sq_nonneg (log x-4600),hL]
  exact (mul_le_mul_of_nonneg_left h (sqrt_nonneg x)).trans_eq (by ring)

end
end ChenSections.UpperErrorCharacterZeros

namespace ChenSections.DirichletWindowFormula
open UpperErrorCharacterDifference UpperErrorCharacterAbel UpperErrorCharacterZeros
open UpperErrorCharacterRemainder Zeta23.ThmE
noncomputable section

/-- `mangoldt_low_conductor_bound` on `log x ≥ 4600`: `3.848` instead of `4.05`. -/
theorem mangoldt_low_conductor_bound_large [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hprim : χ.IsPrimitive) {x : ℝ} (hx : 0 < x)
    (hL : 4600 ≤ Real.log x) (hqL : Real.log (q:ℝ) ≤ Real.log x/2)
    (hD : ExplicitFirstDifference χ x (Real.sqrt x)) :
    ‖mangoldtCharacter χ x‖ ≤ 3.848*Real.sqrt x*(Real.log x)^2 := by
  have h := mangoldt_bound_of_finite χ hq hprim hx (by linarith) hD (C:=3.818)
    (fun F hf => finite_low_conductor_sum_large χ (ne_one_of_primitive hq hprim) F hf hx hL hqL)
  norm_num at h ⊢
  exact h

/-- `mangoldt_low_conductor_actual` on `log x ≥ 4600`: `3.848` instead of `4.05`. -/
theorem mangoldt_low_conductor_actual_large [GeneralizedRiemannHypothesis] {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    (hq : 3 ≤ q) (hprim : χ.IsPrimitive) {x : ℝ} (hx : 0 < x)
    (hL : 4600 ≤ Real.log x) (hqL : Real.log (q:ℝ) ≤ Real.log x / 2) :
    ‖mangoldtCharacter χ x‖ ≤ 3.848*Real.sqrt x*(Real.log x)^2 :=
  mangoldt_low_conductor_bound_large χ (by omega) hprim hx hL hqL
    (actual_first_difference χ hprim (ne_one_of_primitive (by omega) hprim) hq
      hx (by linarith) (by linarith))

end
end ChenSections.DirichletWindowFormula

namespace ChenSections.UpperBranchMangoldt
open Real UpperErrorCharacterAbel

/-- Large-range analogue of the first field of `PrimitivePrimeBounds`: `3.853` instead of `4.1`. -/
theorem primitive_prime_bound_large [GeneralizedRiemannHypothesis]
    (x : ℝ) (r : ℕ) [NeZero r] (hx : 0<x) (hl : 4600≤log x) (hr : 3≤r) (hc : (r:ℝ)^2≤x)
    (χ : DirichletCharacter ℂ r) (hp : χ.IsPrimitive) (_hn : χ≠1) :
    ‖UpperErrorProjection.characterColumn (UpperProduct.primesAtMost x) χ‖ ≤
      3.853*sqrt x*log x := by
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hr
  have hh := log_le_log (pow_pos hr0 2) hc
  rw [log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  apply primes_from_mangoldt_budget χ hx (by linarith) (by nlinarith)
    (DirichletWindowFormula.mangoldt_low_conductor_actual_large χ hr hp hx hl (by linarith))
  intro t ht
  have hp0 := sqrt_pos.mpr hx
  have ht' := log_le_log hp0 ht.1
  rw [log_sqrt hx.le] at ht'
  exact DirichletWindowFormula.mangoldt_general_actual χ (by omega) hp (hp0.trans_le ht.1)
    (by linarith) (by linarith)

end ChenSections.UpperBranchMangoldt

namespace ChenSections.UpperBranchCharacterLift
open Finset Real DirichletCharacter UpperProduct UpperErrorProjection UpperErrorLowCharacter

/-- `lifted_at` on `log x ≥ 4600`, with margin `0.001` instead of `0.1`. -/
theorem lifted_at_large {x E : ℝ} {d : ℕ} (hx : 0<x) (hl : 4600≤log x) (hd : 1<d)
    (hd2 : (d:ℝ)^2≤x) (χ : DirichletCharacter ℂ d) (hχ : χ ≠ 1)
    (h : ∀ (r : ℕ) [NeZero r], 3≤r → (r:ℝ)^2≤x → ∀ ξ : DirichletCharacter ℂ r,
      ξ.IsPrimitive → ξ≠1 → ‖characterColumn (primesAtMost x) ξ‖ ≤ E*√x*log x) :
    ‖characterColumn (primesAtMost x) χ‖ ≤ (E+0.001)*√x*log x := by
  let _ : NeZero d := ⟨by omega⟩
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hc1 : 1 < χ.conductor := by
    have hne := χ.eq_one_iff_conductor_eq_one.not.mp hχ
    have hn := χ.conductor_ne_zero
    omega
  have hcle : χ.conductor ≤ d := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
  have hpr : χ.primitiveCharacter ≠ 1 := by
    intro he
    have hc := χ.primitiveCharacter_isPrimitive
    change χ.primitiveCharacter.conductor = χ.conductor at hc
    rw [he,conductor_one] at hc
    omega
  have hp := h χ.conductor (three_le_of_nonprincipal hc1 _ hpr)
    ((pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcle) 2).trans hd2)
    χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hpr
  have hp' := primitive_column χ (primesAtMost x) (fun p hp => (mem_filter.mp hp).2)
  have hlog : 2*log d ≤ log x := by
    have hh := log_le_log (by positivity : 0 < (d:ℝ)^2) hd2
    simpa only [log_pow,Nat.cast_ofNat] using hh
  have hs : 1000 ≤ √x := by
    have h11 := sqrt_above_log x hx (by linarith)
    nlinarith only [h11,hl]
  have hcost : (d.primeFactors.card:ℝ) ≤ 0.001*√x*log x := by
    have he := mul_le_mul_of_nonneg_right hs (show 0 ≤ log x by linarith)
    linarith only [he,hlog,primeFactors_card_le d (NeZero.ne d)]
  calc _ ≤ E*√x*log x + 0.001*√x*log x := hp'.trans (add_le_add hp hcost)
       _ = _ := by ring

end ChenSections.UpperBranchCharacterLift

namespace ChenSections.UpperErrorCharacterAP

open Finset UpperErrorProof UpperErrorProjection UpperProduct Real
open scoped Classical

/-- `ordinary_AP_of_closed_nonprincipal` with the sharpened constants
`3.854 → 3.855` (instead of `4.2 → 4.4`). -/
theorem ordinary_AP_of_closed_nonprincipal_large (N d : ℕ) [NeZero d] (hc : N.Coprime d)
    (hd : 2 ≤ d.totient) (hdN : d ≤ N) (hL : 4600 ≤ log N)
    (hχ : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
        ‖characterColumn (primesAtMost N) χ‖ ≤ 3.854*sqrt N*log N) :
    |((progressionPrimes N d).card:ℝ) - (ordinaryPrimes N).card/(d.totient:ℝ)| ≤
      3.855*sqrt N*log N := by
  have hn : N ≠ 0 := by rintro rfl; norm_num at hL
  have hN : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hlog : 0 ≤ log N := by linarith
  have hp (χ : DirichletCharacter ℂ d) (hχ' : χ ≠ 1) :
      ‖characterColumn (fullPrimes N) χ‖ ≤ 3.854*sqrt N*log N+1 := by
    by_cases hprime : N.Prime
    · have hset : primesAtMost (N:ℝ) = insert N (fullPrimes N) := by
        simp [primesAtMost,fullPrimes,Finset.range_add_one,Finset.filter_insert,hprime]
      have hnot : N ∉ fullPrimes N := by simp [fullPrimes]
      have heq : characterColumn (primesAtMost N) χ = χ (N:ZMod d) + characterColumn (fullPrimes N) χ := by
        simp only [hset,characterColumn,Finset.sum_insert hnot]
      have he : characterColumn (fullPrimes N) χ = characterColumn (primesAtMost N) χ - χ (N:ZMod d) := by
        rw [heq]; abel
      rw [he]
      exact (norm_sub_le _ _).trans (add_le_add (hχ χ hχ') (χ.norm_le_one _))
    · have hset : primesAtMost (N:ℝ) = fullPrimes N := by
        simp [primesAtMost,fullPrimes,Finset.range_add_one,Finset.filter_insert,hprime]
      rw [← hset]
      linarith only [hχ χ hχ']
  have hf := full_AP_character_bound N d hc (by positivity) hp
  have hrem := deleted_prime_bound (fullPrimes N) (NeZero.ne d) (fun p h => (mem_filter.mp h).2)
  have hnn : ((fullPrimes N).filter (fun p => p.Coprime d)).card ≤ (fullPrimes N).card :=
    card_le_card (filter_subset _ _)
  rw [← abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hnn))] at hrem
  have hr := progression_recenter hn hd _ _ _ hf hrem
  have hlogd : log d ≤ log N := log_le_log (by exact_mod_cast NeZero.pos d) (by exact_mod_cast hdN)
  have hs := sqrt_above_log (N:ℝ) hN (by linarith)
  have hs' : 10^6 ≤ sqrt N := by nlinarith only [hs,hL]
  have hb := mul_le_mul_of_nonneg_right hs' hlog
  apply hr.trans
  linarith only [hb,primeFactors_card_le d (NeZero.ne d),primeFactors_card_le N hn,hlogd,hL]

end ChenSections.UpperErrorCharacterAP

namespace ChenSections.UpperSharp
open Real Finset Manuscript UpperSupport UpperSupportProof UpperErrorProjection UpperProduct
open UpperBranchCharacterLift UpperBranchCanonicalSwitch UpperBranchSwitchAssembly
open UpperBranchSmallConductor

/-- Proposition `tail` (Section 3) with coefficient `0.0127`; same objects as
`Manuscript.UpperProposition`, which has coefficient `0.0059`. -/
def UpperPropositionSharp : Prop :=
  ∀ N : ℕ, Even N → 4600 ≤ Real.log N →
    0.0127 * singularSeries N * N / (Real.log N)^2 < (countedPrimes N).card

/-- Copy of `UpperBranchSmallConductor.upper_proposition` with the ordinary AP constant
`κ = 3.855` and the ordinary AP cost `E = 0.03516`. -/
theorem upper_proposition_sharp [GeneralizedRiemannHypothesis] (hpsi : IntegratedPsiBound) :
    UpperPropositionSharp := by
  have hp := UpperBranchComplete.primitive_prime_bounds
  intro N he hL
  have hN : N≠0 := by rintro rfl; norm_num at hL
  have hn : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hz : (N:ℝ)^(0.089:ℝ)=exp (0.089*log N) := by rw [rpow_def_of_pos hn,mul_comm]
  have hy : (N:ℝ)^(1/3:ℝ)=exp (log N/3) := by rw [rpow_def_of_pos hn]; congr 1; ring
  have ho : (11.2273-9.0704-0.03516)*upperScale N < upperOrdinaryDifference N := by
    unfold upperOrdinaryDifference upperScale
    rw [hz,hy,show log (N:ℝ)/3=(1/3)*log N by ring]
    apply UpperBranchFlexible.ordinary_with_error hpsi N hN he rfl hL 3.855 0.03516
      (by norm_num) (by norm_num) (by norm_num)
    intro d hd hc
    obtain ⟨hd0,hdH⟩ := mem_Icc.mp hd
    by_cases h1 : d=1
    · subst d; simp; positivity
    have h2 : d≠2 := by rintro rfl; exact (Nat.prime_two.coprime_iff_not_dvd.mp hc) (even_iff_two_dvd.mp he)
    have hd2 := UpperBranchWide.modulus_sq_le hL hdH
    have hdN : d≤N := by
      exact_mod_cast (show (d:ℝ) ≤ N by nlinarith [show (1:ℝ)≤d by exact_mod_cast hd0,sq_nonneg ((d:ℝ)-1)])
    have hphi : 2≤d.totient := by
      have hh := Nat.totient_pos.mpr hd0
      have hne : d.totient≠1 := by intro hh; rcases Nat.totient_eq_one_iff.mp hh with hh|hh <;> contradiction
      omega
    let _ : NeZero d := ⟨by omega⟩
    apply UpperErrorCharacterAP.ordinary_AP_of_closed_nonprincipal_large N d hc.symm hphi hdN hL
    intro χ hχ
    have hh := lifted_at_large (E:=3.853) hn hL (by omega) hd2 χ hχ
      (fun r _ => UpperBranchMangoldt.primitive_prime_bound_large N r hn hL)
    rwa [show (3.853:ℝ)+0.001=3.854 by norm_num] at hh
  have hw : upperSwitchedHalfCharge N ≤ (2.109+0.000007)*upperScale N := by
    unfold upperSwitchedHalfCharge upperScale
    rw [hz,hy]
    apply switched_from_row hpsi N hN he rfl hL (fun _ hx => UpperErrorPrimeCount.prime_count_above_y hpsi hL hx)
      _ (switched_row N hN rfl hL)
    exact UpperBranchBlockBudget.block_error_of_small_windows N hn rfl hL _
      (fun d hd => UpperBranchCanonicalSwitch.switched_support hpsi N he rfl hL d hd) (small_windows hp N hL)
  obtain ⟨hz',hy',hcube⟩ := tail_cutoffs N hL
  have hc := tail_chen N _ _ hz' hy' hcube.ge
  change upperOrdinaryDifference N - upperSwitchedHalfCharge N -
    2*N/(N:ℝ)^(0.089:ℝ) - (N:ℝ)^(1/3:ℝ) - 1 ≤ ((countedPrimes N).card:ℝ) at hc
  have hr := upperResidual_lt N hL
  unfold upperResidual at hr
  have hs : 0≤upperScale N := div_nonneg (mul_nonneg (singularSeries_pos N).le hn.le) (sq_nonneg _)
  have hnet : 0.0127*upperScale N < (countedPrimes N).card := by linarith only [ho,hw,hc,hr,hs]
  simpa only [upperScale,div_eq_mul_inv,mul_assoc] using hnet

end ChenSections.UpperSharp

namespace ChenSections

/-- Proposition `tail` (Section 3) under GRH with the sharpened coefficient `0.0127`. -/
theorem section_three_sharp_under_grh [GeneralizedRiemannHypothesis] :
    ∀ N : ℕ, Even N → 4600 ≤ Real.log N →
      0.0127 * Manuscript.singularSeries N * N / (Real.log N)^2 <
        (Manuscript.countedPrimes N).card :=
  UpperSharp.upper_proposition_sharp IntegratedZetaPerron.integrated_psi_bound

end ChenSections
