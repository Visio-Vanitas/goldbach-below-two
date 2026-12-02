import GoldbachBelowTwo.Upper170.AngleSum.Abel
import GoldbachBelowTwo.Upper170.AngleSum.Large

/-!
# Discharging `AngleRecipSum` from Dusart's bounds (proved)

With `A = N^{θ'}`, `D = √N`, `L = log N`: the prime sum is at most
`ε f(A)h(A) + (1+ε) ∫_A^D dw/(w log w (L - log w)) = (1/L)(ε/(θ'(1-θ')L) + (1+ε) J')`,
where `J' = ∫_{θ'}^{1/2} du/(u(1-u))` (`integral_radial`). Hence `AngleRecipSum θ' (3ε₀) N`.
-/

open Real Finset MeasureTheory intervalIntegral

namespace GoldbachBelowTwo.Upper170

theorem thetaC_ge : 2 / 5 ≤ thetaC := by
  unfold thetaC; have := angleKappa_le; nlinarith

theorem thetaC_le_half : thetaC ≤ 1 / 2 := by
  have := thetaC_lt; linarith

theorem angleRecipSum_of_dusart (hD : DusartBounds) {N : ℕ} (hN : E 7 14000 ≤ N) :
    AngleRecipSum thetaC (3 * abEps angleL1) N := by
  have hN0 : 0 < N := N_pos_of_E hN
  have hL0 := angleL0_le_log hN
  clear hN
  have hL0' := angleL0_ge
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hth := thetaC_ge
  have hth2 := thetaC_le_half
  set L := Real.log N with hLdef
  have hL6 : (10 : ℝ) ^ 6 ≤ L := hL0'.trans hL0
  set A : ℝ := (N : ℝ) ^ thetaC with hAdef
  set D : ℝ := Real.sqrt N with hDdef
  have hlogA : Real.log A = thetaC * L := Real.log_rpow hNr _
  have hlogD : Real.log D = L / 2 := Real.log_sqrt hNr.le
  have hA0 : 0 < A := Real.rpow_pos_of_pos hNr _
  have hl1 : angleL1 ≤ Real.log A := by
    rw [hlogA]; unfold angleL1; exact mul_le_mul_of_nonneg_left hL0 (by linarith)
  have hl1' : (88789 : ℝ) ≤ angleL1 := by
    unfold angleL1
    have : (10 : ℝ) ^ 6 = 1000000 := by norm_num
    nlinarith
  have hA : (88789 : ℝ) ≤ A := by
    have h1 := Real.add_one_le_exp (Real.log A)
    rw [Real.exp_log hA0] at h1
    linarith
  have hAD : A ≤ D := by
    rw [hDdef, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN1 hth2
  have hDL : Real.log D < L - 1 := by rw [hlogD]; linarith
  have hl1pos := angleL1_pos
  have habel := abel_main hD hA hAD hl1pos hl1 hDL
  -- the radial integral
  have hA1 : 1 < A := by linarith
  have hDN : D < N := by
    rw [hDdef]
    have h1 : (1 : ℝ) < N := by
      by_contra h; push_neg at h
      have : L ≤ 0 := Real.log_nonpos hNr.le h
      linarith
    have hs := Real.mul_self_sqrt hNr.le
    have hs0 := Real.sqrt_nonneg (N : ℝ)
    nlinarith
  have hLt : ∀ t ∈ Set.Icc A D, Real.log t < L := by
    intro t ht
    have := Real.log_le_log (by linarith [ht.1]) ht.2
    linarith
  have hrad := integral_radial (V := (N : ℝ)) hA1 hAD hDN
  have hmono : (∫ t in A..D, abF L t * abH' t)
      ≤ ∫ w in A..D, 1 / (w * Real.log w * (Real.log N - Real.log w)) := by
    apply intervalIntegral.integral_mono_on hAD
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hAD]
      exact (cont_abF (by linarith) hLt).mul (cont_abH' hA1)
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hAD]
      exact cont_radial hA1 hLt
    · intro t ht
      exact abF_mul_abH'_le (lt_of_lt_of_le hA1 ht.1) (hLt t ht)
  rw [hrad, hlogA, hlogD] at hmono
  have hLpos : 0 < L := by linarith
  have hJ : (∫ u in thetaC..(1 / 2), 1 / (u * (1 - u)))
      = Real.log (1 - thetaC) - Real.log thetaC := by
    rw [AngleIntegral.integral_inv_mul_one_sub (by linarith) hth2 (by norm_num)]
    norm_num
  have hrad' : (Real.log (Real.log D) - Real.log (L - L / 2)) / L
        - (Real.log (thetaC * L) - Real.log (L - thetaC * L)) / L
      = (Real.log (1 - thetaC) - Real.log thetaC) / L := by
    rw [hlogD]
    have e1 : L - L / 2 = L / 2 := by ring
    have e2 : L - thetaC * L = (1 - thetaC) * L := by ring
    rw [e1, e2, Real.log_mul (by linarith) hLpos.ne', Real.log_mul (by linarith) hLpos.ne']
    ring
  -- `hmono` mentions `log (log D)`; normalize
  have hmono' : (∫ t in A..D, abF L t * abH' t)
      ≤ (Real.log (1 - thetaC) - Real.log thetaC) / L := by
    rw [← hrad']; convert hmono using 3; rw [hlogD]
  -- boundary term `f(A) h(A) = 1/(θ'(1-θ')L²)`
  have hfh : abF L A * abH A ≤ 1 / L := by
    unfold abF abH
    rw [hlogA]
    have hc : 1 ≤ thetaC * (1 - thetaC) * L := by nlinarith
    have e : (A * (L - thetaC * L))⁻¹ * (A / (thetaC * L))
        = 1 / L * (1 / (thetaC * (1 - thetaC) * L)) := by
      field_simp
    rw [e]
    have : 1 / (thetaC * (1 - thetaC) * L) ≤ 1 := by
      rw [div_le_one (by linarith)]; exact hc
    calc 1 / L * (1 / (thetaC * (1 - thetaC) * L)) ≤ 1 / L * 1 :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 / L := mul_one _
  -- the sum over `r` is the Abel sum restricted
  have hsum : (∑ r ∈ (angleSmall N).filter (fun r : ℕ => (N : ℝ) ^ thetaC < (r : ℝ)),
      1 / ((r : ℝ) * Real.log (N / r))) ≤ ∑ k ∈ Ioc ⌊A⌋₊ ⌊D⌋₊, abF L k * primeInd k := by
    have hcongr : ∀ r ∈ (angleSmall N).filter (fun r : ℕ => (N : ℝ) ^ thetaC < (r : ℝ)),
        1 / ((r : ℝ) * Real.log (N / r)) = abF L r * primeInd r := by
      intro r hr
      simp only [angleSmall, Finset.mem_filter, Finset.mem_range] at hr
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.1.2.1.pos
      unfold abF primeInd
      rw [if_pos hr.1.2.1, mul_one, one_div, Real.log_div hNr.ne' hr0.ne']
    rw [Finset.sum_congr rfl hcongr]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro r hr
      simp only [angleSmall, Finset.mem_filter, Finset.mem_range] at hr
      rw [Finset.mem_Ioc]
      refine ⟨(Nat.floor_lt hA0.le).2 hr.2, Nat.le_floor ?_⟩
      have hsq : ((r : ℝ)) ^ 2 ≤ N := by
        have : r * r ≤ N := hr.1.2.2.le
        have : ((r * r : ℕ) : ℝ) ≤ N := by exact_mod_cast this
        push_cast at this; nlinarith
      calc (r : ℝ) = Real.sqrt ((r : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg _)).symm
        _ ≤ D := Real.sqrt_le_sqrt hsq
    · intro k hk _
      rw [Finset.mem_Ioc] at hk
      have hkA : A < k := (Nat.floor_lt hA0.le).1 hk.1
      have hkD : (k : ℝ) ≤ D := le_trans (Nat.cast_le.2 hk.2) (Nat.floor_le (by linarith))
      have hk0 : (0 : ℝ) < k := by linarith
      have := hLt k ⟨hkA.le, hkD⟩
      have hp : 0 ≤ primeInd k := by unfold primeInd; split_ifs <;> norm_num
      unfold abF
      exact mul_nonneg (inv_nonneg.2 (mul_nonneg hk0.le (by linarith))) hp
  -- assemble
  unfold AngleRecipSum
  refine hsum.trans (habel.trans ?_)
  have hε : 0 ≤ abEps angleL1 := by unfold abEps; positivity
  have hJ2 : (∫ u in thetaC..(1 / 2), 1 / (u * (1 - u))) ≤ 2 := by
    have := integral_thetaC_le
    have := angle_integral_170_bounds.2
    have := angleKappa_le
    linarith
  have hJ0 : 0 ≤ (∫ u in thetaC..(1 / 2), 1 / (u * (1 - u))) := by
    rw [hJ]
    have : Real.log thetaC ≤ Real.log (1 - thetaC) := Real.log_le_log (by linarith) (by linarith)
    linarith
  rw [← hJ] at hmono'
  set J' := ∫ u in thetaC..(1 / 2), 1 / (u * (1 - u))
  have h1 : abEps angleL1 * (abF L A * abH A) ≤ abEps angleL1 * (1 / L) :=
    mul_le_mul_of_nonneg_left hfh hε
  have h2 : (1 + abEps angleL1) * (∫ t in A..D, abF L t * abH' t)
      ≤ (1 + abEps angleL1) * (J' / L) := mul_le_mul_of_nonneg_left hmono' (by linarith)
  have e : 1 / L * (J' + 3 * abEps angleL1)
      = abEps angleL1 * (1 / L) + (1 + abEps angleL1) * (J' / L)
        + abEps angleL1 * ((2 - J') / L) := by
    field_simp; ring
  rw [e]
  have h3 : 0 ≤ abEps angleL1 * ((2 - J') / L) :=
    mul_nonneg hε (div_nonneg (by linarith) hLpos.le)
  linarith

end GoldbachBelowTwo.Upper170
