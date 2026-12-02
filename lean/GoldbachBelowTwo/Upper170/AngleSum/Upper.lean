import GoldbachBelowTwo.Upper170.AngleSum.Large

/-!
# Upper range `r > N^{θ'}` of the large-`r` Dusart sum (modulo `AngleRecipSum`)
-/

open Real

namespace GoldbachBelowTwo.Upper170

theorem recip_nonneg {N r : ℕ} (hr : r ∈ angleSmall N) :
    0 ≤ 1 / ((r : ℝ) * Real.log (N / r)) := by
  simp only [angleSmall, Finset.mem_filter, Finset.mem_range] at hr
  have h0 : (0 : ℝ) < r := by exact_mod_cast hr.2.1.pos
  have h1 : (1 : ℝ) ≤ (N : ℝ) / r := by
    rw [le_div_iff₀ h0, one_mul]; exact_mod_cast hr.1.le
  have := Real.log_nonneg h1
  positivity

theorem upper_range_le {N R0 : ℕ} {e3 : ℝ} (hR0 : 88790 ≤ R0) (hN : E 7 14000 ≤ N)
    (hR : AngleRecipSum thetaC e3 N) :
    (∑ r ∈ ((angleSmall N).filter (fun r => ¬ r ≤ R0)).filter
        (fun r : ℕ => ¬ (r : ℝ) ≤ (N : ℝ) ^ thetaC),
      max 0 (dusU (angleTop b170 N r) - dusL ((r - 1 : ℕ) : ℝ)))
      ≤ (1 + angleEps) * N * (1 / Real.log N *
          ((∫ u in thetaC..(1 / 2), 1 / (u * (1 - u))) + e3)) := by
  have hN0 : 0 < N := N_pos_of_E hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hL0 := angleL0_le_log hN
  clear hN
  have hth := thetaC_pos
  have hl1 := angleL1_pos
  have hEps : 0 ≤ angleEps := by unfold angleEps; positivity
  set X : ℝ := (N : ℝ) ^ thetaC with hX
  have hXpos : 0 < X := Real.rpow_pos_of_pos hNr _
  have hlogX : Real.log X = thetaC * Real.log N := Real.log_rpow hNr _
  have hterm : ∀ r ∈ ((angleSmall N).filter (fun r => ¬ r ≤ R0)).filter
      (fun r : ℕ => ¬ (r : ℝ) ≤ X), max 0 (dusU (angleTop b170 N r) - dusL ((r - 1 : ℕ) : ℝ))
        ≤ (1 + angleEps) * N * (1 / ((r : ℝ) * Real.log (N / r))) := by
    intro r hr
    simp only [Finset.mem_filter] at hr
    obtain ⟨h1, h2⟩ := term_le_dusU hR0 hr.1.1 hr.1.2
    have hrX : X < r := lt_of_not_ge hr.2
    have hr0 : (0 : ℝ) < r := lt_trans hXpos hrX
    have hrt : (r : ℝ) ≤ (angleTop b170 N r : ℝ) := by exact_mod_cast h2
    have htop : (88791 : ℝ) ≤ (angleTop b170 N r : ℝ) := by
      have : (88791 : ℝ) ≤ r := by exact_mod_cast (by omega : 88791 ≤ r)
      linarith
    -- log top ≥ θ' L₀
    have hlt : angleL1 ≤ Real.log (angleTop b170 N r : ℝ) := by
      have a1 : Real.log X ≤ Real.log r := Real.log_le_log hXpos hrX.le
      have a2 : Real.log r ≤ Real.log (angleTop b170 N r : ℝ) := Real.log_le_log hr0 hrt
      have a3 : angleL1 ≤ Real.log X := by
        rw [hlogX]; unfold angleL1; exact mul_le_mul_of_nonneg_left hL0 hth.le
      linarith
    have hU := dusU_le_mul (by linarith) hl1 hlt
    -- top ≤ N / r
    have htN : (angleTop b170 N r : ℝ) ≤ (N : ℝ) / r := by
      unfold angleTop
      calc ((min ((N - 1) / r) ⌊(r : ℝ) ^ b170⁻¹⌋₊ : ℕ) : ℝ) ≤ (((N - 1) / r : ℕ) : ℝ) := by
            exact_mod_cast min_le_left _ _
        _ ≤ ((N - 1 : ℕ) : ℝ) / r := Nat.cast_div_le
        _ ≤ (N : ℝ) / r := by
            apply div_le_div_of_nonneg_right _ hr0.le
            exact_mod_cast Nat.sub_le N 1
    have he : Real.exp 1 ≤ (angleTop b170 N r : ℝ) := by
      have := Real.exp_one_lt_d9; linarith
    have hmono := div_log_mono he htN
    have hc : 1 + 1 / angleL1 + 2.53816 / angleL1 ^ 2 = 1 + angleEps := by
      unfold angleEps; ring
    rw [hc] at hU
    have hfin : (N : ℝ) / r / Real.log (N / r) = N * (1 / ((r : ℝ) * Real.log (N / r))) := by
      rw [div_div, mul_one_div]
    calc max 0 (dusU (angleTop b170 N r) - dusL ((r - 1 : ℕ) : ℝ))
        ≤ dusU (angleTop b170 N r) := h1
      _ ≤ (1 + angleEps) * ((angleTop b170 N r : ℝ) / Real.log (angleTop b170 N r : ℝ)) := hU
      _ ≤ (1 + angleEps) * ((N : ℝ) / r / Real.log (N / r)) :=
          mul_le_mul_of_nonneg_left hmono (by linarith)
      _ = _ := by rw [hfin]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ hR
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    simp only [Finset.mem_filter] at hr ⊢
    exact ⟨hr.1.1, lt_of_not_ge hr.2⟩
  · intro r hr _
    exact recip_nonneg (Finset.mem_filter.1 hr).1

end GoldbachBelowTwo.Upper170
