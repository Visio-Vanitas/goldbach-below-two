import GoldbachBelowTwo.Upper170.AngleSum.Params

/-!
# The large-`r` Dusart sum (hypothesis `hL` of `angle_of_dusart`, modulo `AngleRecipSum`)

Each term is `≤ dusU(top)` (drop `dusL ≥ 0`). For `r ≤ X := N^{θ'}`: `dusU(top) ≤ top ≤ X^{1/b}`,
total `≤ 2 X^{1+1/b} = 2 N^{1-κ} ≤ (N/log N)·12/(κ³ L₀²)`. For `r > X`: `top ≤ N/r` and
`dusU(top) ≤ (1+ε₀) (N/r)/log(N/r)`, `ε₀ = 1/l₀ + 2.53816/l₀²`, `l₀ = θ' L₀`.
-/

open Real

namespace GoldbachBelowTwo.Upper170

/-- `l₀ = θ' L₀`. -/
noncomputable def angleL1 : ℝ := thetaC * angleL0

/-- `ε₀ = 1/l₀ + 2.53816/l₀²`. -/
noncomputable def angleEps : ℝ := 1 / angleL1 + 2.53816 / angleL1 ^ 2

/-- Error from the lower range `r ≤ N^{θ'}`. -/
noncomputable def angleE1 : ℝ := 12 / (angleKappa ^ 3 * angleL0 ^ 2)

theorem angleL1_pos : 0 < angleL1 := by
  unfold angleL1; have := angleL0_ge; have := thetaC_pos; positivity

theorem term_le_dusU {N R0 r : ℕ} (hR0 : 88790 ≤ R0) (hr : r ∈ angleSmall N) (hrR : ¬ r ≤ R0) :
    max 0 (dusU (angleTop b170 N r) - dusL ((r - 1 : ℕ) : ℝ)) ≤ dusU (angleTop b170 N r)
      ∧ r ≤ angleTop b170 N r := by
  have hb : (0 : ℝ) < b170 := by unfold b170; norm_num
  have hb1 : b170 ≤ 1 := by unfold b170; norm_num
  have htop := le_angleTop hb hb1 hr (by omega)
  refine ⟨?_, htop⟩
  have h1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
  have h2 : (1 : ℝ) ≤ (angleTop b170 N r : ℝ) := by exact_mod_cast (by omega : 1 ≤ angleTop b170 N r)
  have hL := dusL_nonneg (by linarith) (Real.log_nonneg h1)
  have hU := dusU_nonneg (by linarith) (Real.log_nonneg h2)
  exact max_le hU (by linarith)

/-- Lower range. -/
theorem lower_range_le {N R0 : ℕ} (hR0 : 88790 ≤ R0) (hN : E 7 14000 ≤ N) :
    (∑ r ∈ ((angleSmall N).filter (fun r => ¬ r ≤ R0)).filter (fun r : ℕ => (r : ℝ) ≤ (N : ℝ) ^ thetaC),
      max 0 (dusU (angleTop b170 N r) - dusL ((r - 1 : ℕ) : ℝ)))
      ≤ N / Real.log N * angleE1 := by
  have hN0 : 0 < N := N_pos_of_E hN
  have hL0 := angleL0_le_log hN
  clear hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  set X : ℝ := (N : ℝ) ^ thetaC with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow hN1 thetaC_pos.le
  have hbinv : 0 ≤ b170⁻¹ := by unfold b170; norm_num
  have hterm : ∀ r ∈ ((angleSmall N).filter (fun r => ¬ r ≤ R0)).filter
      (fun r : ℕ => (r : ℝ) ≤ X), max 0 (dusU (angleTop b170 N r) - dusL ((r - 1 : ℕ) : ℝ))
        ≤ X ^ b170⁻¹ := by
    intro r hr
    simp only [Finset.mem_filter] at hr
    obtain ⟨h1, h2⟩ := term_le_dusU hR0 hr.1.1 hr.1.2
    have htop : (88791 : ℝ) ≤ (angleTop b170 N r : ℝ) := by
      exact_mod_cast (by omega : 88791 ≤ angleTop b170 N r)
    have h3 := dusU_le_self (x := (angleTop b170 N r : ℝ)) (by linarith)
      (three_le_log (by linarith))
    have h4 : (angleTop b170 N r : ℝ) ≤ (r : ℝ) ^ b170⁻¹ := by
      unfold angleTop
      calc ((min ((N - 1) / r) ⌊(r : ℝ) ^ b170⁻¹⌋₊ : ℕ) : ℝ) ≤ (⌊(r : ℝ) ^ b170⁻¹⌋₊ : ℝ) := by
            exact_mod_cast min_le_right _ _
        _ ≤ _ := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have h5 : (r : ℝ) ^ b170⁻¹ ≤ X ^ b170⁻¹ :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hr.2 hbinv
    linarith
  have hsub : ((angleSmall N).filter (fun r => ¬ r ≤ R0)).filter (fun r : ℕ => (r : ℝ) ≤ X) ⊆
      Finset.range (⌊X⌋₊ + 1) := by
    intro r hr
    simp only [Finset.mem_filter] at hr
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.le_floor hr.2
  have hcard : ((((angleSmall N).filter (fun r => ¬ r ≤ R0)).filter
      (fun r : ℕ => (r : ℝ) ≤ X)).card : ℝ) ≤ 2 * X := by
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    have h' : ((((angleSmall N).filter (fun r => ¬ r ≤ R0)).filter
      (fun r : ℕ => (r : ℝ) ≤ X)).card : ℝ) ≤ (⌊X⌋₊ : ℝ) + 1 := by exact_mod_cast this
    have := Nat.floor_le (by linarith : 0 ≤ X)
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hXb : 0 ≤ X ^ b170⁻¹ := Real.rpow_nonneg (by linarith) _
  refine (mul_le_mul_of_nonneg_right hcard hXb).trans ?_
  -- `2 X · X^{1/b} = 2 N^{1-κ} = 2 N / N^κ`
  have hpow : X * X ^ b170⁻¹ = (N : ℝ) / (N : ℝ) ^ angleKappa := by
    rw [hX, ← Real.rpow_mul hNr.le, ← Real.rpow_add hNr, thetaC_exp,
      Real.rpow_sub hNr, Real.rpow_one]
  have hL0' := angleL0_ge
  have hk := angleKappa_pos
  set L := Real.log N
  have hLpos : 0 < L := by linarith
  have hP := cube_le_rpow hN0 hk.le hLpos.le
  have hc : 0 < (angleKappa * L) ^ 3 / 6 := by positivity
  have hP0 : 0 < (N : ℝ) ^ angleKappa := lt_of_lt_of_le hc hP
  calc 2 * X * X ^ b170⁻¹ = 2 * ((N : ℝ) / (N : ℝ) ^ angleKappa) := by rw [← hpow]; ring
    _ ≤ 2 * ((N : ℝ) / ((angleKappa * L) ^ 3 / 6)) := by
        gcongr
    _ = N / L * (12 / (angleKappa ^ 3 * L ^ 2)) := by
        field_simp; ring
    _ ≤ N / L * angleE1 := by
        unfold angleE1
        apply mul_le_mul_of_nonneg_left _ (div_nonneg hNr.le hLpos.le)
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (by linarith) hL0 2

end GoldbachBelowTwo.Upper170
