import GoldbachBelowTwo.Upper170.AngleSum.AbelDefs

/-!
# Partial summation of `1/(t (L - log t))` against `π` with Dusart's bounds (proved)

`∑_{⌊A⌋ < k ≤ ⌊D⌋} 1_prime(k) f(k) ≤ ε f(A)h(A) + (1+ε) ∫_A^D f h'`, `h = t/log t`,
`ε = 1/l₀ + 2.53816/l₀²`, and `f h' ≤ 1/(t log t (L - log t))`.
-/

open Real Finset MeasureTheory intervalIntegral

namespace GoldbachBelowTwo.Upper170

noncomputable def abEps (l0 : ℝ) : ℝ := 1 / l0 + 2.53816 / l0 ^ 2

theorem abel_main (hD : DusartBounds) {L A D l0 : ℝ} (hA : 88789 ≤ A) (hAD : A ≤ D)
    (hl0 : 0 < l0) (hlA : l0 ≤ Real.log A) (hDL : Real.log D < L - 1) :
    ∑ k ∈ Ioc ⌊A⌋₊ ⌊D⌋₊, abF L k * primeInd k
      ≤ abEps l0 * (abF L A * abH A) + (1 + abEps l0) * ∫ t in A..D, abF L t * abH' t := by
  have hε0 : 0 ≤ abEps l0 := by unfold abEps; positivity
  have hA0 : 0 < A := by linarith
  have hA1 : 1 < A := by linarith
  have hmem : ∀ t ∈ Set.Icc A D, 0 < t ∧ 1 < t ∧ Real.log t < L - 1 ∧ l0 ≤ Real.log t := by
    intro t ht
    have h0 : 0 < t := lt_of_lt_of_le hA0 ht.1
    exact ⟨h0, lt_of_lt_of_le hA1 ht.1, lt_of_le_of_lt (Real.log_le_log h0 ht.2) hDL,
      hlA.trans (Real.log_le_log hA0 ht.1)⟩
  have hLt : ∀ t ∈ Set.Icc A D, Real.log t < L := fun t ht => by linarith [(hmem t ht).2.2.1]
  have hderiv : ∀ t ∈ Set.Icc A D, HasDerivAt (abF L) (abF' L t) t :=
    fun t ht => hasDerivAt_abF (hmem t ht).1 (hLt t ht)
  have hint : IntegrableOn (deriv (abF L)) (Set.Icc A D) :=
    ((cont_abF' hA0 hLt).integrableOn_Icc).congr_fun
      (fun t ht => ((hderiv t ht).deriv).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul primeInd hA0.le hAD
    (fun t ht => (hderiv t ht).differentiableAt) hint
  rw [habel]
  have hI1 : IntegrableOn (fun t => deriv (abF L) t * ∑ k ∈ Icc 0 ⌊t⌋₊, primeInd k)
      (Set.Ioc A D) :=
    (integrableOn_mul_sum_Icc primeInd hA0.le hint).mono_set Set.Ioc_subset_Icc_self
  have hcont2 : ContinuousOn (fun t => (1 + abEps l0) * (abF' L t * abH t)) (Set.Icc A D) :=
    continuousOn_const.mul ((cont_abF' hA0 hLt).mul (cont_abH hA1))
  have hI2 : IntegrableOn (fun t => (1 + abEps l0) * (abF' L t * abH t)) (Set.Ioc A D) :=
    hcont2.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmono : ∫ t in Set.Ioc A D, (1 + abEps l0) * (abF' L t * abH t)
      ≤ ∫ t in Set.Ioc A D, deriv (abF L) t * ∑ k ∈ Icc 0 ⌊t⌋₊, primeInd k := by
    apply setIntegral_mono_on hI2 hI1 measurableSet_Ioc
    intro t ht
    have ht' : t ∈ Set.Icc A D := Set.Ioc_subset_Icc_self ht
    obtain ⟨h0, h1, h2, h3⟩ := hmem t ht'
    rw [(hderiv t ht').deriv, primeInd_sum]
    have hneg : abF' L t ≤ 0 := by
      unfold abF'
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      linarith
    have hpi : (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ (1 + abEps l0) * abH t := by
      calc (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ dusU t := hD.upper t h1
        _ ≤ _ := dusU_le_mul h0.le hl0 h3
        _ = (1 + abEps l0) * abH t := by unfold abEps abH; ring
    calc (1 + abEps l0) * (abF' L t * abH t) = abF' L t * ((1 + abEps l0) * abH t) := by ring
      _ ≤ abF' L t * (Nat.primeCounting ⌊t⌋₊ : ℝ) := mul_le_mul_of_nonpos_left hpi hneg
  rw [MeasureTheory.integral_const_mul, ← integral_of_le hAD] at hmono
  rw [primeInd_sum ⌊D⌋₊, primeInd_sum ⌊A⌋₊]
  -- boundary terms
  have hDm : D ∈ Set.Icc A D := ⟨hAD, le_rfl⟩
  have hAm : A ∈ Set.Icc A D := ⟨le_rfl, hAD⟩
  have hfD : 0 ≤ abF L D := by
    unfold abF; have := hLt D hDm; have := (hmem D hDm).1
    exact inv_nonneg.2 (mul_nonneg this.le (by linarith))
  have hfA : 0 ≤ abF L A := by
    unfold abF; have := hLt A hAm
    exact inv_nonneg.2 (mul_nonneg hA0.le (by linarith))
  have hb1 : abF L D * (Nat.primeCounting ⌊D⌋₊ : ℝ) ≤ abF L D * ((1 + abEps l0) * abH D) := by
    apply mul_le_mul_of_nonneg_left _ hfD
    obtain ⟨h0, h1, _, h3⟩ := hmem D hDm
    calc (Nat.primeCounting ⌊D⌋₊ : ℝ) ≤ dusU D := hD.upper D h1
      _ ≤ _ := dusU_le_mul h0.le hl0 h3
      _ = (1 + abEps l0) * abH D := by unfold abEps abH; ring
  have hb2 : abF L A * abH A ≤ abF L A * (Nat.primeCounting ⌊A⌋₊ : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hfA
    refine le_trans ?_ (hD.lower A hA)
    have hl : 0 < Real.log A := Real.log_pos hA1
    unfold abH dusL
    apply le_mul_of_one_le_right (div_nonneg hA0.le hl.le)
    have : 0 ≤ 1 / Real.log A + 2 / Real.log A ^ 2 := by positivity
    linarith
  -- integration by parts
  have hparts : ∫ t in A..D, (abF' L t * abH t + abF L t * abH' t)
      = abF L D * abH D - abF L A * abH A := by
    apply integral_eq_sub_of_hasDerivAt (f := fun t => abF L t * abH t)
    · intro t ht
      rw [Set.uIcc_of_le hAD] at ht
      exact (hderiv t ht).mul (hasDerivAt_abH (hmem t ht).2.1)
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hAD]
      exact ((cont_abF' hA0 hLt).mul (cont_abH hA1)).add
        ((cont_abF hA0 hLt).mul (cont_abH' hA1))
  rw [intervalIntegral.integral_add] at hparts
  · set P := ∫ t in A..D, abF' L t * abH t
    set I2 := ∫ t in A..D, abF L t * abH' t
    have hP : P = abF L D * abH D - abF L A * abH A - I2 := by linarith
    have key : (1 + abEps l0) * P = (1 + abEps l0) * (abF L D * abH D - abF L A * abH A - I2) := by
      rw [hP]
    nlinarith
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hAD]
    exact (cont_abF' hA0 hLt).mul (cont_abH hA1)
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hAD]
    exact (cont_abF hA0 hLt).mul (cont_abH' hA1)

theorem abF_mul_abH'_le {L t : ℝ} (ht : 1 < t) (hL : Real.log t < L) :
    abF L t * abH' t ≤ 1 / (t * Real.log t * (L - Real.log t)) := by
  have h0 : 0 < t := by linarith
  have hl : 0 < Real.log t := Real.log_pos ht
  have hd : 0 < L - Real.log t := by linarith
  have e : abF L t * abH' t = 1 / (t * Real.log t * (L - Real.log t)) * ((Real.log t - 1) / Real.log t) := by
    unfold abF abH'
    field_simp
  rw [e]
  have h1 : (Real.log t - 1) / Real.log t ≤ 1 := by
    rw [div_le_one hl]; linarith
  have h2 : 0 ≤ 1 / (t * Real.log t * (L - Real.log t)) := by positivity
  calc _ ≤ 1 / (t * Real.log t * (L - Real.log t)) * 1 := mul_le_mul_of_nonneg_left h1 h2
    _ = _ := mul_one _

end GoldbachBelowTwo.Upper170
