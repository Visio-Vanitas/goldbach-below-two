import GoldbachBelowTwo.Distribution.WP57.TruncationStatements

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# WP-7 (T5 and T6): Prime reciprocal sums via Dusart's `θ` bound

Formalizes the partial-summation derivation of the prime reciprocal sum error bounds
from `DusartThetaPremise` (`transfer.tex`, "Here is the finite error when using the rough
quotient kernel", and `marked-quadrature.md`):

* **T6 (`recipPrimeSum_of_dusart`)**: for `0 < M`, `0 < α`, `log M ≤ 2 log N`, `10^12 ≤ N^α`,
  `α ≤ u < v ≤ 1`,
  `|recipSum N M u v - log (v / u)| ≤ (2/10)/(α L)^2 * (log(1/α) + 2/(α L)) + 4/(N^α - 1) + 4/(α N^α)`.
* **T5 (`omegaIntervalErrorDeep_of_dusart`)**: for `α = 10^{-320}`, `0 < M`, `N ≥ E_7(14000)`,
  `log M ≤ 2 log N`, `α ≤ a < b ≤ 1`,
  `|recipSum N M a b - log (b / a)| ≤ 10/(α L)^2 + 2 N^{-α}`
  (proved directly by integrating `|θ(t) - t| · |(1/(t log t))'|` without picking up a
  `log(1/α)` factor).
-/

open Real Finset MeasureTheory intervalIntegral

namespace GoldbachBelowTwo.Distribution.WP57

open GoldbachBelowTwo GoldbachBelowTwo.Distribution

/-! ### Partial-summation kernel `f(t) = 1 / (t log t)` -/

private noncomputable def t56F (t : ℝ) : ℝ := (t * Real.log t)⁻¹

private noncomputable def t56F' (t : ℝ) : ℝ := -(Real.log t + 1) / (t * Real.log t) ^ 2

private noncomputable def primeLog (k : ℕ) : ℝ := if k.Prime then Real.log k else 0

private lemma sum_primeLog_Icc (x : ℝ) :
    ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, primeLog k = thetaCheb x := by
  have hIcc : Finset.Icc 0 ⌊x⌋₊ = Finset.range (⌊x⌋₊ + 1) := by
    ext k; simp
  rw [hIcc]
  unfold primeLog thetaCheb
  rw [Finset.sum_filter]

private lemma sum_inv_prime_eq_abel {A B : ℝ} (hA : 1 < A) :
    ∑ p ∈ (Finset.range (⌊B⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ A < (p : ℝ)), (1 / (p : ℝ))
      = ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, t56F k * primeLog k := by
  have hA0 : 0 ≤ A := by linarith
  have hset : (Finset.range (⌊B⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ A < (p : ℝ))
      = (Finset.Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Nat.lt_succ_iff,
      Nat.floor_lt hA0]
    tauto
  rw [hset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold t56F primeLog
  split_ifs with hp
  · have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hp.one_lt
    have hk0 : (k : ℝ) ≠ 0 := by linarith
    have hlog0 : Real.log (k : ℝ) ≠ 0 := (Real.log_pos hk1).ne'
    field_simp
  · simp

private lemma hasDerivAt_t56F {t : ℝ} (ht : 1 < t) : HasDerivAt t56F (t56F' t) t := by
  have ht0 : 0 < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos ht
  have h1 : HasDerivAt (fun x => x * Real.log x) (1 * Real.log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')
  have hne : t * Real.log t ≠ 0 := (mul_pos ht0 hlog).ne'
  have h2 := h1.inv hne
  show HasDerivAt (fun x => (x * Real.log x)⁻¹) (t56F' t) t
  convert h2 using 1
  unfold t56F'
  field_simp

private lemma t56F_pos {t : ℝ} (ht : 1 < t) : 0 < t56F t := by
  unfold t56F
  exact inv_pos.2 (mul_pos (by linarith) (Real.log_pos ht))

private lemma t56F'_neg {t : ℝ} (ht : 1 < t) : t56F' t < 0 := by
  unfold t56F'
  have ht0 : 0 < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos ht
  exact div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos (mul_pos ht0 hlog))

private lemma cont_log_Icc {A B : ℝ} (hA : 0 < A) : ContinuousOn Real.log (Set.Icc A B) :=
  Real.continuousOn_log.mono fun x hx => by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact (lt_of_lt_of_le hA hx.1).ne'

private lemma cont_t56F_Icc {A B : ℝ} (hA : 1 < A) : ContinuousOn t56F (Set.Icc A B) := by
  unfold t56F
  refine ContinuousOn.inv₀ (continuousOn_id.mul (cont_log_Icc (by linarith))) fun t ht => ?_
  exact (mul_pos (by linarith [ht.1]) (Real.log_pos (lt_of_lt_of_le hA ht.1))).ne'

private lemma cont_t56F'_Icc {A B : ℝ} (hA : 1 < A) : ContinuousOn t56F' (Set.Icc A B) := by
  unfold t56F'
  refine ContinuousOn.div ((cont_log_Icc (by linarith)).add continuousOn_const).neg
    ((continuousOn_id.mul (cont_log_Icc (by linarith))).pow 2) fun t ht => ?_
  exact pow_ne_zero 2 (mul_pos (by linarith [ht.1]) (Real.log_pos (lt_of_lt_of_le hA ht.1))).ne'

private lemma integral_t56F {A B : ℝ} (hA : 1 < A) (hAB : A ≤ B) :
    ∫ t in A..B, t56F t = Real.log (Real.log B) - Real.log (Real.log A) := by
  apply integral_eq_sub_of_hasDerivAt (f := Real.log ∘ Real.log)
  · intro t ht
    rw [Set.uIcc_of_le hAB] at ht
    have ht1 : 1 < t := lt_of_lt_of_le hA ht.1
    have ht0 : 0 < t := by linarith
    have hlog : 0 < Real.log t := Real.log_pos ht1
    have h1 := (Real.hasDerivAt_log hlog.ne').comp t (Real.hasDerivAt_log ht0.ne')
    convert h1 using 1
    unfold t56F
    field_simp
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hAB]
    exact cont_t56F_Icc hA

private lemma integral_id_mul_t56F' {A B : ℝ} (hA : 1 < A) (hAB : A ≤ B) :
    ∫ t in A..B, t * t56F' t
      = B * t56F B - A * t56F A - (Real.log (Real.log B) - Real.log (Real.log A)) := by
  have hparts : ∫ t in A..B, (t56F t + t * t56F' t) = B * t56F B - A * t56F A := by
    apply integral_eq_sub_of_hasDerivAt (f := fun t => t * t56F t)
    · intro t ht
      rw [Set.uIcc_of_le hAB] at ht
      have h1 : HasDerivAt (fun x => x * t56F x) (1 * t56F t + t * t56F' t) t :=
        (hasDerivAt_id' t).mul (hasDerivAt_t56F (lt_of_lt_of_le hA ht.1))
      simpa [one_mul] using h1
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hAB]
      exact (cont_t56F_Icc hA).add (continuousOn_id.mul (cont_t56F'_Icc hA))
  have hint1 : IntervalIntegrable t56F volume A B := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hAB]; exact cont_t56F_Icc hA
  have hint2 : IntervalIntegrable (fun t => t * t56F' t) volume A B := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hAB]; exact continuousOn_id.mul (cont_t56F'_Icc hA)
  rw [intervalIntegral.integral_add hint1 hint2, integral_t56F hA hAB] at hparts
  linarith

private lemma integral_t56_deep_err {A B : ℝ} (hA : 1 < A) (hAB : A ≤ B) :
    ∫ t in A..B, (t / Real.log t ^ 2) * (-t56F' t)
      = (1 / (2 * Real.log A ^ 2) + 1 / (3 * Real.log A ^ 3))
        - (1 / (2 * Real.log B ^ 2) + 1 / (3 * Real.log B ^ 3)) := by
  let G : ℝ → ℝ := fun t => -((2 * Real.log t ^ 2)⁻¹ + (3 * Real.log t ^ 3)⁻¹)
  have hG : ∫ t in A..B, (t / Real.log t ^ 2) * (-t56F' t) = G B - G A := by
    apply integral_eq_sub_of_hasDerivAt (f := G)
    · intro t ht
      rw [Set.uIcc_of_le hAB] at ht
      have ht1 : 1 < t := lt_of_lt_of_le hA ht.1
      have ht0 : 0 < t := by linarith
      have hlog : 0 < Real.log t := Real.log_pos ht1
      have hlog' := Real.hasDerivAt_log ht0.ne'
      have h2 : HasDerivAt (fun x => 2 * Real.log x ^ 2) (2 * (2 * Real.log t ^ 1 * t⁻¹)) t := by
        simpa using (hlog'.pow 2).const_mul (2 : ℝ)
      have h3 : HasDerivAt (fun x => 3 * Real.log x ^ 3) (3 * (3 * Real.log t ^ 2 * t⁻¹)) t := by
        simpa using (hlog'.pow 3).const_mul (3 : ℝ)
      have hd2 := h2.inv (by positivity : 2 * Real.log t ^ 2 ≠ 0)
      have hd3 := h3.inv (by positivity : 3 * Real.log t ^ 3 ≠ 0)
      have hd := (hd2.add hd3).neg
      show HasDerivAt G ((t / Real.log t ^ 2) * (-t56F' t)) t
      convert hd using 1
      unfold t56F'
      field_simp
      ring
    · apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hAB]
      have h1 : ContinuousOn (fun t => t / Real.log t ^ 2) (Set.Icc A B) := by
        refine ContinuousOn.div continuousOn_id ((cont_log_Icc (by linarith)).pow 2) fun t ht => ?_
        exact pow_ne_zero 2 (Real.log_pos (lt_of_lt_of_le hA ht.1)).ne'
      exact h1.mul (cont_t56F'_Icc hA).neg
  rw [hG]
  dsimp only [G]
  simp only [one_div]
  ring

/-- Exact Abel partial-summation error identity for `∑_{A < p ≤ B} 1/p - log(log B / log A)`. -/
private lemma abel_prime_recip_identity {A B : ℝ} (hA : 1 < A) (hAB : A ≤ B) :
    (∑ p ∈ (Finset.range (⌊B⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ A < (p : ℝ)), (1 / (p : ℝ)))
      - (Real.log (Real.log B) - Real.log (Real.log A))
      = t56F B * (thetaCheb B - B) - t56F A * (thetaCheb A - A)
        - ∫ t in Set.Ioc A B, t56F' t * (thetaCheb t - t) := by
  have hA0 : 0 < A := by linarith
  have hderiv : ∀ t ∈ Set.Icc A B, HasDerivAt t56F (t56F' t) t :=
    fun t ht => hasDerivAt_t56F (lt_of_lt_of_le hA ht.1)
  have hint_deriv : IntegrableOn (deriv t56F) (Set.Icc A B) :=
    ((cont_t56F'_Icc hA).integrableOn_Icc).congr_fun
      (fun t ht => ((hderiv t ht).deriv).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul primeLog hA0.le hAB
    (fun t ht => (hderiv t ht).differentiableAt) hint_deriv
  rw [sum_inv_prime_eq_abel hA, habel]
  rw [sum_primeLog_Icc B, sum_primeLog_Icc A]
  have hI_theta_eq :
      (∫ t in Set.Ioc A B, deriv t56F t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLog k)
        = ∫ t in Set.Ioc A B, t56F' t * thetaCheb t := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [(hderiv t (Set.Ioc_subset_Icc_self ht)).deriv, sum_primeLog_Icc t]
  rw [hI_theta_eq]
  have hI_theta0 : IntegrableOn (fun t => deriv t56F t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLog k)
      (Set.Ioc A B) :=
    (integrableOn_mul_sum_Icc primeLog hA0.le hint_deriv).mono_set Set.Ioc_subset_Icc_self
  have hI_theta : IntegrableOn (fun t => t56F' t * thetaCheb t) (Set.Ioc A B) := by
    refine hI_theta0.congr_fun (fun t ht => ?_) measurableSet_Ioc
    dsimp only
    rw [(hderiv t (Set.Ioc_subset_Icc_self ht)).deriv, sum_primeLog_Icc t]
  have hI_lin : IntegrableOn (fun t => t56F' t * t) (Set.Ioc A B) :=
    ((cont_t56F'_Icc hA).mul continuousOn_id).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsub : (∫ t in Set.Ioc A B, t56F' t * (thetaCheb t - t))
      = (∫ t in Set.Ioc A B, t56F' t * thetaCheb t) - ∫ t in Set.Ioc A B, t56F' t * t := by
    have hfun : (fun t => t56F' t * (thetaCheb t - t))
        = (fun t => t56F' t * thetaCheb t - t56F' t * t) := by
      ext t; ring
    rw [hfun, MeasureTheory.integral_sub hI_theta hI_lin]
  have hlin_val : (∫ t in Set.Ioc A B, t56F' t * t)
      = B * t56F B - A * t56F A - (Real.log (Real.log B) - Real.log (Real.log A)) := by
    have h1 : (∫ t in Set.Ioc A B, t56F' t * t) = ∫ t in Set.Ioc A B, t * t56F' t := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ => mul_comm _ _
    rw [h1, ← intervalIntegral.integral_of_le hAB, integral_id_mul_t56F' hA hAB]
  linarith

/-- Pointwise integrable helper for `t56F' t * (thetaCheb t - t)` on `Set.Ioc A B`. -/
private lemma integrableOn_t56_err {A B : ℝ} (hA : 1 < A) :
    IntegrableOn (fun t => t56F' t * (thetaCheb t - t)) (Set.Ioc A B) := by
  have hA0 : 0 < A := by linarith
  have hderiv : ∀ t ∈ Set.Icc A B, HasDerivAt t56F (t56F' t) t :=
    fun t ht => hasDerivAt_t56F (lt_of_lt_of_le hA ht.1)
  have hint_deriv : IntegrableOn (deriv t56F) (Set.Icc A B) :=
    ((cont_t56F'_Icc hA).integrableOn_Icc).congr_fun
      (fun t ht => ((hderiv t ht).deriv).symm) measurableSet_Icc
  have hI_theta0 : IntegrableOn (fun t => deriv t56F t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLog k)
      (Set.Ioc A B) :=
    (integrableOn_mul_sum_Icc primeLog hA0.le hint_deriv).mono_set Set.Ioc_subset_Icc_self
  have hI_theta : IntegrableOn (fun t => t56F' t * thetaCheb t) (Set.Ioc A B) := by
    refine hI_theta0.congr_fun (fun t ht => ?_) measurableSet_Ioc
    dsimp only
    rw [(hderiv t (Set.Ioc_subset_Icc_self ht)).deriv, sum_primeLog_Icc t]
  have hI_lin : IntegrableOn (fun t => t56F' t * t) (Set.Ioc A B) :=
    ((cont_t56F'_Icc hA).mul continuousOn_id).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hfun : (fun t => t56F' t * (thetaCheb t - t))
      = (fun t => t56F' t * thetaCheb t - t56F' t * t) := by
    ext t; ring
  rw [hfun]
  exact hI_theta.sub hI_lin

/-- **Uniform-log-factor bound (for T6)**:
`|∑_{A < p ≤ B} 1/p - log(log B / log A)| ≤ (2/10) / (log A)^2 * (log(log B / log A) + 2 / log A)`. -/
private lemma prime_recip_err_t6 (hD : DusartThetaPremise) {A B : ℝ}
    (hA : 3594641 ≤ A) (hAB : A ≤ B) :
    |(∑ p ∈ (Finset.range (⌊B⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ A < (p : ℝ)), (1 / (p : ℝ)))
      - (Real.log (Real.log B) - Real.log (Real.log A))|
      ≤ (2 / 10) / Real.log A ^ 2 *
          ((Real.log (Real.log B) - Real.log (Real.log A)) + 2 / Real.log A) := by
  have hA1 : 1 < A := by linarith
  have hB1 : 1 < B := by linarith
  have hlogA : 0 < Real.log A := Real.log_pos hA1
  have hlogB : 0 < Real.log B := Real.log_pos hB1
  rw [abel_prime_recip_identity hA1 hAB]
  have htri : |t56F B * (thetaCheb B - B) - t56F A * (thetaCheb A - A)
        - ∫ t in Set.Ioc A B, t56F' t * (thetaCheb t - t)|
      ≤ |t56F B * (thetaCheb B - B)| + |t56F A * (thetaCheb A - A)|
        + |∫ t in Set.Ioc A B, t56F' t * (thetaCheb t - t)| := by
    calc _ ≤ |t56F B * (thetaCheb B - B) - t56F A * (thetaCheb A - A)|
              + |∫ t in Set.Ioc A B, t56F' t * (thetaCheb t - t)| := abs_sub _ _
      _ ≤ (|t56F B * (thetaCheb B - B)| + |t56F A * (thetaCheb A - A)|)
              + |∫ t in Set.Ioc A B, t56F' t * (thetaCheb t - t)| := by
          gcongr; exact abs_sub _ _
  set c : ℝ := (2 / 10) / Real.log A ^ 2
  have hDus_unif : ∀ t ∈ Set.Icc A B, |thetaCheb t - t| ≤ c * t := by
    intro t ht
    have ht_ge : 3594641 ≤ t := hA.trans ht.1
    have ht0 : 0 ≤ t := by linarith
    have hlt : Real.log A ≤ Real.log t := Real.log_le_log (by linarith) ht.1
    have hsq : Real.log A ^ 2 ≤ Real.log t ^ 2 := sq_le_sq' (by linarith) hlt
    calc |thetaCheb t - t|
        ≤ (2 / 10) * t / Real.log t ^ 2 := hD t ht_ge
      _ = (2 / 10) / Real.log t ^ 2 * t := by ring
      _ ≤ (2 / 10) / Real.log A ^ 2 * t := by gcongr
  have hbB : |t56F B * (thetaCheb B - B)| ≤ c * (B * t56F B) := by
    rw [abs_mul, abs_of_pos (t56F_pos hB1)]
    have h1 := hDus_unif B ⟨hAB, le_rfl⟩
    calc t56F B * |thetaCheb B - B| ≤ t56F B * (c * B) :=
          mul_le_mul_of_nonneg_left h1 (t56F_pos hB1).le
      _ = c * (B * t56F B) := by ring
  have hbA : |t56F A * (thetaCheb A - A)| ≤ c * (A * t56F A) := by
    rw [abs_mul, abs_of_pos (t56F_pos hA1)]
    have h1 := hDus_unif A ⟨le_rfl, hAB⟩
    calc t56F A * |thetaCheb A - A| ≤ t56F A * (c * A) :=
          mul_le_mul_of_nonneg_left h1 (t56F_pos hA1).le
      _ = c * (A * t56F A) := by ring
  have hI_err := integrableOn_t56_err (B := B) hA1
  have hI_abs : IntegrableOn (fun t => |t56F' t * (thetaCheb t - t)|) (Set.Ioc A B) :=
    hI_err.norm
  have hI_dom : IntegrableOn (fun t => c * (-(t * t56F' t))) (Set.Ioc A B) :=
    (continuousOn_const.mul (continuousOn_id.mul (cont_t56F'_Icc hA1)).neg).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hI_le : |∫ t in Set.Ioc A B, t56F' t * (thetaCheb t - t)|
      ≤ c * ∫ t in A..B, (-(t * t56F' t)) := by
    calc |∫ t in Set.Ioc A B, t56F' t * (thetaCheb t - t)|
        ≤ ∫ t in Set.Ioc A B, |t56F' t * (thetaCheb t - t)| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioc A B, c * (-(t * t56F' t)) := by
          refine setIntegral_mono_on hI_abs hI_dom measurableSet_Ioc fun t ht => ?_
          have ht' : t ∈ Set.Icc A B := Set.Ioc_subset_Icc_self ht
          have ht1 : 1 < t := lt_of_lt_of_le hA1 ht'.1
          rw [abs_mul, abs_of_neg (t56F'_neg ht1)]
          have h1 := hDus_unif t ht'
          calc -t56F' t * |thetaCheb t - t| ≤ -t56F' t * (c * t) :=
                mul_le_mul_of_nonneg_left h1 (by linarith [t56F'_neg ht1])
            _ = c * (-(t * t56F' t)) := by ring
      _ = c * ∫ t in Set.Ioc A B, (-(t * t56F' t)) := MeasureTheory.integral_const_mul c _
      _ = c * ∫ t in A..B, (-(t * t56F' t)) := by rw [intervalIntegral.integral_of_le hAB]
  have hI_eval : (∫ t in A..B, (-(t * t56F' t)))
      = (Real.log (Real.log B) - Real.log (Real.log A)) - (B * t56F B - A * t56F A) := by
    rw [intervalIntegral.integral_neg, integral_id_mul_t56F' hA1 hAB]
    ring
  have hAfA : A * t56F A = 1 / Real.log A := by
    unfold t56F
    have hA0 : A ≠ 0 := by linarith
    field_simp
  calc |t56F B * (thetaCheb B - B) - t56F A * (thetaCheb A - A)
          - ∫ t in Set.Ioc A B, t56F' t * (thetaCheb t - t)|
      ≤ c * (B * t56F B) + c * (A * t56F A) + c * ∫ t in A..B, (-(t * t56F' t)) := by
        linarith
    _ = c * ((Real.log (Real.log B) - Real.log (Real.log A)) + 2 * (A * t56F A)) := by
        rw [hI_eval]; ring
    _ = c * ((Real.log (Real.log B) - Real.log (Real.log A)) + 2 / Real.log A) := by
        rw [hAfA]; ring

/-- **Sharp `log(1/α)`-free bound (for T5)**:
`|∑_{A < p ≤ B} 1/p - log(log B / log A)| ≤ (2/10) * (1/(2 (log A)^2) + (7/3)/(log A)^3)`. -/
private lemma prime_recip_err_t5 (hD : DusartThetaPremise) {A B : ℝ}
    (hA : 3594641 ≤ A) (hAB : A ≤ B) :
    |(∑ p ∈ (Finset.range (⌊B⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ A < (p : ℝ)), (1 / (p : ℝ)))
      - (Real.log (Real.log B) - Real.log (Real.log A))|
      ≤ (2 / 10) * (1 / (2 * Real.log A ^ 2) + 7 / (3 * Real.log A ^ 3)) := by
  have hA1 : 1 < A := by linarith
  have hB1 : 1 < B := by linarith
  have hlogA : 0 < Real.log A := Real.log_pos hA1
  have hlogB : 0 < Real.log B := Real.log_pos hB1
  have hlogAB : Real.log A ≤ Real.log B := Real.log_le_log (by linarith) hAB
  rw [abel_prime_recip_identity hA1 hAB]
  have htri : |t56F B * (thetaCheb B - B) - t56F A * (thetaCheb A - A)
        - ∫ t in Set.Ioc A B, t56F' t * (thetaCheb t - t)|
      ≤ |t56F B * (thetaCheb B - B)| + |t56F A * (thetaCheb A - A)|
        + |∫ t in Set.Ioc A B, t56F' t * (thetaCheb t - t)| := by
    calc _ ≤ |t56F B * (thetaCheb B - B) - t56F A * (thetaCheb A - A)|
              + |∫ t in Set.Ioc A B, t56F' t * (thetaCheb t - t)| := abs_sub _ _
      _ ≤ (|t56F B * (thetaCheb B - B)| + |t56F A * (thetaCheb A - A)|)
              + |∫ t in Set.Ioc A B, t56F' t * (thetaCheb t - t)| := by
          gcongr; exact abs_sub _ _
  have hbB : |t56F B * (thetaCheb B - B)| ≤ (2 / 10) / Real.log A ^ 3 := by
    rw [abs_mul, abs_of_pos (t56F_pos hB1)]
    have h1 := hD B (hA.trans hAB)
    have hB0 : 0 < B := by linarith
    calc t56F B * |thetaCheb B - B|
        ≤ t56F B * ((2 / 10) * B / Real.log B ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (t56F_pos hB1).le
      _ = (2 / 10) / Real.log B ^ 3 := by unfold t56F; field_simp
      _ ≤ (2 / 10) / Real.log A ^ 3 := by gcongr
  have hbA : |t56F A * (thetaCheb A - A)| ≤ (2 / 10) / Real.log A ^ 3 := by
    rw [abs_mul, abs_of_pos (t56F_pos hA1)]
    have h1 := hD A hA
    have hA0 : 0 < A := by linarith
    calc t56F A * |thetaCheb A - A|
        ≤ t56F A * ((2 / 10) * A / Real.log A ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (t56F_pos hA1).le
      _ = (2 / 10) / Real.log A ^ 3 := by unfold t56F; field_simp
  have hI_err := integrableOn_t56_err (B := B) hA1
  have hI_abs : IntegrableOn (fun t => |t56F' t * (thetaCheb t - t)|) (Set.Ioc A B) :=
    hI_err.norm
  have hcont_dom : ContinuousOn (fun t => (2 / 10 : ℝ) * ((t / Real.log t ^ 2) * (-t56F' t)))
      (Set.Icc A B) := by
    refine continuousOn_const.mul ((ContinuousOn.div continuousOn_id
      ((cont_log_Icc (by linarith)).pow 2) fun t ht => ?_).mul (cont_t56F'_Icc hA1).neg)
    exact pow_ne_zero 2 (Real.log_pos (lt_of_lt_of_le hA1 ht.1)).ne'
  have hI_dom : IntegrableOn (fun t => (2 / 10 : ℝ) * ((t / Real.log t ^ 2) * (-t56F' t)))
      (Set.Ioc A B) :=
    hcont_dom.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hI_le : |∫ t in Set.Ioc A B, t56F' t * (thetaCheb t - t)|
      ≤ (2 / 10) * (1 / (2 * Real.log A ^ 2) + 1 / (3 * Real.log A ^ 3)) := by
    calc |∫ t in Set.Ioc A B, t56F' t * (thetaCheb t - t)|
        ≤ ∫ t in Set.Ioc A B, |t56F' t * (thetaCheb t - t)| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioc A B, (2 / 10 : ℝ) * ((t / Real.log t ^ 2) * (-t56F' t)) := by
          refine setIntegral_mono_on hI_abs hI_dom measurableSet_Ioc fun t ht => ?_
          have ht' : t ∈ Set.Icc A B := Set.Ioc_subset_Icc_self ht
          have ht1 : 1 < t := lt_of_lt_of_le hA1 ht'.1
          rw [abs_mul, abs_of_neg (t56F'_neg ht1)]
          have h1 := hD t (hA.trans ht'.1)
          calc -t56F' t * |thetaCheb t - t|
              ≤ -t56F' t * ((2 / 10) * t / Real.log t ^ 2) :=
                mul_le_mul_of_nonneg_left h1 (by linarith [t56F'_neg ht1])
            _ = (2 / 10 : ℝ) * ((t / Real.log t ^ 2) * (-t56F' t)) := by ring
      _ = (2 / 10 : ℝ) * ∫ t in Set.Ioc A B, (t / Real.log t ^ 2) * (-t56F' t) :=
          MeasureTheory.integral_const_mul _ _
      _ = (2 / 10 : ℝ) * ∫ t in A..B, (t / Real.log t ^ 2) * (-t56F' t) := by
          rw [intervalIntegral.integral_of_le hAB]
      _ = (2 / 10 : ℝ) * ((1 / (2 * Real.log A ^ 2) + 1 / (3 * Real.log A ^ 3))
            - (1 / (2 * Real.log B ^ 2) + 1 / (3 * Real.log B ^ 3))) := by
          rw [integral_t56_deep_err hA1 hAB]
      _ ≤ (2 / 10 : ℝ) * (1 / (2 * Real.log A ^ 2) + 1 / (3 * Real.log A ^ 3)) := by
          have hnonneg : 0 ≤ 1 / (2 * Real.log B ^ 2) + 1 / (3 * Real.log B ^ 3) := by positivity
          linarith
  have halg : (2 / 10 : ℝ) / Real.log A ^ 3 + (2 / 10) / Real.log A ^ 3
      + (2 / 10) * (1 / (2 * Real.log A ^ 2) + 1 / (3 * Real.log A ^ 3))
      = (2 / 10) * (1 / (2 * Real.log A ^ 2) + 7 / (3 * Real.log A ^ 3)) := by
    ring
  linarith

/-! ### Arithmetic remainders: `1/(p - 2) - 1/p` and excluded prime divisors of `M` -/

private lemma sum_inv_sub_inv_Ioc (m n : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Ioc m n, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) ≤ 1 / (m : ℝ) := by
  by_cases hmn : m ≤ n
  · have hexact : ∀ d : ℕ,
        ∑ k ∈ Finset.Ioc m (m + d), (1 / ((k : ℝ) - 1) - 1 / (k : ℝ))
          = 1 / (m : ℝ) - 1 / ((m + d : ℕ) : ℝ) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [← Nat.add_assoc, Finset.sum_Ioc_succ_top (by omega : m ≤ m + d), ih]
        push_cast
        ring
    have hnd : n = m + (n - m) := by omega
    rw [hnd, hexact (n - m)]
    have hpos : 0 ≤ 1 / ((m + (n - m) : ℕ) : ℝ) := by positivity
    linarith
  · have hemp : Finset.Ioc m n = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

/-- Bounding `∑_{A < p ≤ B} (1/(p - 2) - 1/p) ≤ 4 / (X - 1)` when `4 ≤ X ≤ A`. -/
private lemma sum_shift_two_le {X A B : ℝ} (hX : 4 ≤ X) (hXA : X ≤ A) :
    ∑ p ∈ (Finset.range (⌊B⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ A < (p : ℝ)),
        (1 / ((p : ℝ) - 2) - 1 / (p : ℝ))
      ≤ 4 / (X - 1) := by
  have hA0 : 0 ≤ A := by linarith
  have hsub : (Finset.range (⌊B⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ A < (p : ℝ))
      ⊆ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊ := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc, Nat.lt_succ_iff] at hp ⊢
    exact ⟨(Nat.floor_lt hA0).2 hp.2.2, hp.1⟩
  have hfloor4 : 4 ≤ ⌊A⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hterm : ∀ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊,
      1 / ((k : ℝ) - 2) - 1 / (k : ℝ) ≤ 4 * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 5 ≤ k)
    have h1 : 0 < (k : ℝ) - 2 := by linarith
    have h2 : 0 < (k : ℝ) - 1 := by linarith
    have h3 : 0 < (k : ℝ) := by linarith
    rw [div_sub_div _ _ h1.ne' h3.ne', div_sub_div _ _ h2.ne' h3.ne']
    have hlhs : (1 * (k : ℝ) - ((k : ℝ) - 2) * 1) / (((k : ℝ) - 2) * (k : ℝ))
        = 2 / ((k : ℝ) * ((k : ℝ) - 2)) := by ring
    have hrhs : 4 * ((1 * (k : ℝ) - ((k : ℝ) - 1) * 1) / (((k : ℝ) - 1) * (k : ℝ)))
        = 4 / ((k : ℝ) * ((k : ℝ) - 1)) := by ring
    rw [hlhs, hrhs, div_le_div_iff₀ (mul_pos h3 h1) (mul_pos h3 h2)]
    nlinarith only [hk5]
  have hnonneg : ∀ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, 0 ≤ 4 * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hk5 : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 5 ≤ k)
    have h1 : 0 < (k : ℝ) - 1 := by linarith
    have h2 : (k : ℝ) - 1 ≤ (k : ℝ) := by linarith
    have h3 : 1 / (k : ℝ) ≤ 1 / ((k : ℝ) - 1) := one_div_le_one_div_of_le h1 h2
    linarith
  calc ∑ p ∈ (Finset.range (⌊B⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ A < (p : ℝ)),
          (1 / ((p : ℝ) - 2) - 1 / (p : ℝ))
      ≤ ∑ p ∈ (Finset.range (⌊B⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ A < (p : ℝ)),
          (4 * (1 / ((p : ℝ) - 1) - 1 / (p : ℝ))) :=
        Finset.sum_le_sum fun p hp => hterm p (hsub hp)
    _ ≤ ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, (4 * (1 / ((k : ℝ) - 1) - 1 / (k : ℝ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => hnonneg k hk
    _ = 4 * ∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 4 * (1 / (⌊A⌋₊ : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sub_inv_Ioc ⌊A⌋₊ ⌊B⌋₊ (by omega)) (by norm_num)
    _ = 4 / (⌊A⌋₊ : ℝ) := by ring
    _ ≤ 4 / (X - 1) := by
        have hfl : X - 1 < (⌊A⌋₊ : ℝ) := lt_of_le_of_lt (by linarith) (Nat.sub_one_lt_floor A)
        exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hfl.le

/-- Bounding the excluded prime divisors of `M`:
`∑_{A < p ≤ B, p ∣ M} 1/(p - 2) ≤ 4 / (α * N^α)` when `0 < M`, `log M ≤ 2 log N`,
`4 ≤ N^α ≤ A`, `0 < α`. -/
private lemma sum_dvd_M_le {N M : ℕ} {α u v : ℝ} (hα : 0 < α) (hM : 0 < M)
    (hlogM : Real.log M ≤ 2 * Real.log N) (hNα : 4 ≤ (N : ℝ) ^ α) (hαu : α ≤ u) :
    ∑ p ∈ (Finset.range (⌊(N : ℝ) ^ v⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ u < (p : ℝ) ∧ p ∣ M), (1 / ((p : ℝ) - 2))
      ≤ 4 / (α * (N : ℝ) ^ α) := by
  have hN2 : 2 ≤ N := by
    by_contra h
    have hlt : N = 0 ∨ N = 1 := by omega
    rcases hlt with rfl | rfl
    · rw [Nat.cast_zero, Real.zero_rpow hα.ne'] at hNα; linarith
    · rw [Nat.cast_one, Real.one_rpow] at hNα; linarith
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hNu : (N : ℝ) ^ α ≤ (N : ℝ) ^ u := Real.rpow_le_rpow_of_exponent_le hN1.le hαu
  set S := (Finset.range (⌊(N : ℝ) ^ v⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ u < (p : ℝ) ∧ p ∣ M)
  have hS_sub : S ⊆ M.primeFactors := by
    intro p hp
    have hmem := (Finset.mem_filter.1 hp).2
    exact Nat.mem_primeFactors.2 ⟨hmem.1, hmem.2.2, hM.ne'⟩
  have hdvd : (∏ p ∈ S, p) ∣ M :=
    (Finset.prod_dvd_prod_of_subset S M.primeFactors id hS_sub).trans (Nat.prod_primeFactors_dvd M)
  have hprod_le_nat : (∏ p ∈ S, p) ≤ M := Nat.le_of_dvd hM hdvd
  have hprod_le : (∏ p ∈ S, (p : ℝ)) ≤ (M : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hprod_le_nat
  have hpow_le : ((N : ℝ) ^ α) ^ S.card ≤ (M : ℝ) := by
    calc ((N : ℝ) ^ α) ^ S.card
        = ∏ _p ∈ S, (N : ℝ) ^ α := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ S, (p : ℝ) := by
          gcongr with p hp
          exact hNu.trans (Finset.mem_filter.1 hp).2.2.1.le
      _ ≤ (M : ℝ) := hprod_le
  have hcard_le : (S.card : ℝ) ≤ 2 / α := by
    have hpow_pos : 0 < ((N : ℝ) ^ α) ^ S.card := by positivity
    have hlog_le : Real.log (((N : ℝ) ^ α) ^ S.card) ≤ Real.log (M : ℝ) :=
      Real.log_le_log hpow_pos hpow_le
    rw [Real.log_pow, Real.log_rpow hN0] at hlog_le
    have h1 : (S.card : ℝ) * (α * Real.log N) ≤ 2 * Real.log N := hlog_le.trans hlogM
    have h2 : (S.card : ℝ) * α ≤ 2 := by
      have : ((S.card : ℝ) * α - 2) * Real.log N ≤ 0 := by linarith
      nlinarith only [this, hlogN]
    rw [le_div_iff₀ hα]
    exact h2
  have hterm : ∀ p ∈ S, 1 / ((p : ℝ) - 2) ≤ 2 / (N : ℝ) ^ α := by
    intro p hp
    have hp_gt : (N : ℝ) ^ α < (p : ℝ) := lt_of_le_of_lt hNu (Finset.mem_filter.1 hp).2.2.1
    have hden : (N : ℝ) ^ α / 2 ≤ (p : ℝ) - 2 := by linarith
    calc 1 / ((p : ℝ) - 2) ≤ 1 / ((N : ℝ) ^ α / 2) :=
          one_div_le_one_div_of_le (by linarith) hden
      _ = 2 / (N : ℝ) ^ α := by ring
  calc ∑ p ∈ S, (1 / ((p : ℝ) - 2))
      ≤ ∑ _p ∈ S, (2 / (N : ℝ) ^ α) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (2 / (N : ℝ) ^ α) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 / α) * (2 / (N : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = 4 / (α * (N : ℝ) ^ α) := by ring

/-- Splitting `recipSum N M u v` against `∑_{N^u < p ≤ N^v} 1 / p`. -/
private lemma abs_recipSum_sub_prime_recip_le {N M : ℕ} {α u : ℝ} (v : ℝ)
    (hα : 0 < α) (hM : 0 < M) (hlogM : Real.log M ≤ 2 * Real.log N)
    (hNα : 4 ≤ (N : ℝ) ^ α) (hαu : α ≤ u) :
    |recipSum N M u v -
        ∑ p ∈ (Finset.range (⌊(N : ℝ) ^ v⌋₊ + 1)).filter
          (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ u < (p : ℝ)), (1 / (p : ℝ))|
      ≤ 4 / ((N : ℝ) ^ α - 1) + 4 / (α * (N : ℝ) ^ α) := by
  have hN2 : 2 ≤ N := by
    by_contra h
    have hlt : N = 0 ∨ N = 1 := by omega
    rcases hlt with rfl | rfl
    · rw [Nat.cast_zero, Real.zero_rpow hα.ne'] at hNα; linarith
    · rw [Nat.cast_one, Real.one_rpow] at hNα; linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hNu : (N : ℝ) ^ α ≤ (N : ℝ) ^ u := Real.rpow_le_rpow_of_exponent_le hN1 hαu
  set Pall := (Finset.range (⌊(N : ℝ) ^ v⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ u < (p : ℝ))
  have hkeep : (Finset.range (⌊(N : ℝ) ^ v⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ u < (p : ℝ) ∧ ¬ p ∣ M)
      = Pall.filter (fun p : ℕ => ¬ p ∣ M) := by
    ext p; simp only [Pall, Finset.mem_filter]; tauto
  have hdiv : (Finset.range (⌊(N : ℝ) ^ v⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ u < (p : ℝ) ∧ p ∣ M)
      = Pall.filter (fun p : ℕ => p ∣ M) := by
    ext p; simp only [Pall, Finset.mem_filter]; tauto
  have hsplit := Finset.sum_filter_add_sum_filter_not Pall (fun p : ℕ => p ∣ M)
      (fun p : ℕ => 1 / ((p : ℝ) - 2))
  have heq : recipSum N M u v - ∑ p ∈ Pall, (1 / (p : ℝ))
      = (∑ p ∈ Pall, (1 / ((p : ℝ) - 2) - 1 / (p : ℝ)))
        - ∑ p ∈ Pall.filter (fun p : ℕ => p ∣ M), (1 / ((p : ℝ) - 2)) := by
    unfold recipSum
    rw [hkeep, Finset.sum_sub_distrib]
    linarith
  rw [heq]
  have hD1_nonneg : 0 ≤ ∑ p ∈ Pall, (1 / ((p : ℝ) - 2) - 1 / (p : ℝ)) := by
    refine Finset.sum_nonneg fun p hp => ?_
    have hp_gt : 4 < (p : ℝ) := lt_of_le_of_lt (hNα.trans hNu) (Finset.mem_filter.1 hp).2.2
    have hle : 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 2) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  have hD2_nonneg : 0 ≤ ∑ p ∈ Pall.filter (fun p : ℕ => p ∣ M), (1 / ((p : ℝ) - 2)) := by
    refine Finset.sum_nonneg fun p hp => ?_
    have hp_gt : 4 < (p : ℝ) :=
      lt_of_le_of_lt (hNα.trans hNu) (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2.2
    have : 0 < (p : ℝ) - 2 := by linarith
    positivity
  have hD1 : ∑ p ∈ Pall, (1 / ((p : ℝ) - 2) - 1 / (p : ℝ)) ≤ 4 / ((N : ℝ) ^ α - 1) :=
    sum_shift_two_le hNα hNu
  have hD2 : ∑ p ∈ Pall.filter (fun p : ℕ => p ∣ M), (1 / ((p : ℝ) - 2)) ≤ 4 / (α * (N : ℝ) ^ α) := by
    rw [← hdiv]
    exact sum_dvd_M_le hα hM hlogM hNα hαu
  calc |(∑ p ∈ Pall, (1 / ((p : ℝ) - 2) - 1 / (p : ℝ)))
          - ∑ p ∈ Pall.filter (fun p : ℕ => p ∣ M), (1 / ((p : ℝ) - 2))|
      ≤ |∑ p ∈ Pall, (1 / ((p : ℝ) - 2) - 1 / (p : ℝ))|
        + |∑ p ∈ Pall.filter (fun p : ℕ => p ∣ M), (1 / ((p : ℝ) - 2))| := abs_sub _ _
    _ = (∑ p ∈ Pall, (1 / ((p : ℝ) - 2) - 1 / (p : ℝ)))
        + ∑ p ∈ Pall.filter (fun p : ℕ => p ∣ M), (1 / ((p : ℝ) - 2)) := by
        rw [abs_of_nonneg hD1_nonneg, abs_of_nonneg hD2_nonneg]
    _ ≤ 4 / ((N : ℝ) ^ α - 1) + 4 / (α * (N : ℝ) ^ α) := add_le_add hD1 hD2

/-! ### Main theorems T6 and T5 (with `0 < M`) -/

/-- **T6 (`transfer.tex` / `marked-quadrature.md` eq. (1))**:
Prime reciprocal sum estimate from `DusartThetaPremise` for positive `M`. -/
theorem recipPrimeSum_of_dusart (hD : DusartThetaPremise) :
    ∀ (N M : ℕ) (α u v : ℝ), 0 < M → 0 < α → Real.log M ≤ 2 * Real.log N →
      (10 : ℝ) ^ 12 ≤ (N : ℝ) ^ α → α ≤ u → u < v → v ≤ 1 →
      |recipSum N M u v - Real.log (v / u)| ≤
        (2 / 10) / (α * Real.log N) ^ 2 * (Real.log (1 / α) + 2 / (α * Real.log N)) +
          4 / ((N : ℝ) ^ α - 1) + 4 / (α * (N : ℝ) ^ α) := by
  intro N M α u v hM hα hlogM hNα hαu huv hv1
  have hNα4 : 4 ≤ (N : ℝ) ^ α := by linarith [show (4 : ℝ) ≤ (10 : ℝ) ^ 12 by norm_num]
  have hN2 : 2 ≤ N := by
    by_contra h
    have hlt : N = 0 ∨ N = 1 := by omega
    rcases hlt with rfl | rfl
    · rw [Nat.cast_zero, Real.zero_rpow hα.ne'] at hNα4; linarith
    · rw [Nat.cast_one, Real.one_rpow] at hNα4; linarith
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos hN1
  have hu0 : 0 < u := lt_of_lt_of_le hα hαu
  have hv0 : 0 < v := lt_trans hu0 huv
  set A : ℝ := (N : ℝ) ^ u
  set B : ℝ := (N : ℝ) ^ v
  have hNu : (N : ℝ) ^ α ≤ A := Real.rpow_le_rpow_of_exponent_le hN1.le hαu
  have hAB : A ≤ B := Real.rpow_le_rpow_of_exponent_le hN1.le huv.le
  have hA_dus : 3594641 ≤ A := by
    have : (3594641 : ℝ) ≤ (10 : ℝ) ^ 12 := by norm_num
    linarith
  have hlogA : Real.log A = u * Real.log N := Real.log_rpow hN0 u
  have hlogB : Real.log B = v * Real.log N := Real.log_rpow hN0 v
  have hlog_ratio : Real.log (Real.log B) - Real.log (Real.log A) = Real.log (v / u) := by
    rw [hlogA, hlogB, Real.log_mul hv0.ne' hL.ne', Real.log_mul hu0.ne' hL.ne',
      Real.log_div hv0.ne' hu0.ne']
    ring
  have hmain := prime_recip_err_t6 hD hA_dus hAB
  rw [hlog_ratio] at hmain
  have harith := abs_recipSum_sub_prime_recip_le v hα hM hlogM hNα4 hαu
  have hαL_pos : 0 < α * Real.log N := mul_pos hα hL
  have hαL_le : α * Real.log N ≤ Real.log A := by
    rw [hlogA]; exact mul_le_mul_of_nonneg_right hαu hL.le
  have hvu_le : Real.log (v / u) ≤ Real.log (1 / α) := by
    refine Real.log_le_log (div_pos hv0 hu0) ?_
    rw [div_le_div_iff₀ hu0 hα]
    nlinarith only [hαu, hv1, hα]
  have hinv_le : 2 / Real.log A ≤ 2 / (α * Real.log N) :=
    div_le_div_of_nonneg_left (by norm_num) hαL_pos hαL_le
  have hsq_le : (2 / 10 : ℝ) / Real.log A ^ 2 ≤ (2 / 10) / (α * Real.log N) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hαL_pos)
      (sq_le_sq' (by linarith) hαL_le)
  have hsum_nonneg : 0 ≤ Real.log (v / u) + 2 / Real.log A := by
    have h1 : 1 ≤ v / u := (one_le_div hu0).2 huv.le
    have h2 : 0 ≤ Real.log (v / u) := Real.log_nonneg h1
    have hlogA_pos : 0 < Real.log A := by rw [hlogA]; exact mul_pos hu0 hL
    have h3 : 0 ≤ 2 / Real.log A := by positivity
    linarith
  have hmain2 :
      |(∑ p ∈ (Finset.range (⌊B⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ A < (p : ℝ)), (1 / (p : ℝ)))
        - Real.log (v / u)|
        ≤ (2 / 10) / (α * Real.log N) ^ 2 * (Real.log (1 / α) + 2 / (α * Real.log N)) := by
    refine hmain.trans ?_
    exact mul_le_mul hsq_le (add_le_add hvu_le hinv_le) hsum_nonneg (by positivity)
  set Sprime := ∑ p ∈ (Finset.range (⌊B⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ A < (p : ℝ)),
      (1 / (p : ℝ))
  have htri : |recipSum N M u v - Real.log (v / u)|
      ≤ |recipSum N M u v - Sprime| + |Sprime - Real.log (v / u)| := by
    have : recipSum N M u v - Real.log (v / u)
        = (recipSum N M u v - Sprime) + (Sprime - Real.log (v / u)) := by ring
    rw [this]; exact abs_add_le _ _
  linarith

private lemma ten_pow_lt_E1 {m t : ℕ} (hm : m < t) : 10 ^ m < E 1 t := by
  rw [E_one]
  exact Nat.pow_lt_pow_right (by norm_num) hm

private lemma ten_pow_lt_log_of_E7 {N m : ℕ} (hN : E 7 14000 ≤ N) (hm : m < 13999) :
    (10 : ℝ) ^ m < Real.log N := by
  have h1 : 10 ^ m < E 1 13999 := ten_pow_lt_E1 hm
  have h2 : 10 ^ m < E 6 13999 := lt_of_lt_of_le h1 (E_mono_index (by norm_num) 13999)
  have h3 : ((10 ^ m : ℕ) : ℝ) < (E 6 13999 : ℝ) := Nat.cast_lt.2 h2
  rw [Nat.cast_pow, Nat.cast_ofNat] at h3
  exact lt_trans h3 (log_gt_E6 hN)

/-- Generic deep-column T5 bound parameterized by exponent `k : ℕ` (`α = 10^{-k}`), avoiding
large literal exponent unfolding during elaboration. -/
private lemma omegaIntervalError_of_dusart_pow (hD : DusartThetaPremise) (k : ℕ)
    (hk : 2 * k + 10 < 13999)
    (N M : ℕ) (a b : ℝ) (hM : 0 < M) (hN : E 7 14000 ≤ N) (hlogM : Real.log M ≤ 2 * Real.log N)
    (ha : (1 / (10 : ℝ) ^ k) ≤ a) (hab : a < b) (_hb : b ≤ 1) :
    |recipSum N M a b - Real.log (b / a)| ≤
      10 / ((1 / (10 : ℝ) ^ k) * Real.log N) ^ 2 + 2 * (N : ℝ) ^ (-(1 / (10 : ℝ) ^ k)) := by
  set α : ℝ := 1 / (10 : ℝ) ^ k with hαdef
  have h10_1 : (1 : ℝ) ≤ 10 := by norm_num
  have h10_pos : (0 : ℝ) < 10 := by norm_num
  have h10k_pos : (0 : ℝ) < (10 : ℝ) ^ k := pow_pos h10_pos k
  have hα : 0 < α := by rw [hαdef]; exact div_pos one_pos h10k_pos
  have hα_le1 : α ≤ 1 := by
    rw [hαdef, div_le_one h10k_pos]
    exact one_le_pow₀ h10_1
  have h10_m : (10 : ℝ) ^ (2 * k + 10) < Real.log N := ten_pow_lt_log_of_E7 hN hk
  have hL : 0 < Real.log (N : ℝ) := lt_trans (pow_pos h10_pos (2 * k + 10)) h10_m
  have hN2 : 2 ≤ N := by
    have h0 : E 0 14000 ≤ E 7 14000 := E_mono_index (Nat.zero_le 7) 14000
    have : 2 ≤ E 0 14000 := by simp [E]
    omega
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  -- Lower bounds on `α L` and `α^2 L` via symbolic power laws
  have hαL_ge : (10 : ℝ) ^ (k + 10) ≤ α * Real.log N := by
    have hmul : α * (10 : ℝ) ^ (2 * k + 10) < α * Real.log N :=
      mul_lt_mul_of_pos_left h10_m hα
    have heq : α * (10 : ℝ) ^ (2 * k + 10) = (10 : ℝ) ^ (k + 10) := by
      have hne : (10 : ℝ) ^ k ≠ 0 := h10k_pos.ne'
      have hsplit : (10 : ℝ) ^ (2 * k + 10) = (10 : ℝ) ^ k * (10 : ℝ) ^ (k + 10) := by
        rw [← pow_add, show k + (k + 10) = 2 * k + 10 by omega]
      rw [hαdef, hsplit]
      field_simp
    exact le_of_lt (heq ▸ hmul)
  have hα2L_ge : (10 : ℝ) ^ 10 ≤ α ^ 2 * Real.log N := by
    have hmul : α ^ 2 * (10 : ℝ) ^ (2 * k + 10) < α ^ 2 * Real.log N :=
      mul_lt_mul_of_pos_left h10_m (sq_pos_of_pos hα)
    have heq : α ^ 2 * (10 : ℝ) ^ (2 * k + 10) = (10 : ℝ) ^ 10 := by
      have hne : (10 : ℝ) ^ k ≠ 0 := h10k_pos.ne'
      have hsplit : (10 : ℝ) ^ (2 * k + 10) = ((10 : ℝ) ^ k) ^ 2 * (10 : ℝ) ^ 10 := by
        rw [← pow_mul, ← pow_add, show k * 2 + 10 = 2 * k + 10 by omega]
      rw [hαdef, hsplit]
      field_simp
    exact le_of_lt (heq ▸ hmul)
  have hαL_pos : 0 < α * Real.log N := lt_of_lt_of_le (pow_pos h10_pos (k + 10)) hαL_ge
  -- Lower bound `N^α ≥ (α L)^3 / 6` via Taylor series of `exp`
  have hNα_cube : (α * Real.log N) ^ 3 / 6 ≤ (N : ℝ) ^ α := by
    rw [Real.rpow_def_of_pos hN0, mul_comm (Real.log N) α]
    have h := Real.pow_div_factorial_le_exp (α * Real.log N) hαL_pos.le 3
    norm_num [Nat.factorial] at h
    exact h
  have hNα_ge : (10 : ℝ) ^ 12 ≤ (N : ℝ) ^ α := by
    have h1 : (10 : ℝ) ^ 5 ≤ α * Real.log N :=
      (pow_le_pow_right₀ h10_1 (by omega : 5 ≤ k + 10)).trans hαL_ge
    have h2 : (10 : ℝ) ^ 12 ≤ (α * Real.log N) ^ 3 / 6 := by
      have h3 : ((10 : ℝ) ^ 5) ^ 3 ≤ (α * Real.log N) ^ 3 :=
        pow_le_pow_left₀ (by positivity) h1 3
      have h4 : (10 : ℝ) ^ 12 ≤ ((10 : ℝ) ^ 5) ^ 3 / 6 := by norm_num
      linarith
    linarith
  have hNα4 : 4 ≤ (N : ℝ) ^ α := by linarith [show (4 : ℝ) ≤ (10 : ℝ) ^ 12 by norm_num]
  set A : ℝ := (N : ℝ) ^ a
  set B : ℝ := (N : ℝ) ^ b
  have ha0 : 0 < a := lt_of_lt_of_le hα ha
  have hb0 : 0 < b := lt_trans ha0 hab
  have hNa : (N : ℝ) ^ α ≤ A := Real.rpow_le_rpow_of_exponent_le hN1.le ha
  have hAB : A ≤ B := Real.rpow_le_rpow_of_exponent_le hN1.le hab.le
  have hA_dus : 3594641 ≤ A := by
    have : (3594641 : ℝ) ≤ (10 : ℝ) ^ 12 := by norm_num
    linarith
  have hlogA : Real.log A = a * Real.log N := Real.log_rpow hN0 a
  have hlogB : Real.log B = b * Real.log N := Real.log_rpow hN0 b
  have hlog_ratio : Real.log (Real.log B) - Real.log (Real.log A) = Real.log (b / a) := by
    rw [hlogA, hlogB, Real.log_mul hb0.ne' hL.ne', Real.log_mul ha0.ne' hL.ne',
      Real.log_div hb0.ne' ha0.ne']
    ring
  have hmain := prime_recip_err_t5 hD hA_dus hAB
  rw [hlog_ratio] at hmain
  have harith := abs_recipSum_sub_prime_recip_le b hα hM hlogM hNα4 ha
  -- Bound main error `≤ 1 / (α L)^2`
  have hαL_le_logA : α * Real.log N ≤ Real.log A := by
    rw [hlogA]; exact mul_le_mul_of_nonneg_right ha hL.le
  have hlogA_ge10 : 10 ≤ Real.log A := by
    have h1 : (10 : ℝ) ≤ (10 : ℝ) ^ (k + 10) := by
      simpa using pow_le_pow_right₀ h10_1 (by omega : 1 ≤ k + 10)
    exact (h1.trans hαL_ge).trans hαL_le_logA
  have hmain_le : (2 / 10 : ℝ) * (1 / (2 * Real.log A ^ 2) + 7 / (3 * Real.log A ^ 3))
      ≤ 1 / (α * Real.log N) ^ 2 := by
    have hlogA0 : 0 < Real.log A := by linarith
    have h1 : 7 / (3 * Real.log A ^ 3) ≤ 1 / (2 * Real.log A ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : 0 < Real.log A ^ 2 := by positivity
      have : Real.log A ^ 3 = Real.log A ^ 2 * Real.log A := by ring
      rw [this]
      nlinarith only [hlogA_ge10, hsq]
    have h2 : (2 / 10 : ℝ) * (1 / (2 * Real.log A ^ 2) + 7 / (3 * Real.log A ^ 3))
        ≤ 1 / Real.log A ^ 2 := by
      have h3 : (2 / 10 : ℝ) * (1 / (2 * Real.log A ^ 2) + 1 / (2 * Real.log A ^ 2))
          = (2 / 10 : ℝ) * (1 / Real.log A ^ 2) := by ring
      have h4 : (0 : ℝ) ≤ 1 / Real.log A ^ 2 := by positivity
      linarith
    have h3 : 1 / Real.log A ^ 2 ≤ 1 / (α * Real.log N) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hαL_pos)
        (sq_le_sq' (by linarith) hαL_le_logA)
    exact h2.trans h3
  -- Bound arithmetic error `4/(N^α - 1) + 4/(α N^α) ≤ 1 / (α L)^2`
  have harith_le : 4 / ((N : ℝ) ^ α - 1) + 4 / (α * (N : ℝ) ^ α) ≤ 1 / (α * Real.log N) ^ 2 := by
    have hNα_pos : 0 < (N : ℝ) ^ α := by linarith
    have h1 : 4 / ((N : ℝ) ^ α - 1) ≤ 8 / (N : ℝ) ^ α := by
      rw [div_le_div_iff₀ (by linarith) hNα_pos]
      linarith
    have h2 : 8 / (N : ℝ) ^ α ≤ 8 / (α * (N : ℝ) ^ α) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hα hNα_pos)
        (mul_le_of_le_one_left hNα_pos.le hα_le1)
    have h3 : 12 / (α * (N : ℝ) ^ α) ≤ 1 / (α * Real.log N) ^ 2 := by
      rw [div_le_div_iff₀ (mul_pos hα hNα_pos) (sq_pos_of_pos hαL_pos)]
      have h72 : 72 ≤ α ^ 2 * Real.log N := by
        have h72' : (72 : ℝ) ≤ (10 : ℝ) ^ 2 := by norm_num
        have hpow : (10 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 10 :=
          pow_le_pow_right₀ h10_1 (by norm_num : 2 ≤ 10)
        exact (h72'.trans hpow).trans hα2L_ge
      have hmul : 72 * (α * Real.log N ^ 2) ≤ (α ^ 2 * Real.log N) * (α * Real.log N ^ 2) :=
        mul_le_mul_of_nonneg_right h72 (by positivity)
      have heq1 : (α ^ 2 * Real.log N) * (α * Real.log N ^ 2) = (α * Real.log N) ^ 3 := by ring
      have heq2 : 12 * (α * Real.log N) ^ 2 = α * (12 * (α * Real.log N ^ 2)) := by ring
      have hcube : 12 * (α * Real.log N ^ 2) ≤ (N : ℝ) ^ α := by linarith
      nlinarith only [hcube, hα, heq2]
    have hadd : 8 / (α * (N : ℝ) ^ α) + 4 / (α * (N : ℝ) ^ α) = 12 / (α * (N : ℝ) ^ α) := by ring
    linarith
  set Sprime := ∑ p ∈ (Finset.range (⌊B⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ A < (p : ℝ)),
      (1 / (p : ℝ))
  have htri : |recipSum N M a b - Real.log (b / a)|
      ≤ |recipSum N M a b - Sprime| + |Sprime - Real.log (b / a)| := by
    have : recipSum N M a b - Real.log (b / a)
        = (recipSum N M a b - Sprime) + (Sprime - Real.log (b / a)) := by ring
    rw [this]; exact abs_add_le _ _
  have hneg_nonneg : 0 ≤ 2 * (N : ℝ) ^ (-α) := by positivity
  have hinv_nonneg : 0 ≤ 1 / (α * Real.log N) ^ 2 := by positivity
  have h10 : 10 / (α * Real.log N) ^ 2 = 10 * (1 / (α * Real.log N) ^ 2) := by ring
  linarith

/-- **T5 (deep column, `0 < M`)**:
Per-interval prime reciprocal error `10/(α L)^2 + 2 N^{-α}` for `α = 10^{-320}`,
`N ≥ E_7(14000)`, `0 < M`, `log M ≤ 2 log N`, `α ≤ a < b ≤ 1`. -/
theorem omegaIntervalErrorDeep_of_dusart (hD : DusartThetaPremise) :
    ∀ (N M : ℕ) (a b : ℝ), 0 < M → E 7 14000 ≤ N → Real.log M ≤ 2 * Real.log N →
      (1 / 10 ^ 320 : ℝ) ≤ a → a < b → b ≤ 1 →
      |recipSum N M a b - Real.log (b / a)| ≤
        10 / ((1 / 10 ^ 320 : ℝ) * Real.log N) ^ 2 + 2 * (N : ℝ) ^ (-(1 / 10 ^ 320 : ℝ)) := by
  intro N M a b hM hN hlogM ha hab hb
  have hk : 2 * 320 + 10 < 13999 := by norm_num
  generalize h320 : (320 : ℕ) = k at hk ha ⊢
  exact omegaIntervalError_of_dusart_pow hD k hk N M a b hM hN hlogM ha hab hb

/-- **T6 premise discharged.** -/
theorem recipPrimeSumPremise_proved : RecipPrimeSumPremise := recipPrimeSum_of_dusart

/-- **T5 premise discharged from `DusartThetaPremise`.** -/
theorem omegaIntervalErrorDeepPremise_of_dusart (hD : DusartThetaPremise) :
    OmegaIntervalErrorDeepPremise := omegaIntervalErrorDeep_of_dusart hD

end GoldbachBelowTwo.Distribution.WP57
