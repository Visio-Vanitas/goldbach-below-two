import GoldbachBelowTwo.Core.SingularSeries

/-!
# `C₂ > 0.65` (paper §4.3, "the triangular bridge")

Form the finite product over the odd primes through `101` and bound the tail below by
`1 - ∑_{n > 101} (n-1)^{-2} ≥ 1 - 1/100` (Weierstrass product inequality and telescoping
`1/(n-1)^2 ≤ 1/(n-2) - 1/(n-1)`). Every finite partial product of the `tprod` is then
`≥ P₁₀₁ · 99/100 > 0.65`, and we pass to the `tprod` as in `half_le_C2`.
-/

open Real

namespace GoldbachBelowTwo

/-- Weierstrass product inequality: `∏ (1 - a_i) ≥ 1 - ∑ a_i` for `a_i ∈ [0,1]`. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hj0 := h0 j (Finset.mem_insert_self j s)
    have hj1 := h1 j (Finset.mem_insert_self j s)
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      Finset.prod_nonneg (fun i hi => by
        have := h1 i (Finset.mem_insert_of_mem hi); linarith)
    have hP1 : ∏ i ∈ s, (1 - a i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => by
        have := h1 i (Finset.mem_insert_of_mem hi); linarith)
        (fun i hi => by have := h0 i (Finset.mem_insert_of_mem hi); linarith)
    have hS0 : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
    nlinarith

/-- Telescoping tail: `∑_{n=102}^{M} 1/(n-1)^2 ≤ 1/100 - 1/(M-1)` for `M ≥ 101`. -/
theorem tail_sum_inv_sq_le (M : ℕ) (hM : 101 ≤ M) :
    ∑ n ∈ Finset.Icc 102 M, 1 / ((n : ℝ) - 1) ^ 2 ≤ 1 / 100 - 1 / ((M : ℝ) - 1) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm' : (101 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    have key : 1 / ((m : ℝ) + 1 - 1) ^ 2 ≤ 1 / ((m : ℝ) - 1) - 1 / ((m : ℝ) + 1 - 1) := by
      have e : (m : ℝ) + 1 - 1 = m := by ring
      rw [e, div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity)
        (by nlinarith)]
      nlinarith
    linarith

set_option maxRecDepth 100000 in
/-- The finite product over the odd primes through `101`. -/
theorem prod_twinFactor_le_101 :
    ∏ n ∈ (Finset.range 102).filter (fun n => n.Prime ∧ 2 < n), twinFactor n =
      ∏ n ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
        79, 83, 89, 97, 101} : Finset ℕ), twinFactor n := by
  congr 1

theorem twinFactor_mem {n : ℕ} (h : 2 < n) : 0 ≤ twinFactor n ∧ twinFactor n ≤ 1 := by
  unfold twinFactor
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast h
  constructor
  · have : 1 / ((n : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by nlinarith)]; nlinarith
    linarith
  · have : 0 ≤ 1 / ((n : ℝ) - 1) ^ 2 := by positivity
    linarith

/-- The explicit value: `65/100 < (∏_{2<ℓ≤101} (1 - 1/(ℓ-1)^2)) · 99/100`. -/
theorem prod101_bound :
    (65 / 100 : ℝ) <
      (∏ n ∈ (Finset.range 102).filter (fun n => n.Prime ∧ 2 < n), twinFactor n) * (99 / 100) := by
  rw [prod_twinFactor_le_101]
  simp only [twinFactor]
  norm_num

/-- Every finite partial product of `C₂` exceeds `0.65`. -/
theorem finset_prod_gt_065 (s : Finset OddPrime) :
    (65 / 100 : ℝ) <
      (∏ n ∈ (Finset.range 102).filter (fun n => n.Prime ∧ 2 < n), twinFactor n) * (99 / 100) ∧
    (∏ n ∈ (Finset.range 102).filter (fun n => n.Prime ∧ 2 < n), twinFactor n) * (99 / 100) ≤
      ∏ ℓ ∈ s, twinFactor ℓ.1 := by
  classical
  refine ⟨prod101_bound, ?_⟩
  set S : Finset ℕ := s.image (fun ℓ : OddPrime => ℓ.1) with hS
  have hSmem : ∀ n ∈ S, n.Prime ∧ 2 < n := by
    intro n hn
    obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hn
    exact ℓ.2
  have heq : ∏ ℓ ∈ s, twinFactor ℓ.1 = ∏ n ∈ S, twinFactor n := by
    have hinj : Set.InjOn (fun ℓ : OddPrime => ℓ.1) (s : Set OddPrime) :=
      fun a _ b _ h => Subtype.ext h
    rw [hS, Finset.prod_image hinj]
  rw [heq]
  set P := (Finset.range 102).filter (fun n => n.Prime ∧ 2 < n) with hP
  have hfac : ∀ n ∈ S, 0 ≤ twinFactor n ∧ twinFactor n ≤ 1 :=
    fun n hn => twinFactor_mem (hSmem n hn).2
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun n => n ≤ 101)]
  -- small part
  have hsmall : ∏ n ∈ P, twinFactor n ≤ ∏ n ∈ S.filter (fun n => n ≤ 101), twinFactor n := by
    have hsub : S.filter (fun n => n ≤ 101) ⊆ P := by
      intro n hn
      rw [Finset.mem_filter] at hn
      rw [hP, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hSmem n hn.1⟩
    rw [← Finset.prod_sdiff hsub]
    have hPfac : ∀ n ∈ P, 0 ≤ twinFactor n ∧ twinFactor n ≤ 1 := by
      intro n hn
      rw [hP, Finset.mem_filter] at hn
      exact twinFactor_mem hn.2.2
    have h1 : ∏ n ∈ P \ S.filter (fun n => n ≤ 101), twinFactor n ≤ 1 :=
      Finset.prod_le_one₀ (fun n hn => (hPfac n (Finset.sdiff_subset hn)).1)
        (fun n hn => (hPfac n (Finset.sdiff_subset hn)).2)
    have h2 : 0 ≤ ∏ n ∈ S.filter (fun n => n ≤ 101), twinFactor n :=
      Finset.prod_nonneg (fun n hn => (hPfac n (hsub hn)).1)
    nlinarith
  -- large part
  set T := S.filter (fun n => ¬ n ≤ 101) with hT
  have hlarge : (99 / 100 : ℝ) ≤ ∏ n ∈ T, twinFactor n := by
    have hW := one_sub_sum_le_prod_one_sub T (fun n => 1 / ((n : ℝ) - 1) ^ 2)
      (fun n _ => by positivity)
      (fun n hn => by
        have h3 := (hSmem n (Finset.mem_filter.mp hn).1).2
        have := twinFactor_mem h3
        unfold twinFactor at this; linarith)
    have hsum : ∑ n ∈ T, 1 / ((n : ℝ) - 1) ^ 2 ≤ 1 / 100 := by
      set M := T.sup id + 102
      have hsub : T ⊆ Finset.Icc 102 M := by
        intro n hn
        have hle : n ≤ T.sup id := Finset.le_sup (f := id) hn
        have := (Finset.mem_filter.mp hn).2
        rw [Finset.mem_Icc]; constructor <;> omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun n : ℕ => 1 / ((n : ℝ) - 1) ^ 2) (fun _ _ _ => by positivity)
      have htel := tail_sum_inv_sq_le M (by omega)
      have hM : (101 : ℝ) ≤ M := by exact_mod_cast (show 101 ≤ M by omega)
      have : 0 ≤ 1 / ((M : ℝ) - 1) := by
        apply div_nonneg zero_le_one; linarith
      linarith
    unfold twinFactor
    linarith
  have hP0 : 0 ≤ ∏ n ∈ P, twinFactor n :=
    Finset.prod_nonneg (fun n hn => by
      rw [hP, Finset.mem_filter] at hn; exact (twinFactor_mem hn.2.2).1)
  have hsm0 : 0 ≤ ∏ n ∈ S.filter (fun n => n ≤ 101), twinFactor n := le_trans hP0 hsmall
  calc (∏ n ∈ P, twinFactor n) * (99 / 100)
      ≤ (∏ n ∈ S.filter (fun n => n ≤ 101), twinFactor n) * (99 / 100) := by
        nlinarith
    _ ≤ (∏ n ∈ S.filter (fun n => n ≤ 101), twinFactor n) * ∏ n ∈ T, twinFactor n := by
        nlinarith

/-- **`C₂ > 0.65`.** -/
theorem C2_gt_065 : (65 / 100 : ℝ) < C2 := by
  set c : ℝ := (∏ n ∈ (Finset.range 102).filter (fun n => n.Prime ∧ 2 < n), twinFactor n) *
    (99 / 100)
  have hc : (65 / 100 : ℝ) < c := (finset_prod_gt_065 ∅).1
  by_cases h : Multipliable (fun ℓ : OddPrime => twinFactor ℓ.1)
  · have : c ≤ C2 := ge_of_tendsto' h.hasProd (fun s => (finset_prod_gt_065 s).2)
    linarith
  · unfold C2
    rw [tprod_eq_one_of_not_multipliable h]
    norm_num

/-- Every finite partial product of `C₂` is at most `1`, hence `C₂ ≤ 1`. -/
theorem C2_le_one : C2 ≤ 1 := by
  by_cases h : Multipliable (fun ℓ : OddPrime => twinFactor ℓ.1)
  · exact le_of_tendsto' h.hasProd (fun s => Finset.prod_le_one₀
      (fun ℓ _ => (twinFactor_mem ℓ.2.2).1) (fun ℓ _ => (twinFactor_mem ℓ.2.2).2))
  · unfold C2
    rw [tprod_eq_one_of_not_multipliable h]

end GoldbachBelowTwo
