import GoldbachBelowTwo.Analytic.AllEvenC2

/-!
# Two-sided partial-product bounds for `C₂`

With `P_K = ∏_{2 < p < K, p prime} twinFactor p`:
* `C2_multipliable`: the defining product of `C₂` is multipliable;
* `C2_le_partial`: `C₂ ≤ P_K`;
* `partial_mul_le_C2`: `P_K · (1 - 1/(K-2)) ≤ C₂` for `K ≥ 3` (telescoping tail).
-/

open Finset

namespace GoldbachBelowTwo.Distribution.TransferEuler.Inputs

open GoldbachBelowTwo

/-- Partial product of `C₂` over the odd primes `< K`. -/
noncomputable def C2partial (K : ℕ) : ℝ :=
  ∏ n ∈ (Finset.range K).filter (fun n => n.Prime ∧ 2 < n), twinFactor n

theorem summable_inv_sub_one_sq : Summable (fun n : ℕ => 1 / ((n : ℝ) - 1) ^ 2) := by
  rw [← summable_nat_add_iff 1]
  have h := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  refine h.congr fun n => ?_
  push_cast; ring_nf

theorem C2_multipliable : Multipliable (fun ℓ : OddPrime => twinFactor ℓ.1) := by
  have hs : Summable (fun ℓ : OddPrime => -(1 / ((ℓ.1 : ℝ) - 1) ^ 2)) :=
    (summable_inv_sub_one_sq.comp_injective (Subtype.val_injective)).neg
  have := Real.multipliable_one_add_of_summable hs
  refine this.congr fun ℓ => ?_
  unfold twinFactor; ring

theorem partial_le_of_sub {S T : Finset ℕ} (hST : S ⊆ T) (hT : ∀ n ∈ T, 2 < n) :
    ∏ n ∈ T, twinFactor n ≤ ∏ n ∈ S, twinFactor n := by
  rw [← Finset.prod_sdiff hST]
  have h1 : ∏ n ∈ T \ S, twinFactor n ≤ 1 :=
    Finset.prod_le_one₀ (fun n hn => (twinFactor_mem (hT n (Finset.sdiff_subset hn))).1)
      (fun n hn => (twinFactor_mem (hT n (Finset.sdiff_subset hn))).2)
  have h2 : 0 ≤ ∏ n ∈ S, twinFactor n :=
    Finset.prod_nonneg (fun n hn => (twinFactor_mem (hT n (hST hn))).1)
  nlinarith

theorem C2_le_partial (K : ℕ) : C2 ≤ C2partial K := by
  classical
  set P := (Finset.range K).filter (fun n => n.Prime ∧ 2 < n) with hP
  have hinjAll : Set.InjOn (fun ℓ : OddPrime => ℓ.1) ((fun ℓ : OddPrime => ℓ.1) ⁻¹' (P : Set ℕ)) :=
    fun a _ b _ h => Subtype.ext h
  set sK : Finset OddPrime := P.preimage (fun ℓ : OddPrime => ℓ.1) hinjAll with hsK
  have hval : ∀ s : Finset OddPrime, ∏ ℓ ∈ s, twinFactor ℓ.1 =
      ∏ n ∈ s.image (fun ℓ : OddPrime => ℓ.1), twinFactor n := by
    intro s
    have hinj : Set.InjOn (fun ℓ : OddPrime => ℓ.1) (s : Set OddPrime) :=
      fun a _ b _ h => Subtype.ext h
    rw [Finset.prod_image hinj]
  have himg : sK.image (fun ℓ : OddPrime => ℓ.1) = P := by
    ext n
    simp only [Finset.mem_image, hsK, Finset.mem_preimage]
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩; exact hℓ
    · intro hn
      have hn' := hn
      rw [hP, Finset.mem_filter] at hn'
      exact ⟨⟨n, hn'.2⟩, hn, rfl⟩
  have hK : ∏ ℓ ∈ sK, twinFactor ℓ.1 = C2partial K := by
    rw [hval, himg]; rfl
  have hev : ∀ᶠ s : Finset OddPrime in Filter.atTop, ∏ ℓ ∈ s, twinFactor ℓ.1 ≤ C2partial K := by
    filter_upwards [Filter.eventually_ge_atTop sK] with s hs
    rw [← hK, hval, hval]
    refine partial_le_of_sub (Finset.image_subset_image hs) ?_
    intro n hn
    obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.mp hn
    exact ℓ.2.2
  exact le_of_tendsto C2_multipliable.hasProd hev

/-- Telescoping: `∑_{n=K}^{M} 1/(n-1)^2 ≤ 1/(K-2) - 1/(M-1)` for `3 ≤ K ≤ M`. -/
theorem tail_sum_inv_sq_le_gen (K M : ℕ) (hK : 3 ≤ K) (hM : K ≤ M) :
    ∑ n ∈ Finset.Icc K M, 1 / ((n : ℝ) - 1) ^ 2 ≤ 1 / ((K : ℝ) - 2) - 1 / ((M : ℝ) - 1) := by
  have hK' : (3 : ℝ) ≤ K := by exact_mod_cast hK
  induction M, hM using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by nlinarith)
      (by nlinarith)]
    nlinarith
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm' : (K : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    have key : 1 / ((m : ℝ) + 1 - 1) ^ 2 ≤ 1 / ((m : ℝ) - 1) - 1 / ((m : ℝ) + 1 - 1) := by
      have e : (m : ℝ) + 1 - 1 = m := by ring
      rw [e, div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by nlinarith)
        (by nlinarith)]
      nlinarith
    linarith

theorem partial_mul_le_finset_prod (K : ℕ) (hK : 3 ≤ K) (s : Finset OddPrime) :
    C2partial K * (1 - 1 / ((K : ℝ) - 2)) ≤ ∏ ℓ ∈ s, twinFactor ℓ.1 := by
  classical
  have hK' : (3 : ℝ) ≤ K := by exact_mod_cast hK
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
  set P := (Finset.range K).filter (fun n => n.Prime ∧ 2 < n) with hP
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun n => n < K)]
  have hsmall : ∏ n ∈ P, twinFactor n ≤ ∏ n ∈ S.filter (fun n => n < K), twinFactor n := by
    refine partial_le_of_sub ?_ ?_
    · intro n hn
      rw [Finset.mem_filter] at hn
      rw [hP, Finset.mem_filter, Finset.mem_range]
      exact ⟨hn.2, hSmem n hn.1⟩
    · intro n hn
      rw [hP, Finset.mem_filter] at hn
      exact hn.2.2
  set T := S.filter (fun n => ¬ n < K) with hT
  have hlarge : 1 - 1 / ((K : ℝ) - 2) ≤ ∏ n ∈ T, twinFactor n := by
    have hW := one_sub_sum_le_prod_one_sub T (fun n => 1 / ((n : ℝ) - 1) ^ 2)
      (fun n _ => by positivity)
      (fun n hn => by
        have h3 := (hSmem n (Finset.mem_filter.mp hn).1).2
        have := twinFactor_mem h3
        unfold twinFactor at this; linarith)
    have hsum : ∑ n ∈ T, 1 / ((n : ℝ) - 1) ^ 2 ≤ 1 / ((K : ℝ) - 2) := by
      set M := T.sup id + K
      have hsub : T ⊆ Finset.Icc K M := by
        intro n hn
        have hle : n ≤ T.sup id := Finset.le_sup (f := id) hn
        have := (Finset.mem_filter.mp hn).2
        rw [Finset.mem_Icc]; constructor <;> omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun n : ℕ => 1 / ((n : ℝ) - 1) ^ 2) (fun _ _ _ => by positivity)
      have htel := tail_sum_inv_sq_le_gen K M hK (by omega)
      have hM : (K : ℝ) ≤ M := by exact_mod_cast (show K ≤ M by omega)
      have : 0 ≤ 1 / ((M : ℝ) - 1) := by
        apply div_nonneg zero_le_one; linarith
      linarith
    unfold twinFactor
    linarith
  have hP0 : 0 ≤ ∏ n ∈ P, twinFactor n :=
    Finset.prod_nonneg (fun n hn => by
      rw [hP, Finset.mem_filter] at hn; exact (twinFactor_mem hn.2.2).1)
  have hsm0 : 0 ≤ ∏ n ∈ S.filter (fun n => n < K), twinFactor n := le_trans hP0 hsmall
  have hq0 : 0 ≤ 1 - 1 / ((K : ℝ) - 2) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  unfold C2partial
  calc (∏ n ∈ P, twinFactor n) * (1 - 1 / ((K : ℝ) - 2))
      ≤ (∏ n ∈ S.filter (fun n => n < K), twinFactor n) * (1 - 1 / ((K : ℝ) - 2)) :=
        mul_le_mul_of_nonneg_right hsmall hq0
    _ ≤ (∏ n ∈ S.filter (fun n => n < K), twinFactor n) * ∏ n ∈ T, twinFactor n :=
        mul_le_mul_of_nonneg_left hlarge hsm0

theorem partial_mul_le_C2 (K : ℕ) (hK : 3 ≤ K) :
    C2partial K * (1 - 1 / ((K : ℝ) - 2)) ≤ C2 :=
  ge_of_tendsto' C2_multipliable.hasProd (fun s => partial_mul_le_finset_prod K hK s)

end GoldbachBelowTwo.Distribution.TransferEuler.Inputs
