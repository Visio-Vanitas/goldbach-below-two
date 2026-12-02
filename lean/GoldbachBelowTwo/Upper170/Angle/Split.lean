import GoldbachBelowTwo.Upper170.Angle.Dusart

/-!
# Lemma `upper-angle`, split at `R₀` (proved modulo the large-`r` sum)

Small `r ≤ R₀`: the fiber has at most `⌊r^{1/b}⌋` elements, so the total is at most the
`N`-independent constant `angleSmallConst b R₀ = ∑_{r ≤ R₀} r^{1/b}`.
Large `r > R₀ ≥ 88790`: each fiber is at most `max 0 (dusU M_r - dusL (r-1))` (Dusart).
-/

open Finset Real

namespace GoldbachBelowTwo.Upper170

/-- `∑_{r ≤ R₀} r^{1/b}`: bounds the small-`r` part independently of `N`. -/
noncomputable def angleSmallConst (b : ℝ) (R0 : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (R0 + 1), (r : ℝ) ^ b⁻¹

theorem angleFiber_card_le_rpow {b : ℝ} (N r : ℕ) (hr : 1 ≤ r) :
    ((angleFiber b N r).card : ℝ) ≤ (r : ℝ) ^ b⁻¹ := by
  have h1 : (angleFiber b N r).card ≤ ⌊(r : ℝ) ^ b⁻¹⌋₊ := by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Nat.card_Icc]
    have := min_le_right ((N - 1) / r) ⌊(r : ℝ) ^ b⁻¹⌋₊
    omega
  calc ((angleFiber b N r).card : ℝ) ≤ (⌊(r : ℝ) ^ b⁻¹⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ (r : ℝ) ^ b⁻¹ := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem two_le_angleTop {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) {N r : ℕ}
    (hr : r ∈ angleSmall N) (h2 : 2 ≤ r) : 2 ≤ angleTop b N r := by
  simp only [angleSmall, Finset.mem_filter, Finset.mem_range] at hr
  unfold angleTop
  refine le_min ?_ ?_
  · rw [Nat.le_div_iff_mul_le (by omega)]
    have : 2 * r ≤ r * r := Nat.mul_le_mul_right r h2
    omega
  · apply Nat.le_floor
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
    have : (r : ℝ) ^ (1 : ℝ) ≤ (r : ℝ) ^ b⁻¹ :=
      Real.rpow_le_rpow_of_exponent_le hr1 (one_le_inv₀ hb |>.2 hb1)
    rw [Real.rpow_one] at this
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast h2
    push_cast; linarith

/-- **Lemma `upper-angle`, split form.** With Dusart's bounds, the `angle` field holds once
(i) the small-`r` constant is `≤ (N/log N) eS` and (ii) the large-`r` Dusart sum is
`≤ (N/log N)(∫_θ^{1/2} du/(u(1-u)) + eL)` (the residual partial-summation premise). -/
theorem angle_of_dusart {b θ eS eL : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hD : DusartBounds)
    {N R0 : ℕ} (hR0 : 88790 ≤ R0)
    (hS : angleSmallConst b R0 ≤ N / Real.log N * eS)
    (hL : (∑ r ∈ (angleSmall N).filter (fun r => ¬ r ≤ R0),
        max 0 (dusU (angleTop b N r) - dusL ((r - 1 : ℕ) : ℝ)))
      ≤ N / Real.log N * ((∫ u in θ..(1 / 2), 1 / (u * (1 - u))) + eL)) :
    ((excludedPairs b N).card : ℝ)
      ≤ N / Real.log N * ((∫ u in θ..(1 / 2), 1 / (u * (1 - u))) + (eS + eL)) := by
  have h0 : ((excludedPairs b N).card : ℝ) ≤
      ∑ r ∈ angleSmall N, ((angleFiber b N r).card : ℝ) := by
    exact_mod_cast card_excludedPairs_le_sum hb N
  rw [← Finset.sum_filter_add_sum_filter_not (angleSmall N) (fun r => r ≤ R0)] at h0
  have hsmall : (∑ r ∈ (angleSmall N).filter (fun r => r ≤ R0),
      ((angleFiber b N r).card : ℝ)) ≤ angleSmallConst b R0 := by
    unfold angleSmallConst
    refine (Finset.sum_le_sum (fun r hr => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · rw [Finset.mem_filter] at hr
      simp only [angleSmall, Finset.mem_filter] at hr
      exact angleFiber_card_le_rpow N r hr.1.2.1.one_le
    · intro r hr
      rw [Finset.mem_filter] at hr
      rw [Finset.mem_range]; omega
    · intro r _ _; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hlarge : (∑ r ∈ (angleSmall N).filter (fun r => ¬ r ≤ R0),
      ((angleFiber b N r).card : ℝ)) ≤ ∑ r ∈ (angleSmall N).filter (fun r => ¬ r ≤ R0),
        max 0 (dusU (angleTop b N r) - dusL ((r - 1 : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum (fun r hr => ?_)
    rw [Finset.mem_filter] at hr
    have h1 : ((angleFiber b N r).card : ℝ) ≤
        ((Nat.primeCounting (angleTop b N r) - Nat.primeCounting' r : ℕ) : ℝ) := by
      exact_mod_cast angleFiber_card_le b N r
    exact h1.trans (fiber_le_dusart hD (two_le_angleTop hb hb1 hr.1 (by omega)) (by omega))
  have : N / Real.log N * ((∫ u in θ..(1 / 2), 1 / (u * (1 - u))) + (eS + eL))
      = N / Real.log N * eS + N / Real.log N * ((∫ u in θ..(1 / 2), 1 / (u * (1 - u))) + eL) := by
    ring
  rw [this]
  linarith

end GoldbachBelowTwo.Upper170
