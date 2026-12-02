import GoldbachBelowTwo.Core.Split
import GoldbachBelowTwo.Core.SingularSeries
import GoldbachBelowTwo.External.Premises
import GoldbachBelowTwo.Arithmetic.LogBounds

/-!
# Corollary 5.2 (variant): infinitely many primes `p` with `p + 2 = r q`, `r ≤ q^{0.72}`

Uses Wu's 1.104 instead of Runbo Li's 1.2759; see `ShiftTwoPremises`.
-/

open Real Filter

namespace GoldbachBelowTwo

open Classical in
/-- `#{p ≤ x : p prime, FactorOK bShift (p + 2)}`. -/
noncomputable def goodCount (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun p => p.Prime ∧ FactorOK bShift (p + 2))).card

theorem chenCount_le_good_add_wedge (x : ℕ) : chenCount x ≤ goodCount x + wedgeCount x := by
  classical
  unfold chenCount goodCount wedgeCount
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro p hp
  rw [Finset.mem_filter] at hp
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
  rcases (twoFactor_iff bShift (p + 2)).1 hp.2.2 with h | h
  · exact Or.inl ⟨hp.1, hp.2.1, h⟩
  · exact Or.inr ⟨hp.1, hp.2.1, h⟩

/-- The real-variable version: `2 C_2 x / (log x)^2 → ∞`. -/
theorem U_real_tendsto :
    Tendsto (fun x : ℝ => 2 * C2 * x / (Real.log x) ^ 2) atTop atTop := by
  have hc : 0 < 2 * C2 := by have := C2_pos; positivity
  have h0 := Real.tendsto_pow_log_div_mul_add_atTop (2 * C2) 0 2 hc.ne'
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x ^ 2 / (2 * C2 * x + 0) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have := Real.log_pos hx
    have : (0 : ℝ) < x := by linarith
    positivity
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 2 / (2 * C2 * x + 0)) atTop
      (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨h0, hpos⟩
  refine h1.inv_tendsto_nhdsGT_zero.congr (fun x => ?_)
  simp [inv_div]

theorem U_tendsto : Tendsto U atTop atTop :=
  U_real_tendsto.comp tendsto_natCast_atTop_atTop

/-- `1.104 - 3.27 log(1/b) > 0.00855` for `b = 0.72`. -/
theorem shift_two_margin : (855 / 100000 : ℝ) < 1104 / 1000 - 327 / 100 * Real.log (1 / bShift) := by
  have := log_inv_bShift_lt
  linarith

theorem shift_two (P : ShiftTwoPremises) :
    Set.Infinite {p : ℕ | p.Prime ∧ FactorOK bShift (p + 2)} := by
  classical
  intro hfin
  set K := hfin.toFinset.card with hK
  have hgood : ∀ x, goodCount x ≤ K := by
    intro x
    unfold goodCount
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Set.Finite.mem_toFinset]
    exact hp.2
  have hε : (0 : ℝ) < 1 / 100000 := by norm_num
  have hev := ((P.wu_lower).and (P.wei_upper _ hε)).and
    (U_tendsto.eventually_ge_atTop (200 * ((K : ℝ) + 1)))
  obtain ⟨x, ⟨hli, hwei⟩, hU⟩ := hev.exists
  have hchen : (chenCount x : ℝ) ≤ goodCount x + wedgeCount x := by
    exact_mod_cast chenCount_le_good_add_wedge x
  have hg : (goodCount x : ℝ) ≤ K := by exact_mod_cast hgood x
  have hm := shift_two_margin
  have hm' : 0 ≤ (1104 / 1000 - 327 / 100 * Real.log (1 / bShift) - 1 / 100000 - 1 / 200) := by
    linarith
  have hU0 : 0 ≤ U x := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    linarith
  have := mul_nonneg hm' hU0
  linarith

end GoldbachBelowTwo
