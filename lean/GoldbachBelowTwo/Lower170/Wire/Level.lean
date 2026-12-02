import GoldbachBelowTwo.Lower170.Decomp.RowSetup

/-!
# Wire (3): the level `D N S = N^θ / ∏S`

Every prime of a marked set has label `< 16`, hence `log q / log N < e_16 = 589/2000`, so
`∏S ≤ N^{|key|·589/2000}`. With `|key|·589/2000 + 100/1149 ≤ θ`:
`zRough N = N^{100/1149} ≤ N^θ/∏S` (`zRough_le_levelD`) and `2 ≤ N^θ/∏S` (`D₀ = 2`).
-/

namespace GoldbachBelowTwo.Lower170.Wire

open GoldbachBelowTwo SignedWeight Finset GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp

/-- The level of the marked set `S`. -/
noncomputable def levelD (θ : ℝ) (N : ℕ) (S : Finset ℕ) : ℝ := (N : ℝ) ^ θ / ∏ q ∈ S, (q : ℝ)

theorem bandStart_mono16 : ∀ k < 16, bandStart (k + 1) ≤ bandStart 16 := by decide +kernel

theorem bandStart_16 : bandStart 16 = 589 / 2000 := by decide +kernel

theorem logRatio_lt_of_label {N q : ℕ} (h : bandLabel N q < 16) :
    logRatio N q < 589 / 2000 := by
  classical
  by_contra hc
  push Not at hc
  apply absurd h
  push Not
  have hsub : Finset.range 16 ⊆ (Finset.range 24).filter
      (fun k => ((bandStart (k + 1) : ℚ) : ℝ) ≤ logRatio N q) := by
    intro k hk
    have hk16 := Finset.mem_range.1 hk
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
    have h1 : ((bandStart (k + 1) : ℚ) : ℝ) ≤ ((bandStart 16 : ℚ) : ℝ) := by
      exact_mod_cast bandStart_mono16 k hk16
    rw [bandStart_16] at h1
    push_cast at h1
    linarith
  have := Finset.card_le_card hsub
  unfold bandLabel
  simpa using this

theorem marked_mem_lt {key : List ℕ} (hk : MarkedKey key) {N : ℕ} {S : Finset ℕ}
    (hS : S ∈ markedFam key N) {q : ℕ} (hq : q ∈ S) :
    q.Prime ∧ logRatio N q < 589 / 2000 := by
  classical
  have hS' := hS
  simp only [markedFam, roughPrimesBelow, Finset.mem_filter, Finset.mem_powersetCard] at hS'
  obtain ⟨⟨hSr, -⟩, hSk⟩ := hS'
  refine ⟨(Finset.mem_filter.1 (hSr hq)).2.1, logRatio_lt_of_label ?_⟩
  have hmem : bandLabel N q ∈ (key : Multiset ℕ) := by
    rw [hSk]; exact Multiset.mem_map_of_mem _ hq
  exact hk.2.2.2 _ (by simpa using hmem)

theorem prod_marked_le {key : List ℕ} (hk : MarkedKey key) {N : ℕ} (hN : 1 < N)
    {S : Finset ℕ} (hS : S ∈ markedFam key N) :
    ∏ q ∈ S, (q : ℝ) ≤ (N : ℝ) ^ ((key.length : ℝ) * (589 / 2000)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hq : ∀ q ∈ S, (q : ℝ) ≤ (N : ℝ) ^ ((589 : ℝ) / 2000) := by
    intro q hqS
    obtain ⟨hqP, hql⟩ := marked_mem_lt hk hS hqS
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hqP.pos
    unfold logRatio at hql
    rw [div_lt_iff₀ hlN] at hql
    rw [← Real.log_le_log_iff hq0 (Real.rpow_pos_of_pos hN0 _), Real.log_rpow hN0]
    linarith
  have h1 := Finset.prod_le_prod₀ (s := S) (f := fun q : ℕ => (q : ℝ))
    (g := fun _ => (N : ℝ) ^ ((589 : ℝ) / 2000)) (fun q _ => Nat.cast_nonneg q) hq
  rw [Finset.prod_const, (mem_markedFam hS).2] at h1
  rw [mul_comm, Real.rpow_mul hN0.le, Real.rpow_natCast]
  exact h1

theorem prod_marked_pos {key : List ℕ} (hk : MarkedKey key) {N : ℕ} {S : Finset ℕ}
    (hS : S ∈ markedFam key N) : 0 < ∏ q ∈ S, (q : ℝ) :=
  Finset.prod_pos fun q hq => by exact_mod_cast (marked_mem_lt hk hS hq).1.pos

/-- **Wire (3a)**: `zRough N ≤ D N S`. -/
theorem zRough_le_levelD {key : List ℕ} (hk : MarkedKey key) {θ : ℝ}
    (hθ : (key.length : ℝ) * (589 / 2000) + 100 / 1149 ≤ θ) {N : ℕ} (hN : 1 < N)
    {S : Finset ℕ} (hS : S ∈ markedFam key N) : zRough N ≤ levelD θ N S := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hP := prod_marked_le hk hN hS
  have hP0 := prod_marked_pos hk hS
  unfold levelD zRough
  rw [le_div_iff₀ hP0]
  calc (N : ℝ) ^ ((100 : ℝ) / 1149) * ∏ q ∈ S, (q : ℝ)
      ≤ (N : ℝ) ^ ((100 : ℝ) / 1149) * (N : ℝ) ^ ((key.length : ℝ) * (589 / 2000)) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
    _ = (N : ℝ) ^ ((100 : ℝ) / 1149 + (key.length : ℝ) * (589 / 2000)) := by
        rw [Real.rpow_add (by linarith)]
    _ ≤ (N : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

/-- **Wire (3b)**: `2 ≤ D N S` on the range (so `D₀ = 2`). -/
theorem two_le_levelD {key : List ℕ} (hk : MarkedKey key) {θ : ℝ}
    (hθ : (key.length : ℝ) * (589 / 2000) + 100 / 1149 ≤ θ) {N : ℕ} (hN : InRange N)
    {S : Finset ℕ} (hS : S ∈ markedFam key N) : 2 ≤ levelD θ N S :=
  le_trans (two_le_zRough (le_trans E7_ge hN.2))
    (zRough_le_levelD hk hθ (lt_of_lt_of_le (by norm_num) (le_trans E7_ge hN.2)) hS)

end GoldbachBelowTwo.Lower170.Wire
