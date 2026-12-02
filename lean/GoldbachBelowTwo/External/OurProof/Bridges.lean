import GoldbachBelowTwo.External.OurProof.Manuscript
import GoldbachBelowTwo.External.OurProof.GRH
import GoldbachBelowTwo.External.AllEvenCellPremises
import GoldbachBelowTwo.Main.AllEvenCells
import GoldbachBelowTwo.Main.AllEven

/-!
# Bridges from the Our-Proof propositions to our premises (reuse plan, WP3)

The Our-Proof formalization of Li–Shen §2–§3 (reused with the authors' permission) proves,
under its `GeneralizedRiemannHypothesis`, the first-cell Proposition (`LowerProposition`) and the
half-line Proposition (`UpperProposition`, Lean coefficient `.0059`). We record these as the
premise structure `OurProofPremises` (with the half-line coefficient `.0127` of the retuned
version, `UpperPropositionSharp`), and prove here, without further premises:

* B1 `countedPrimes_card_le`   : `#countedPrimes N ≤ countWith N SqfTwo`;
* B2 `lowerWeight_le_availSum` : `lowerWeight N ≤ availSum N (cellWeight true)`;
* B3 `lowerProduct_eq_VN`      : `lowerProduct N = V_N(e^{65/16})`;
* B4 `singularSeries_eq`       : `singularSeries N = 2 e^{-γ} C_N`;
* B5 `avail_first_of_lower`    : `LowerProposition → ` our field `avail_first`;
* B6 `halfline_lower_of_upper` : `UpperPropositionSharp → ` our field `halfline_lower`;
* `allEvenCellPremises_of_ourProof`, `all_even_ourProof`: Theorem 4.1 with these two fields
  supplied by Our-Proof and GRH supplied by `DirichletLNonvanishingRightOfHalf`
  (via `grh_of_nonvanishing`).
-/

open Real Finset

namespace GoldbachBelowTwo.OurProof

open GoldbachBelowTwo.AllEvenCells

/-- The Our-Proof theorems, as premises. `section_two` is Our-Proof's
`ChenSections.section_two_under_grh` (proved there, Lean 4.35 / Mathlib 56a00585);
`section_three_sharp` is the `.0127` retuning of `ChenSections.section_three_under_grh`
(reuse plan §1.3, Option A). Both are to be replaced by the ported proofs. -/
structure OurProofPremises : Prop where
  section_two : GeneralizedRiemannHypothesis → LowerProposition
  section_three_sharp : GeneralizedRiemannHypothesis → UpperPropositionSharp

/-! ### B1–B4: the counting objects -/

/-- B1: Our-Proof's counted primes are among ours. -/
theorem countedPrimes_card_le (N : ℕ) : (countedPrimes N).card ≤ countWith N SqfTwo := by
  classical
  unfold countWith
  apply Finset.card_le_card
  intro p hp
  rw [countedPrimes, Finset.mem_filter] at hp
  obtain ⟨hr, hprime, h2, hsq, hlen⟩ := hp
  rw [Finset.mem_filter]
  refine ⟨hr, hprime, ?_⟩
  rcases prime_or_distinct_semiprime h2 hsq hlen with h | ⟨q, r, hq, hr', hqr, hm⟩
  · exact Or.inl h
  · rcases lt_or_gt_of_ne hqr with h | h
    · exact Or.inr ⟨q, r, hq, hr', h, hm⟩
    · exact Or.inr ⟨r, q, hr', hq, h, by rw [hm, mul_comm]⟩

/-- B2: the §2 weight (coprime counted primes, `log p (p/N)(1-p/N)`) is at most our available
quadratic weighted count. -/
theorem lowerWeight_le_availSum (N : ℕ) : lowerWeight N ≤ availSum N (cellWeight true) := by
  classical
  unfold lowerWeight availSum weightedCount
  set g : ℕ → ℝ := fun p => Real.log p * cellWeight true (((N - p : ℕ) : ℝ) / N)
  have hterm : ∀ p ∈ (countedPrimes N).filter (fun p => p.Coprime N),
      Real.log (p : ℝ) * (p / (N : ℝ)) * (1 - p / (N : ℝ)) = g p := by
    intro p hp
    have hpN : p < N := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp only [g, cellWeight, ↓reduceIte, Nat.cast_sub hpN.le]
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp1, -⟩ := Finset.mem_filter.1 hp
    rw [countedPrimes, Finset.mem_filter] at hp1
    obtain ⟨hr, hprime, h2, hsq, hlen⟩ := hp1
    rw [Finset.mem_filter]
    refine ⟨hr, hprime, ?_⟩
    rcases prime_or_distinct_semiprime h2 hsq hlen with h | ⟨q, r, hq, hr', hqr, hm⟩
    · exact Or.inl h
    · rcases lt_or_gt_of_ne hqr with h | h
      · exact Or.inr ⟨q, r, hq, hr', h, hm⟩
      · exact Or.inr ⟨r, q, hr', hq, h, by rw [hm, mul_comm]⟩
  · intro p hp _
    obtain ⟨hr, hprime, -⟩ := Finset.mem_filter.1 hp
    have hpN : p < N := Finset.mem_range.1 hr
    have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)
    have hx0 : 0 ≤ ((N - p : ℕ) : ℝ) / N := by positivity
    have hx1 : ((N - p : ℕ) : ℝ) / N ≤ 1 := by
      rw [div_le_one hN]; exact_mod_cast Nat.sub_le N p
    simp only [cellWeight, ↓reduceIte]
    exact mul_nonneg hlog (mul_nonneg hx0 (by linarith))

/-- B3: Our-Proof's lower product is our `V_N(e^{65/16})`. -/
theorem lowerProduct_eq_VN (N : ℕ) : lowerProduct N = VN N (Real.exp (65 / 16)) := by
  classical
  unfold lowerProduct VN oddPrimesUpTo
  rw [Finset.filter_filter]
  have hs : ((Finset.range (⌊Real.exp (65 / 16 : ℝ)⌋₊ + 1)).filter
      (fun p => p.Prime ∧ 2 < p ∧ ¬ p ∣ N)) =
      (Finset.range (⌊Real.exp (65 / 16 : ℝ)⌋₊ + 1)).filter
        (fun ℓ => (ℓ.Prime ∧ 2 < ℓ) ∧ ¬ ℓ ∣ N) := by
    ext p; simp only [Finset.mem_filter, and_assoc]
  rw [hs]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have h2 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.1 hp).2.1.2
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- B4: Our-Proof's singular series is `2 e^{-γ} C_N`. -/
theorem singularSeries_eq (N : ℕ) :
    singularSeries N = 2 * Real.exp (-eulerMascheroniConstant) * CN N := by
  have hA : (∏' p : OddPrime, (1 - 1 / (((p.val : ℝ) - 1) ^ 2))) = C2 := rfl
  unfold singularSeries CN
  rw [hA]
  ring

/-- `upperScale N = 2 e^{-γ} H_N`. -/
theorem singularSeries_scale (N : ℕ) :
    singularSeries N * N / (Real.log N) ^ 2 = 2 * Real.exp (-eulerMascheroniConstant) * H N := by
  rw [singularSeries_eq]; unfold H; ring

/-! ### B5, B6: our premise fields -/

/-- B5: Proposition `first-paper` gives our `avail_first` (the cell `[42.83, 43]`,
`m = .008`, `log z = 65/16`). -/
theorem avail_first_of_lower (hL : LowerProposition) :
    ∀ N : ℕ, Even N → (4283 / 100 : ℝ) ≤ Real.log N → Real.log N ≤ 43 →
      (8 / 1000 : ℝ) * N * VN N (Real.exp (65 / 16)) * (1 / 6) ≤ availSum N (cellWeight true) := by
  intro N hN h1 h2
  have h := hL N hN (by norm_num; linarith) h2
  rw [lowerProduct_eq_VN] at h
  have e : (8 / 1000 : ℝ) * N * VN N (Real.exp (65 / 16)) * (1 / 6) =
      0.008 * ((N : ℝ) / 6) * VN N (Real.exp (65 / 16)) := by norm_num; ring
  rw [e]
  exact h.le.trans (lowerWeight_le_availSum N)

/-- B6: Proposition `tail` with coefficient `.0127` gives our `halfline_lower`. -/
theorem halfline_lower_of_upper (hU : UpperPropositionSharp) :
    ∀ N : ℕ, Even N → (4600 : ℝ) ≤ Real.log N →
      127 / 10000 * (2 * Real.exp (-eulerMascheroniConstant)) * H N ≤ countWith N SqfTwo := by
  intro N hN h1
  have h := hU N hN h1
  have e : (0.0127 : ℝ) * singularSeries N * N / (Real.log N) ^ 2 =
      127 / 10000 * (2 * Real.exp (-eulerMascheroniConstant)) * H N := by
    rw [mul_assoc, mul_div_assoc, singularSeries_scale]; norm_num; ring
  rw [e] at h
  exact h.le.trans (by exact_mod_cast countedPrimes_card_le N)

/-! ### Assembly -/

/-- `avail_first` from Our-Proof §2 and the half-plane zero theorem. -/
theorem avail_first_of_ourProof (hz : DirichletLNonvanishingRightOfHalf) (P : OurProofPremises) :
    ∀ N : ℕ, Even N → (4283 / 100 : ℝ) ≤ Real.log N → Real.log N ≤ 43 →
      (8 / 1000 : ℝ) * N * VN N (Real.exp (65 / 16)) * (1 / 6) ≤ availSum N (cellWeight true) :=
  avail_first_of_lower (P.section_two (grh_of_nonvanishing hz))

/-- `halfline_lower` from Our-Proof §3 (`.0127`) and the half-plane zero theorem. -/
theorem halfline_lower_of_ourProof (hz : DirichletLNonvanishingRightOfHalf) (P : OurProofPremises) :
    ∀ N : ℕ, Even N → (4600 : ℝ) ≤ Real.log N →
      127 / 10000 * (2 * Real.exp (-eulerMascheroniConstant)) * H N ≤ countWith N SqfTwo :=
  halfline_lower_of_upper (P.section_three_sharp (grh_of_nonvanishing hz))

/-- `AllEvenCellPremises` with the fields `avail_first` and `halfline_lower` supplied by
Our-Proof (under `DirichletLNonvanishingRightOfHalf`); the remaining fields are passed through. -/
theorem allEvenCellPremises_of_ourProof (hz : DirichletLNonvanishingRightOfHalf)
    (P : OurProofPremises)
    (avail_lower : ∀ C ∈ allCells, C.a ≠ 4283 / 100 → ∀ N : ℕ, Even N →
      (C.a : ℝ) ≤ Real.log N → Real.log N ≤ C.c →
      (C.m : ℝ) * N * VN N (Real.exp C.t) * (if C.quad then 1 / 6 else 1 / 2) ≤
        availSum N (cellWeight C.quad))
    (v_lower : ∀ C ∈ allCells, (C.v : ℝ) ≤ vProd (Real.exp C.t))
    (den_table : ∀ e ∈ gTable, (e.2 : ℝ) ≤ Gstar e.1)
    (exclusion : ∀ C ∈ allCells, C.special = false → ∀ N : ℕ, Even N →
      (C.a : ℝ) ≤ Real.log N → Real.log N ≤ C.c →
      exclSum bAll N (cellWeight C.quad) ≤
        N * VN N (Real.exp C.t) * Real.log N * supWeight C.quad * compBound C)
    (selberg_square : ∀ C ∈ allCells, C.special = true → ∀ N : ℕ, Even N →
      (C.a : ℝ) ≤ Real.log N → Real.log N ≤ C.c →
      exclSum bAll N (cellWeight C.quad) ≤
        N / 2 * (VN N (Real.exp C.t) / vProd (Real.exp C.t)) * colBound C)
    (bridge_lower : ∀ N : ℕ, Even N → (980 : ℝ) ≤ Real.log N → Real.log N ≤ 4600 →
      bridgeLower * (2 * Real.exp (-eulerMascheroniConstant)) * CN N * N / Real.log N ≤
        availSum N (cellWeight false))
    (bridge_exclusion : ∀ N : ℕ, Even N → (980 : ℝ) ≤ Real.log N → Real.log N ≤ 4600 →
      exclSum bAll N (cellWeight false) ≤
        tailBound (2501 / 10000) (Real.log N) * CN N * N / Real.log N)
    (halfline_exclusion : ∀ N : ℕ, Even N → (4600 : ℝ) ≤ Real.log N →
      (countWith N (ExclSqf bAll) : ℝ) ≤ tailBound (501 / 1000) (Real.log N) * H N) :
    AllEvenCellPremises where
  avail_first := avail_first_of_ourProof hz P
  avail_lower := avail_lower
  v_lower := v_lower
  den_table := den_table
  exclusion := exclusion
  selberg_square := selberg_square
  bridge_lower := bridge_lower
  halfline_lower := halfline_lower_of_ourProof hz P
  bridge_exclusion := bridge_exclusion
  halfline_exclusion := halfline_exclusion

/-- Theorem 4.1 (`D_b(N) > 0` for every even `N ≥ 4`, `b = 2499/2500`) with the first cell and
the half-line taken from Our-Proof (`OurProofPremises`) under `DirichletLNonvanishingRightOfHalf`,
and the other fine premises as in `allEvenCellPremises_of_ourProof`. -/
theorem all_even_ourProof (hz : DirichletLNonvanishingRightOfHalf) (P : OurProofPremises)
    (Q : AllEvenCellPremises)
    (hG : ∀ N : ℕ, Even N → 4 ≤ N → N ≤ 4 * 10 ^ 18 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N)
    (N : ℕ) (hN : Even N) (h4 : 4 ≤ N) : 0 < D bAll N :=
  all_even (allEvenPremises_of_fine
    (allEvenCellPremises_of_ourProof hz P Q.avail_lower Q.v_lower Q.den_table Q.exclusion
      Q.selberg_square Q.bridge_lower Q.bridge_exclusion Q.halfline_exclusion) hG) N hN h4

end GoldbachBelowTwo.OurProof
