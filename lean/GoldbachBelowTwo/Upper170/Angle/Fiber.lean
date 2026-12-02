import GoldbachBelowTwo.Upper170.ExcludedPairs

/-!
# Fibering the excluded pairs over the small prime `r` (proved)

`#excludedPairs b N ≤ ∑_{r prime, r² < N} #{q prime : r ≤ q ≤ min((N-1)/r, ⌊r^{1/b}⌋)}`
(for `b > 0`): the first step of Lemma `upper-angle` (paper/upper.tex). The inner count
is a difference of prime-counting values, to be compared with the radial integral
(`AngleAntideriv.integral_radial`) by partial summation against a Dusart-type bound.
-/

open Finset

namespace GoldbachBelowTwo.Upper170

/-- The admissible small primes `r` (`r² < N`). -/
noncomputable def angleSmall (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun r => r.Prime ∧ r * r < N)

/-- The admissible partners `q` of `r`: primes in `[r, min((N-1)/r, ⌊r^{1/b}⌋)]`. -/
noncomputable def angleFiber (b : ℝ) (N r : ℕ) : Finset ℕ :=
  (Finset.Icc r (min ((N - 1) / r) ⌊(r : ℝ) ^ b⁻¹⌋₊)).filter Nat.Prime

theorem card_excludedPairs_le_sum {b : ℝ} (hb : 0 < b) (N : ℕ) :
    (excludedPairs b N).card ≤ ∑ r ∈ angleSmall N, (angleFiber b N r).card := by
  classical
  set A := excludedPairs b N
  have hmem : ∀ x ∈ A, x.1.Prime ∧ x.2.Prime ∧ x.1 ≤ x.2 ∧ x.1 * x.2 < N ∧
      (x.2 : ℝ) ^ b < x.1 := by
    intro x hx
    simp only [A, excludedPairs, Finset.mem_filter] at hx
    exact hx.2
  rw [Finset.card_eq_sum_card_image Prod.fst A]
  have himg : A.image Prod.fst ⊆ angleSmall N := by
    intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨hr, _, hrq, hm, _⟩ := hmem x hx
    have : x.1 * x.1 ≤ x.1 * x.2 := Nat.mul_le_mul_left _ hrq
    have h1 := hr.one_le
    have : x.1 ≤ x.1 * x.1 := Nat.le_mul_of_pos_right _ (by omega)
    simp only [angleSmall, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hr, by omega⟩
  refine (Finset.sum_le_sum ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => Nat.zero_le _))
  intro r _
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    obtain ⟨hxA, hx1⟩ := hx
    obtain ⟨hr, hq, hrq, hm, hb'⟩ := hmem x hxA
    subst hx1
    have hr0 := hr.pos
    simp only [angleFiber, Finset.coe_filter, Finset.mem_Icc]
    show _ ∧ _
    refine ⟨⟨hrq, le_min ?_ ?_⟩, hq⟩
    · rw [Nat.le_div_iff_mul_le hr0]
      have : x.2 * x.1 = x.1 * x.2 := Nat.mul_comm _ _
      omega
    · apply Nat.le_floor
      have hq0 : (0 : ℝ) ≤ (x.2 : ℝ) := Nat.cast_nonneg _
      have hqb : (0 : ℝ) ≤ (x.2 : ℝ) ^ b := Real.rpow_nonneg hq0 _
      calc (x.2 : ℝ) = ((x.2 : ℝ) ^ b) ^ b⁻¹ := (Real.rpow_rpow_inv hq0 hb.ne').symm
        _ ≤ (x.1 : ℝ) ^ b⁻¹ := Real.rpow_le_rpow hqb hb'.le (inv_nonneg.2 hb.le)
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    exact Prod.ext (hx.2.trans hy.2.symm) hxy

end GoldbachBelowTwo.Upper170
