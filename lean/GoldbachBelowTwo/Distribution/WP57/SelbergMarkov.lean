import Mathlib

/-!
# WP-7 (T10): the Markov lower bound for the Selberg normaliser

`transfer.tex`, "Truncation": "its complete Euler product induces a random divisor of average
logarithm at most `2 log(N^{α/16}) + 6`; Markov's inequality retains more than `0.4` of this
product." Over subsets `S ⊆ P` (a squarefree `d = ∏_{p∈S} p`, `log d = ∑_{p∈S} ℓ p`):

* `sum_powerset_weight_mul_log`: `∑_S W(S) ℓ(S) = (∏_P (1+h)) ∑_P ℓ h/(1+h)`;
* `markov_powerset`: `∑_{S : ℓ(S) ≤ λ} W(S) ≥ (∏_P(1+h)) (1 − (∑_P ℓ h/(1+h))/λ)`;
* `markov_selberg`: with `h = g/(1−g)`, `∏(1+h) = ∏(1−g)^{-1}` and `h/(1+h) = g`.
-/

namespace GoldbachBelowTwo.Distribution.WP57

/-- Exact first moment of the product measure on subsets. -/
theorem sum_powerset_weight_mul_log (P : Finset ℕ) (h ℓ : ℕ → ℝ) (hh : ∀ p ∈ P, 0 ≤ h p) :
    (∑ S ∈ P.powerset, (∏ p ∈ S, h p) = ∏ p ∈ P, (1 + h p)) ∧
    ∑ S ∈ P.powerset, (∏ p ∈ S, h p) * (∑ p ∈ S, ℓ p) =
      (∏ p ∈ P, (1 + h p)) * ∑ p ∈ P, ℓ p * (h p / (1 + h p)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ p ∈ s, 0 ≤ h p := fun p hp => hh p (Finset.mem_insert_of_mem hp)
    have ha0 : 0 ≤ h a := hh a (Finset.mem_insert_self a s)
    obtain ⟨ih1, ih2⟩ := ih hs
    have hnot : ∀ S ∈ s.powerset, a ∉ S := fun S hS haS =>
      ha (Finset.mem_powerset.mp hS haS)
    have e1 : ∑ S ∈ s.powerset, (∏ p ∈ insert a S, h p) =
        h a * ∑ S ∈ s.powerset, (∏ p ∈ S, h p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S hS => Finset.prod_insert (hnot S hS)
    have e2 : ∑ S ∈ s.powerset, (∏ p ∈ insert a S, h p) * (∑ p ∈ insert a S, ℓ p) =
        h a * (∑ S ∈ s.powerset, (∏ p ∈ S, h p) * (∑ p ∈ S, ℓ p)) +
          h a * ℓ a * ∑ S ∈ s.powerset, (∏ p ∈ S, h p) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.prod_insert (hnot S hS), Finset.sum_insert (hnot S hS)]
      ring
    have h1a : 0 < 1 + h a := by linarith
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_powerset_insert ha, e1, ih1, Finset.prod_insert ha]; ring
    · rw [Finset.sum_powerset_insert ha, e2, ih1, ih2, Finset.prod_insert ha,
        Finset.sum_insert ha]
      field_simp
      ring

/-- **Markov step.** -/
theorem markov_powerset (P : Finset ℕ) (h ℓ : ℕ → ℝ) (hh : ∀ p ∈ P, 0 ≤ h p)
    (hℓ : ∀ p ∈ P, 0 ≤ ℓ p) {lam : ℝ} (hlam : 0 < lam) :
    (∏ p ∈ P, (1 + h p)) * (1 - (∑ p ∈ P, ℓ p * (h p / (1 + h p))) / lam) ≤
      ∑ S ∈ P.powerset.filter (fun S => ∑ p ∈ S, ℓ p ≤ lam), ∏ p ∈ S, h p := by
  obtain ⟨h1, h2⟩ := sum_powerset_weight_mul_log P h ℓ hh
  have hW : ∀ S ∈ P.powerset, 0 ≤ ∏ p ∈ S, h p := fun S hS =>
    Finset.prod_nonneg fun p hp => hh p (Finset.mem_powerset.mp hS hp)
  have hL : ∀ S ∈ P.powerset, 0 ≤ ∑ p ∈ S, ℓ p := fun S hS =>
    Finset.sum_nonneg fun p hp => hℓ p (Finset.mem_powerset.mp hS hp)
  -- the complement mass is at most the first moment divided by `lam`
  have htail : ∑ S ∈ P.powerset.filter (fun S => ¬ ∑ p ∈ S, ℓ p ≤ lam), ∏ p ∈ S, h p ≤
      (∑ S ∈ P.powerset, (∏ p ∈ S, h p) * (∑ p ∈ S, ℓ p)) / lam := by
    rw [le_div_iff₀ hlam, Finset.sum_mul]
    calc ∑ S ∈ P.powerset.filter (fun S => ¬ ∑ p ∈ S, ℓ p ≤ lam), (∏ p ∈ S, h p) * lam
        ≤ ∑ S ∈ P.powerset.filter (fun S => ¬ ∑ p ∈ S, ℓ p ≤ lam),
            (∏ p ∈ S, h p) * (∑ p ∈ S, ℓ p) := by
          refine Finset.sum_le_sum fun S hS => ?_
          rw [Finset.mem_filter] at hS
          exact mul_le_mul_of_nonneg_left (not_le.mp hS.2).le (hW S hS.1)
      _ ≤ ∑ S ∈ P.powerset, (∏ p ∈ S, h p) * (∑ p ∈ S, ℓ p) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun S hS _ => mul_nonneg (hW S hS) (hL S hS)
  have hsplit := Finset.sum_filter_add_sum_filter_not P.powerset
    (fun S => ∑ p ∈ S, ℓ p ≤ lam) (fun S => ∏ p ∈ S, h p)
  rw [h1] at hsplit
  rw [h2] at htail
  have : (∏ p ∈ P, (1 + h p)) * (1 - (∑ p ∈ P, ℓ p * (h p / (1 + h p))) / lam) =
      (∏ p ∈ P, (1 + h p)) - (∏ p ∈ P, (1 + h p)) * (∑ p ∈ P, ℓ p * (h p / (1 + h p))) / lam := by
    ring
  rw [this]
  linarith

/-- **Markov step for Selberg's `h = g/(1−g)`.** For `0 ≤ g < 1` on `P`,
`∑_{S ⊆ P, ∑_S ℓ ≤ λ} ∏_S g/(1−g) ≥ ∏_P (1−g)^{-1} · (1 − ∑_P ℓ g / λ)`. -/
theorem markov_selberg (P : Finset ℕ) (g ℓ : ℕ → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    (hℓ : ∀ p ∈ P, 0 ≤ ℓ p) {lam : ℝ} (hlam : 0 < lam) :
    (∏ p ∈ P, (1 - g p)⁻¹) * (1 - (∑ p ∈ P, ℓ p * g p) / lam) ≤
      ∑ S ∈ P.powerset.filter (fun S => ∑ p ∈ S, ℓ p ≤ lam), ∏ p ∈ S, (g p / (1 - g p)) := by
  have hh : ∀ p ∈ P, 0 ≤ g p / (1 - g p) := fun p hp =>
    div_nonneg (hg p hp).1 (by linarith [(hg p hp).2])
  have key := markov_powerset P (fun p => g p / (1 - g p)) ℓ hh hℓ hlam
  have e1 : ∏ p ∈ P, (1 + g p / (1 - g p)) = ∏ p ∈ P, (1 - g p)⁻¹ :=
    Finset.prod_congr rfl fun p hp => by
      have : 1 - g p ≠ 0 := by linarith [(hg p hp).2]
      field_simp; ring
  have e2 : ∑ p ∈ P, ℓ p * (g p / (1 - g p) / (1 + g p / (1 - g p))) = ∑ p ∈ P, ℓ p * g p :=
    Finset.sum_congr rfl fun p hp => by
      have : 1 - g p ≠ 0 := by linarith [(hg p hp).2]
      congr 1; field_simp; ring
  rwa [e1, e2] at key

end GoldbachBelowTwo.Distribution.WP57
