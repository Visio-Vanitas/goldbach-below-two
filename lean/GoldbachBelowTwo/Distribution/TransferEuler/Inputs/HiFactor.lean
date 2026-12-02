import GoldbachBelowTwo.Distribution.TransferEuler.Inputs.VBounds

/-!
# The large-prime correction `hiFactor` is close to `1`

For `z > 2` and `BN ≠ 0`:
`1 ≤ hiFactor B N z ≤ exp (log (BN) / ((z - 2) · log z))`.
-/

open Finset

namespace GoldbachBelowTwo.Distribution.TransferEuler.Inputs

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.TransferEuler

theorem hiFactor_le_exp {B N : ℕ} (h0 : B * N ≠ 0) {z : ℝ} (hz : 2 < z) :
    hiFactor B N z ≤ Real.exp (Real.log ((B * N : ℕ) : ℝ) / ((z - 2) * Real.log z)) := by
  set S := ((B * N).primeFactors.filter (fun ℓ => 2 < ℓ)).filter
    (fun ℓ : ℕ => ¬ (ℓ : ℝ) < z) with hS
  have hmem : ∀ ℓ ∈ S, z ≤ (ℓ : ℝ) ∧ 2 < ℓ := fun ℓ hℓ =>
    ⟨not_lt.mp (mem_filter.mp hℓ).2, (mem_filter.mp (mem_filter.mp hℓ).1).2⟩
  have hz2 : 0 < z - 2 := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
  -- each factor ≤ 1 + 1/(z-2)
  have hfac : hiFactor B N z ≤ (1 + 1 / (z - 2)) ^ S.card := by
    unfold hiFactor
    rw [← hS, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun ℓ hℓ => ?_) (fun ℓ hℓ => ?_)
    · have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast (hmem ℓ hℓ).2
      apply div_nonneg <;> linarith
    · obtain ⟨hzl, h2l⟩ := hmem ℓ hℓ
      have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast h2l
      have e : ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) = 1 + 1 / ((ℓ : ℝ) - 2) := by
        have hne : (ℓ : ℝ) - 2 ≠ 0 := by linarith
        rw [one_add_div hne]; ring
      rw [e]
      have : 1 / ((ℓ : ℝ) - 2) ≤ 1 / (z - 2) :=
        one_div_le_one_div_of_le hz2 (by linarith)
      linarith
  -- (1 + x)^k ≤ exp (k x)
  have hexp : (1 + 1 / (z - 2)) ^ S.card ≤ Real.exp (S.card * (1 / (z - 2))) := by
    rw [Real.exp_nat_mul]  -- exp (n * x) = exp x ^ n
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (z - 2))]) _
  -- k log z ≤ log (BN)
  have hcard : (S.card : ℝ) * Real.log z ≤ Real.log ((B * N : ℕ) : ℝ) := by
    have hdvd : ∏ ℓ ∈ S, ℓ ∣ B * N :=
      (Finset.prod_dvd_prod_of_subset S (B * N).primeFactors id
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))).trans
        (Nat.prod_primeFactors_dvd (B * N))
    have hle : (∏ ℓ ∈ S, ℓ : ℕ) ≤ B * N := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd
    have hzpow : z ^ S.card ≤ ((B * N : ℕ) : ℝ) := by
      calc z ^ S.card = ∏ _ℓ ∈ S, z := (Finset.prod_const _).symm
        _ ≤ ∏ ℓ ∈ S, (ℓ : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun ℓ hℓ => (hmem ℓ hℓ).1)
        _ = ((∏ ℓ ∈ S, ℓ : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ _ := by exact_mod_cast hle
    have := Real.log_le_log (by positivity) hzpow
    rwa [Real.log_pow] at this
  calc hiFactor B N z ≤ _ := hfac
    _ ≤ _ := hexp
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      rw [div_mul_eq_div_div, le_div_iff₀ hlogz]
      calc (S.card : ℝ) * (1 / (z - 2)) * Real.log z = (S.card * Real.log z) / (z - 2) := by
            ring
        _ ≤ Real.log ((B * N : ℕ) : ℝ) / (z - 2) := by gcongr

end GoldbachBelowTwo.Distribution.TransferEuler.Inputs
