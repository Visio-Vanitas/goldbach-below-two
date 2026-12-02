import GoldbachBelowTwo.Distribution.TransferEuler.SiftSplit
import GoldbachBelowTwo.Distribution.TransferEuler.Totient

/-!
# Lemma `transfer-euler` reduced to its analytic inputs

`transferEuler_of_inputs` proves `TransferEulerStatement N₀ vmin ε` from
`TransferEulerInputsPremise N₀ vmin ε`, which asks, for every admissible `(N, B, v, ℓ)`, only
for the *analytic* data of the linear sieve (no sieve combinatorics):

* a presieve cut `w₀`, a Rosser–Iwaniec level `D > 1` with `z = N^v ≤ D` and
  `(∏_{p<w₀, p∤BN} p) · D ≤ N^ℓ`;
* the all-levels Mertens condition `V(w)/V(z₁) ≤ (1+ε₁) log z₁/log w` for `g(p) = 1/(p-1)` on
  the sifting primes `≥ w₀` (`0 < ε₁ ≤ 1/1000`) — Mertens' product with explicit error
  (Rosser–Schoenfeld 1962, Thm 7, (3.29)–(3.30));
* two scalar inequalities comparing `V(z) = ∏_{p<z, p∤BN}(1 - 1/(p-1))` times
  `F(s') + 25000ε₁` / `f(s') − 25000ε₁` (`s' = log D/log z`) with the target
  `C_{BN}/L · (2e^{-γ}/v · F,f(ℓ/v) ± ε)` (Mertens + the twin-prime tail of `C₂` + continuity of
  `F, f`); for the lower clause either `z² ≤ D` or the target is `≤ 0` (then `λ⁻ = 0`).

Everything else — the weights, `|λ| ≤ 1`, support, coprimality, the pointwise sieve
inequalities, the identity `∑ λ_d/φ(d) = V(Q) · W±(P')`, and the bounds `W⁺ ≤ V(F + 25000ε₁)`,
`W⁻ ≥ V(f − 25000ε₁)` (BJS Theorem 6 main terms with the proved Buchstab series) — is proved.
-/

open Finset

namespace GoldbachBelowTwo.Distribution.TransferEuler

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Sieve
  GoldbachBelowTwo.Sieve.Linear

noncomputable section

/-- The sieve density `g(p) = 1/(p-1)` (so that `g(d) = 1/φ(d)` on squarefree `d`). -/
def gT (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

/-- Analytic inputs of Lemma `transfer-euler` for one `(N, B, v, ℓ)`. -/
def EulerMainTermInputs (B N : ℕ) (v ℓ ε : ℝ) : Prop :=
  ∃ (w₀ : ℕ) (D ε₁ : ℝ),
    1 < (N : ℝ) ^ v ∧ 1 < D ∧ (N : ℝ) ^ v ≤ D ∧
    (∏ p ∈ siftQ B N ((N : ℝ) ^ v) w₀, (p : ℝ)) * D ≤ (N : ℝ) ^ ℓ ∧
    0 < ε₁ ∧ ε₁ ≤ 1 / 1000 ∧
    AllLevelsMertensCond gT (siftR B N ((N : ℝ) ^ v) w₀) (1 + ε₁) ∧
    sieveV gT (siftP B N ((N : ℝ) ^ v)) *
        (Flin (Real.log D / Real.log ((N : ℝ) ^ v)) + 25000 * ε₁) ≤
      CN (B * N) / Real.log N *
        (2 * Real.exp (-Real.eulerMascheroniConstant) / v * Flin (ℓ / v) + ε) ∧
    (((N : ℝ) ^ v) ^ 2 ≤ D ∧
        CN (B * N) / Real.log N *
            (2 * Real.exp (-Real.eulerMascheroniConstant) / v * flin (ℓ / v) - ε) ≤
          sieveV gT (siftP B N ((N : ℝ) ^ v)) *
            (flin (Real.log D / Real.log ((N : ℝ) ^ v)) - 25000 * ε₁) ∨
      CN (B * N) / Real.log N *
          (2 * Real.exp (-Real.eulerMascheroniConstant) / v * flin (ℓ / v) - ε) ≤ 0)

/-- Residual premise: the analytic inputs for every admissible `(N, B, v, ℓ)`. -/
def TransferEulerInputsPremise (N₀ : ℕ) (vmin ε : ℝ) : Prop :=
  ∀ (N B : ℕ) (v ℓ : ℝ), Even N → N₀ ≤ N → Odd B → Squarefree B → B ≤ N → B.Coprime N →
    vmin ≤ v → v ≤ 1 → 2 * v ≤ ℓ → ℓ ≤ 1 → EulerMainTermInputs B N v ℓ ε

theorem gT_unit {p : ℕ} (hp : p.Prime) : 0 ≤ gT p ∧ gT p ≤ 1 := by
  unfold gT
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  refine ⟨by apply div_nonneg <;> linarith, ?_⟩
  rw [div_le_one (by linarith)]; linarith

theorem density_eq_sum (N : ℕ) (lam : ℕ → ℝ) :
    density N lam = ∑ d ∈ Finset.range N, lam d * (1 / ((Nat.totient d : ℕ) : ℝ)) := by
  unfold density
  exact Finset.sum_congr rfl fun d _ => by rw [mul_one_div]

theorem gT_mult (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime) :
    (fun d : ℕ => 1 / ((Nat.totient d : ℕ) : ℝ)) (∏ p ∈ R, p) = ∏ p ∈ R, gT p :=
  inv_totient_prod R hR

/-- **Lemma `transfer-euler` from its analytic inputs.** -/
theorem transferEuler_of_inputs {N₀ : ℕ} {vmin ε : ℝ} (hN₀ : 1 ≤ N₀)
    (hin : TransferEulerInputsPremise N₀ vmin ε) : TransferEulerStatement N₀ vmin ε := by
  intro N B v ℓ hN hNN₀ hB hBs hBN hcop hv hv1 hvℓ hℓ1
  obtain ⟨w₀, D, ε₁, hz1, hD, hzD, hQD, hε₁0, hε₁, hCond, hUp, hLo⟩ :=
    hin N B v ℓ hN hNN₀ hB hBs hBN hcop hv hv1 hvℓ hℓ1
  set z := (N : ℝ) ^ v with hzdef
  have h := primeSplit_sift B N z w₀
  have hw := eulerWeights_riLam (B := B) (N := N) (v := v) (ℓ := ℓ) w₀ hD hzD hQD
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans hN₀ hNN₀
  have hNℓ : (N : ℝ) ^ ℓ ≤ N := by
    calc (N : ℝ) ^ ℓ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hℓ1
      _ = N := Real.rpow_one _
  have hQpos : ∀ p ∈ siftQ B N z w₀, 1 ≤ p := fun p hp => (h.primeQ p hp).one_lt.le
  have hPz : ∀ p ∈ siftR B N z w₀, (p : ℝ) < z := fun p hp =>
    (mem_siftP.mp (Finset.mem_filter.mp hp).1).2.1
  have hg : ∀ p ∈ siftR B N z w₀, 0 ≤ gT p ∧ gT p ≤ 1 := fun p hp => gT_unit (h.primeP p hp)
  have hgQ : ∀ p ∈ siftQ B N z w₀, gT p ≤ 1 := fun p hp => (gT_unit (h.primeQ p hp)).2
  have hV : sieveV gT (siftQ B N z w₀ ∪ siftR B N z w₀) = sieveV gT (siftP B N z) := by
    rw [siftQ_union]
  have hXP : ∀ S ⊆ siftQ B N z w₀, ∀ T ⊆ siftR B N z w₀, DPlus D T → ∏ p ∈ S ∪ T, p < N := by
    intro S hS T hT hΦ
    have hST : Disjoint S T := Finset.disjoint_of_subset_left hS
      (Finset.disjoint_of_subset_right hT h.disj)
    have := lt_of_lt_of_le (lt_of_lt_of_le (riLam_upper_prod_lt D hD hS hQpos hST hΦ) hQD) hNℓ
    exact_mod_cast this
  have hupper := linear_sieve_upper h gT (fun d : ℕ => 1 / ((Nat.totient d : ℕ) : ℝ)) N hz1 hzD
    hε₁0 hε₁ hPz hg hgQ hCond hXP gT_mult
  rw [hV] at hupper
  have hdensP : density N (riLam (siftQ B N z w₀) (siftR B N z w₀) (DPlus D)) ≤
      CN (B * N) / Real.log N *
        (2 * Real.exp (-Real.eulerMascheroniConstant) / v * Flin (ℓ / v) + ε) := by
    rw [density_eq_sum]
    exact le_trans hupper hUp
  rcases hLo with ⟨hz2, hLo⟩ | hLo
  · refine ⟨_, _, hw, hdensP, ?_⟩
    have hXM : ∀ S ⊆ siftQ B N z w₀, ∀ T ⊆ siftR B N z w₀, DMinus D T →
        ∏ p ∈ S ∪ T, p < N := by
      intro S hS T hT hΦ
      have hST : Disjoint S T := Finset.disjoint_of_subset_left hS
        (Finset.disjoint_of_subset_right hT h.disj)
      have hPD : ∀ p ∈ siftR B N z w₀, (p : ℝ) < D := fun p hp => lt_of_lt_of_le (hPz p hp) hzD
      have := lt_of_lt_of_le
        (lt_of_lt_of_le (riLam_lower_prod_lt D hD hS hQpos hST hT hPD hΦ) hQD) hNℓ
      exact_mod_cast this
    have hlower := linear_sieve_lower h gT (fun d : ℕ => 1 / ((Nat.totient d : ℕ) : ℝ)) N hz1
      hz2 hε₁0 hε₁ hPz hg hgQ hCond hXM gT_mult
    rw [hV] at hlower
    rw [density_eq_sum]
    exact le_trans hLo hlower
  · refine ⟨riLam (siftQ B N z w₀) (siftR B N z w₀) (DPlus D), fun _ => 0, ?_, hdensP, ?_⟩
    · refine ⟨fun d => ⟨(hw.bound d).1, by simp⟩, fun d hd => ?_, hw.upper, fun n _ => ?_⟩
      · rcases hd with hd | hd
        · exact hw.support d (Or.inl hd)
        · exact absurd rfl hd
      · unfold divSum siftedInd
        simp only [Finset.sum_const_zero]
        split_ifs <;> norm_num
    · unfold density
      simp only [zero_div, Finset.sum_const_zero]
      exact hLo

end

end GoldbachBelowTwo.Distribution.TransferEuler
