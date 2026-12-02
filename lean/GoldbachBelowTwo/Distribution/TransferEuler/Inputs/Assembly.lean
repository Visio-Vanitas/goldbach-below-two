import GoldbachBelowTwo.Distribution.TransferEuler.Inputs.MainTermComparison
import GoldbachBelowTwo.Distribution.TransferEuler.Inputs.MertensCondR

/-!
# `EulerMainTermInputs` from `MertensRSPremise` plus explicit numeric slack

All analytic content of conditions (3)–(5) is discharged from `MertensRSPremise`
(condition (3) via `allLevelsMertensCond_siftR`, (4)/(5) via `upper_comparison` /
`lower_comparison` and `hiFactor_le_exp`). What remains are the parameter choices
`(w₀, D, ε₁)` and purely numeric inequalities (`hK`, `hup`, `hlo`), with `s = log D / log z`,
`t = ℓ / v`, `z = N^v`.
-/

open Finset

namespace GoldbachBelowTwo.Distribution.TransferEuler.Inputs

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.TransferEuler
  GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear

theorem allLevelsMertensCond_mono {g : ℕ → ℝ} {P : Finset ℕ} {K K' : ℝ}
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1) (h : AllLevelsMertensCond g P K) (hKK : K ≤ K') :
    AllLevelsMertensCond g P K' := by
  intro w z₁ hw hwz
  have h1 := h hw hwz
  have hlw : 0 < Real.log w := Real.log_pos hw
  have hr : 0 ≤ Real.log z₁ / Real.log w :=
    div_nonneg (Real.log_nonneg (by linarith)) hlw.le
  have hV : 0 ≤ sieveV g (P.filter (fun p : ℕ => (p : ℝ) < z₁)) :=
    Finset.prod_nonneg fun p hp => by
      have := hg p (mem_filter.mp hp).1; linarith
  calc _ ≤ _ := h1
    _ ≤ _ := by gcongr

theorem eulerMainTermInputs_of_mertens (hM : MertensRSPremise) {B N : ℕ} {v ℓ ε : ℝ}
    (h2 : 2 ∣ B * N) (h0 : B * N ≠ 0) (w₀ : ℕ) (D ε₁ : ℝ)
    (hz : (286 : ℝ) ≤ (N : ℝ) ^ v) (hD : (N : ℝ) ^ v ≤ D)
    (hQD : (∏ p ∈ siftQ B N ((N : ℝ) ^ v) w₀, (p : ℝ)) * D ≤ (N : ℝ) ^ ℓ)
    (hε₁ : 0 < ε₁) (hε₁' : ε₁ ≤ 1 / 1000) (hw₀ : (286 : ℝ) ≤ w₀)
    (hK : mertensK w₀ ≤ 1 + ε₁)
    (hs : 2 ≤ Real.log D / Real.log ((N : ℝ) ^ v))
    (hst : Real.log D / Real.log ((N : ℝ) ^ v) ≤ ℓ / v)
    (hup : CN (B * N) * (2 * Real.exp (-Real.eulerMascheroniConstant) /
        Real.log ((N : ℝ) ^ v) * (1 + 1 / (2 * Real.log ((N : ℝ) ^ v) ^ 2))) /
        (1 - 1 / ((⌈(N : ℝ) ^ v⌉₊ : ℝ) - 2)) *
        (Flin (ℓ / v) + (ℓ / v - Real.log D / Real.log ((N : ℝ) ^ v)) *
          Flin (Real.log D / Real.log ((N : ℝ) ^ v)) / (Real.log D / Real.log ((N : ℝ) ^ v)) +
          25000 * ε₁) ≤
      CN (B * N) / Real.log N *
        (2 * Real.exp (-Real.eulerMascheroniConstant) / v * Flin (ℓ / v) + ε))
    (hlo : (((N : ℝ) ^ v) ^ 2 ≤ D ∧
        0 ≤ flin (ℓ / v) - (ℓ / v - Real.log D / Real.log ((N : ℝ) ^ v)) *
          Flin (Real.log D / Real.log ((N : ℝ) ^ v) - 1) /
            (Real.log D / Real.log ((N : ℝ) ^ v)) - 25000 * ε₁ ∧
        CN (B * N) / Real.log N *
            (2 * Real.exp (-Real.eulerMascheroniConstant) / v * flin (ℓ / v) - ε) ≤
          CN (B * N) * (2 * Real.exp (-Real.eulerMascheroniConstant) /
            Real.log ((N : ℝ) ^ v) * (1 - 1 / (2 * Real.log ((N : ℝ) ^ v) ^ 2))) /
            Real.exp (Real.log ((B * N : ℕ) : ℝ) /
              (((N : ℝ) ^ v - 2) * Real.log ((N : ℝ) ^ v))) *
            (flin (ℓ / v) - (ℓ / v - Real.log D / Real.log ((N : ℝ) ^ v)) *
              Flin (Real.log D / Real.log ((N : ℝ) ^ v) - 1) /
                (Real.log D / Real.log ((N : ℝ) ^ v)) - 25000 * ε₁)) ∨
      CN (B * N) / Real.log N *
          (2 * Real.exp (-Real.eulerMascheroniConstant) / v * flin (ℓ / v) - ε) ≤ 0) :
    EulerMainTermInputs B N v ℓ ε := by
  refine ⟨w₀, D, ε₁, by linarith, by linarith, hD, hQD, hε₁, hε₁', ?_, ?_, ?_⟩
  · refine allLevelsMertensCond_mono (fun p hp => gT_unit
      (mem_siftP.mp (mem_filter.mp hp).1).1) (allLevelsMertensCond_siftR hM h2 _ hw₀) hK
  · exact upper_comparison hM h2 h0 hz hs hst hε₁.le hup
  · rcases hlo with ⟨hD2, hpos, hX⟩ | hX
    · refine Or.inl ⟨hD2, ?_⟩
      exact lower_comparison hM h2 h0 hz hs hst (hiFactor_le_exp h0 (by linarith)) hpos hX
    · exact Or.inr hX

end GoldbachBelowTwo.Distribution.TransferEuler.Inputs
