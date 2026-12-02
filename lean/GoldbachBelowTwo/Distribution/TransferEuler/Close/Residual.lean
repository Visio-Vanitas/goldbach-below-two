import GoldbachBelowTwo.Distribution.TransferEuler.Close.Generic
import GoldbachBelowTwo.Distribution.TransferEuler.Deep

/-!
# `TransferEulerInputsPremise` from `MertensRSPremise` + a purely scalar residual

`ScalarSlack` collects the numeric conditions of `eulerMainTermInputs_of_small` on the
parameters `(w₀, ε₁, h)`; no sieve or Buchstab-function content remains in it.
-/

namespace GoldbachBelowTwo.Distribution.TransferEuler.Close

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.TransferEuler
  GoldbachBelowTwo.Distribution.TransferEuler.Inputs

/-- Scalar conditions on `(w₀, ε₁, h)` for one `(B, N, v)` (with `L = log N`,
`δ = log Q/(vL)`, `η = 1/(2(vL)²)`, `q = 1/(⌈N^v⌉-2)`). -/
def ScalarSlack (B N : ℕ) (v ε : ℝ) (w₀ : ℕ) (ε₁ h : ℝ) : Prop :=
  (286 : ℝ) ≤ (N : ℝ) ^ v ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / 1000 ∧
  (286 : ℝ) ≤ w₀ ∧ mertensK w₀ ≤ 1 + ε₁ ∧
  Real.log (∏ p ∈ siftQ B N ((N : ℝ) ^ v) w₀, (p : ℝ)) / (v * Real.log N) ≤ 1 ∧
  1 / (2 * (v * Real.log N) ^ 2) ≤ 1 / 2 ∧
  1 / ((⌈(N : ℝ) ^ v⌉₊ : ℝ) - 2) ≤ 1 / 2 ∧
  0 ≤ h ∧ 1 / (2 * (v * Real.log N) ^ 2) + h ≤ 1 ∧
  Real.exp (Real.log ((B * N : ℕ) : ℝ) / (((N : ℝ) ^ v - 2) * (v * Real.log N))) ≤ 1 + h ∧
  2 * Real.exp (-Real.eulerMascheroniConstant) / v *
      (4 * (1 / (2 * (v * Real.log N) ^ 2) + 1 / ((⌈(N : ℝ) ^ v⌉₊ : ℝ) - 2)) +
        3 * (4 * (Real.log (∏ p ∈ siftQ B N ((N : ℝ) ^ v) w₀, (p : ℝ)) / (v * Real.log N)) +
          25000 * ε₁)) ≤ ε ∧
  2 * Real.exp (-Real.eulerMascheroniConstant) / v *
      (2 * (1 / (2 * (v * Real.log N) ^ 2) + h) +
        (4 * (Real.log (∏ p ∈ siftQ B N ((N : ℝ) ^ v) w₀, (p : ℝ)) / (v * Real.log N)) +
          25000 * ε₁)) ≤ ε

/-- Residual scalar premise for `TransferEulerInputsPremise N₀ vmin ε`. -/
def ScalarSlackPremise (N₀ : ℕ) (vmin ε : ℝ) : Prop :=
  ∀ (N B : ℕ) (v : ℝ), Even N → N₀ ≤ N → Odd B → B ≤ N → vmin ≤ v → v ≤ 1 →
    ∃ (w₀ : ℕ) (ε₁ h : ℝ), ScalarSlack B N v ε w₀ ε₁ h

theorem transferEulerInputsPremise_of_mertens (hM : MertensRSPremise) {N₀ : ℕ} {vmin ε : ℝ}
    (hN₀ : 1 ≤ N₀) (hvmin : 0 < vmin) (hS : ScalarSlackPremise N₀ vmin ε) :
    TransferEulerInputsPremise N₀ vmin ε := by
  intro N B v ℓ hN hNN₀ hB _ hBN _ hv hv1 hvℓ _
  obtain ⟨w₀, ε₁, h, hz, hε₁, hε₁', hw₀, hK, hδ1, hη, hq, hh0, hηh, hH, hsm, hsm'⟩ :=
    hS N B v hN hNN₀ hB hBN hv hv1
  have h2 : 2 ∣ B * N := Dvd.dvd.mul_left (even_iff_two_dvd.mp hN) B
  have hB0 : B ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hB)
  have hN2 : 2 ≤ N := by obtain ⟨k, hk⟩ := hN; omega
  have h0 : B * N ≠ 0 := mul_ne_zero hB0 (by omega)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  exact eulerMainTermInputs_of_small hM h2 h0 hN1 (by linarith) hvℓ w₀ ε₁ h hz hε₁ hε₁' hw₀
    hK hδ1 hη hq hh0 hηh hH hsm hsm'

/-- **Deep column**: `TransferEulerDeepInputsPremise` from `MertensRSPremise` and the scalar
residual at `N₀ = E_7(14000)`, `vmin = 10^{-320}`, `ε = 10^{-9000}`. -/
theorem transferEulerDeepInputsPremise_of_mertens_scalar (hM : MertensRSPremise)
    (hS : ScalarSlackPremise (E 7 14000) (1 / 10 ^ 320) (1 / 10 ^ 9000)) :
    TransferEulerDeepInputsPremise := by
  exact transferEulerInputsPremise_of_mertens hM (one_le_E 7 14000 (by norm_num)) (by positivity) hS

end GoldbachBelowTwo.Distribution.TransferEuler.Close
