import GoldbachBelowTwo.Distribution.TransferEuler.Inputs.VBounds

/-!
# `V(N^v)` against `C_{BN}/log N · 2e^{-γ}/v`, from a cited Mertens premise

`MertensRSPremise` is Mertens' third theorem with the explicit error of Rosser–Schoenfeld
(1962, (3.29)–(3.30)), stated for the product over primes `p < z` (equivalent for real
`z ≥ 286` by taking `x ↑ z` in the `p ≤ x` form). It is a narrow cited premise, not proved here.
-/

open Finset

namespace GoldbachBelowTwo.Distribution.TransferEuler.Inputs

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.TransferEuler
  GoldbachBelowTwo.Sieve

/-- `M(z) = ∏_{p < z} (1 - 1/p)`. -/
noncomputable def mertensProd (z : ℝ) : ℝ :=
  ∏ p ∈ (Finset.range ⌈z⌉₊).filter Nat.Prime, (1 - 1 / (p : ℝ))

/-- **Cited premise** (Rosser–Schoenfeld 1962, (3.29)–(3.30)): for `z ≥ 286`,
`e^{-γ}/log z · (1 - 1/(2 log² z)) ≤ M(z) ≤ e^{-γ}/log z · (1 + 1/(2 log² z))`. -/
def MertensRSPremise : Prop :=
  ∀ z : ℝ, 286 ≤ z →
    Real.exp (-Real.eulerMascheroniConstant) / Real.log z * (1 - 1 / (2 * Real.log z ^ 2)) ≤
        mertensProd z ∧
      mertensProd z ≤
        Real.exp (-Real.eulerMascheroniConstant) / Real.log z * (1 + 1 / (2 * Real.log z ^ 2))

theorem primes_below_eq_insert {z : ℝ} (hz : 2 < z) :
    (Finset.range ⌈z⌉₊).filter Nat.Prime = insert 2 (oddPrimesBelow z) := by
  ext p
  unfold oddPrimesBelow
  simp only [mem_filter, mem_insert, mem_range]
  have h2 : 2 < ⌈z⌉₊ := Nat.lt_ceil.mpr (by exact_mod_cast hz)
  constructor
  · rintro ⟨hpz, hp⟩
    rcases lt_or_eq_of_le hp.two_le with h | h
    · exact Or.inr ⟨hpz, hp, h⟩
    · exact Or.inl h.symm
  · rintro (rfl | ⟨hpz, hp, _⟩)
    · exact ⟨h2, Nat.prime_two⟩
    · exact ⟨hpz, hp⟩

theorem oddProd_eq_two_mul {z : ℝ} (hz : 2 < z) :
    ∏ p ∈ oddPrimesBelow z, (1 - 1 / (p : ℝ)) = 2 * mertensProd z := by
  unfold mertensProd
  rw [primes_below_eq_insert hz, Finset.prod_insert]
  · push_cast; ring
  · unfold oddPrimesBelow; simp

/-- Upper comparison: `V(z)(1 - 1/(⌈z⌉-2)) ≤ C_{BN} · 2e^{-γ}/log z · (1 + 1/(2 log² z))`. -/
theorem sieveV_upper_mertens (hM : MertensRSPremise) {B N : ℕ} (h2 : 2 ∣ B * N)
    (h0 : B * N ≠ 0) {z : ℝ} (hz : 286 ≤ z) :
    sieveV gT (siftP B N z) * (1 - 1 / ((⌈z⌉₊ : ℝ) - 2)) ≤
      CN (B * N) * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
        (1 + 1 / (2 * Real.log z ^ 2))) := by
  have hK : 3 ≤ ⌈z⌉₊ := by
    have : (3 : ℝ) < z := by linarith
    exact (Nat.lt_ceil.mpr (by exact_mod_cast this)).le
  have h := sieveV_mul_le h2 h0 hK
  rw [oddProd_eq_two_mul (by linarith)] at h
  have hu := (hM z hz).2
  have hC := CN_pos (B * N)
  calc _ ≤ _ := h
    _ ≤ CN (B * N) * (2 * (Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
          (1 + 1 / (2 * Real.log z ^ 2)))) := by gcongr
    _ = _ := by ring

/-- Lower comparison: `C_{BN} · 2e^{-γ}/log z · (1 - 1/(2 log² z)) ≤ V(z) · hiFactor`. -/
theorem sieveV_lower_mertens (hM : MertensRSPremise) {B N : ℕ} (h2 : 2 ∣ B * N)
    (h0 : B * N ≠ 0) {z : ℝ} (hz : 286 ≤ z) :
    CN (B * N) * (2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
        (1 - 1 / (2 * Real.log z ^ 2))) ≤
      sieveV gT (siftP B N z) * hiFactor B N z := by
  have h := le_sieveV_mul h2 h0 z
  rw [oddProd_eq_two_mul (by linarith)] at h
  have hl := (hM z hz).1
  have hC := CN_pos (B * N)
  calc _ = CN (B * N) * (2 * (Real.exp (-Real.eulerMascheroniConstant) / Real.log z *
          (1 - 1 / (2 * Real.log z ^ 2)))) := by ring
    _ ≤ CN (B * N) * (2 * mertensProd z) := by gcongr
    _ ≤ _ := h

/-- `log (N^v) = v log N`, so `2e^{-γ}/log(N^v) = (1/log N)(2e^{-γ}/v)`. -/
theorem two_exp_div_log_rpow {N : ℕ} (hN : 0 < N) (v : ℝ) :
    2 * Real.exp (-Real.eulerMascheroniConstant) / Real.log ((N : ℝ) ^ v) =
      1 / Real.log N * (2 * Real.exp (-Real.eulerMascheroniConstant) / v) := by
  rw [Real.log_rpow (by exact_mod_cast hN)]
  rw [div_mul_div_comm, one_mul, mul_comm v]

end GoldbachBelowTwo.Distribution.TransferEuler.Inputs
