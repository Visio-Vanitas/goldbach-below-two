import GoldbachBelowTwo.Lower170.Decomp.RowSetup
import GoldbachBelowTwo.Distribution.TransferEuler.Inputs.MertensCondR

/-!
# Wire (2): the Mertens condition for the sifting primes `siftPrimes N` (cut at `w₀`)

`siftPrimes N = siftP 1 N (zRough N)` (`siftPrimes_eq_siftP`), so its part `≥ w₀` is
`siftR 1 N (zRough N) w₀`, and `allLevelsMertensCond_siftR` (from `MertensRSPremise`) gives
`AllLevelsMertensCond gShift (siftHigh N w₀) (mertensK w₀)` for `286 ≤ w₀`.
For `w₀ = 2^50`, `mertensK w₀ ≤ 1 + 1/1000`.

**Remark (why the cut is needed).** On all of `siftPrimes N` the condition with constant
`1 + ε`, `ε ≤ 1/1000`, is false in general: at `w = 3` (no prime of `siftPrimes N` below `3`,
`N` even) it reads `1 ≤ (1+ε)·log z/log 3·V(z)`, while for `N = 2^k`, `V(z) log z → 2C₂e^{-γ}
≈ 0.741`, so `(1+ε)·0.741/1.0986 < 1`. Hence the small primes `< w₀` must be presieved
(`Wire/PresieveRow.lean`).
-/

namespace GoldbachBelowTwo.Lower170.Wire

open GoldbachBelowTwo SignedWeight Finset GoldbachBelowTwo.Sieve GoldbachBelowTwo.Lower170
  GoldbachBelowTwo.Lower170.Decomp GoldbachBelowTwo.Distribution.TransferEuler
  GoldbachBelowTwo.Distribution.TransferEuler.Inputs

/-- The sifting primes `≥ w₀`. -/
noncomputable def siftHigh (N w₀ : ℕ) : Finset ℕ := (siftPrimes N).filter (fun p => ¬ p < w₀)

/-- The sifting primes `< w₀` (presieved). -/
noncomputable def siftLow (N w₀ : ℕ) : Finset ℕ := (siftPrimes N).filter (fun p => p < w₀)

theorem gShift_eq_gT : gShift = gT := rfl

theorem zRough_le {N : ℕ} (hN : 1 ≤ N) : zRough N ≤ N := by
  unfold zRough
  exact Real.rpow_le_self_of_one_le (by exact_mod_cast hN) (by norm_num)

theorem siftPrimes_eq_siftP {N : ℕ} (hN : 1 < N) : siftPrimes N = siftP 1 N (zRough N) := by
  ext q
  rw [mem_siftP, one_mul]
  constructor
  · intro hq
    obtain ⟨-, hqP, hqN, -⟩ := Finset.mem_filter.1 hq
    exact ⟨hqP, siftPrimes_lt_zRough hN hq, hqN⟩
  · rintro ⟨hqP, hqz, hqN⟩
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hqP.pos
    have hqlt : (q : ℝ) < N := lt_of_lt_of_le hqz (zRough_le hN.le)
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by exact_mod_cast hqlt), hqP, hqN, ?_⟩
    rw [roughExp_cast]
    unfold logRatio
    have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    rw [div_lt_iff₀ hlN]
    have := Real.log_lt_log hq0 hqz
    unfold zRough at this
    rwa [Real.log_rpow hN0] at this

theorem siftHigh_eq_siftR {N : ℕ} (hN : 1 < N) (w₀ : ℕ) :
    siftHigh N w₀ = siftR 1 N (zRough N) w₀ := by
  unfold siftHigh siftR; rw [siftPrimes_eq_siftP hN]

/-- **Wire (2a)**: the Mertens condition on `siftHigh N w₀` with constant `mertensK w₀`. -/
theorem mertens_siftHigh (hM : MertensRSPremise) {N : ℕ} (hN : InRange N) {w₀ : ℕ}
    (hw₀ : (286 : ℝ) ≤ w₀) : AllLevelsMertensCond gShift (siftHigh N w₀) (mertensK w₀) := by
  have hN1 : 1 < N := lt_of_lt_of_le (by norm_num) (le_trans E7_ge hN.2)
  rw [siftHigh_eq_siftR hN1, gShift_eq_gT]
  exact allLevelsMertensCond_siftR hM (by rw [one_mul]; exact even_iff_two_dvd.1 hN.1) _ hw₀

theorem mertens_mono {g : ℕ → ℝ} {P : Finset ℕ} {K₁ K₂ : ℝ} (hg : ∀ p ∈ P, g p ≤ 1)
    (hK : K₁ ≤ K₂) (h : AllLevelsMertensCond g P K₁) : AllLevelsMertensCond g P K₂ :=
  (allLevelsMertensCond_iff_from_one g P K₂).2
    (AllLevelsMertensCondFrom.mono_K hg hK ((allLevelsMertensCond_iff_from_one g P K₁).1 h))

/-- The cut `w₀ = 2^50`. -/
def w₀ : ℕ := 2 ^ 50

theorem mertensK_w₀_le : mertensK w₀ ≤ 1 + 1 / 1000 := by
  unfold mertensK w₀
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  have hL : (34 : ℝ) ≤ Real.log ((2 : ℝ) ^ 50) := by
    rw [Real.log_pow]; have := Real.log_two_gt_d9; norm_num; linarith
  set L := Real.log ((2 : ℝ) ^ 50)
  have hL2 : (1156 : ℝ) ≤ L ^ 2 := by nlinarith
  set η := 1 / (2 * L ^ 2) with hη
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2312 := by
    rw [hη]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  set q := 1 - 1 / ((2 : ℝ) ^ 50 - 2) with hq
  have hq1 : (999999 / 1000000 : ℝ) ≤ q := by
    rw [hq]; have : 1 / ((2 : ℝ) ^ 50 - 2) ≤ 1 / 10 ^ 6 :=
      one_div_le_one_div_of_le (by norm_num) (by norm_num)
    norm_num at this ⊢
  have hqle : q ≤ 1 := by
    rw [hq]; have : 0 ≤ 1 / ((2 : ℝ) ^ 50 - 2) := by norm_num
    linarith
  clear_value q η L
  have hden : 0 < q * (1 - η) := mul_pos (by linarith) (by linarith)
  rw [div_le_iff₀ hden]
  nlinarith [mul_le_mul_of_nonneg_left hη1 (by linarith : (0 : ℝ) ≤ q)]

/-- **Wire (2)**: `AllLevelsMertensCond gShift (siftHigh N (2^50)) (1 + 1/1000)` on the range,
from `MertensRSPremise`. -/
theorem mertens_siftHigh_w₀ (hM : MertensRSPremise) {N : ℕ} (hN : InRange N) :
    AllLevelsMertensCond gShift (siftHigh N w₀) (1 + 1 / 1000) := by
  refine mertens_mono (fun p hp => ?_) mertensK_w₀_le
    (mertens_siftHigh hM hN (by unfold w₀; norm_num))
  have := (siftPrimes_local hN.1 (Finset.mem_filter.1 hp).1).2.2
  linarith

end GoldbachBelowTwo.Lower170.Wire
