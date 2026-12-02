import GoldbachBelowTwo.Distribution.TransferEuler.Inputs.MertensInterval
import GoldbachBelowTwo.Sieve.Linear.LinearSieveInduction.MertensCond

/-!
# Condition (3): `AllLevelsMertensCond gT (siftR B N z w₀) K` from `MertensRSPremise`

For `286 ≤ w₀`, `2 ∣ BN`, with `η₀ = 1/(2 log² w₀)`, `q₀ = 1 - 1/(w₀ - 2)`:
`K = (1 + η₀) / (q₀ (1 - η₀))`.
-/

open Finset

namespace GoldbachBelowTwo.Distribution.TransferEuler.Inputs

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.TransferEuler
  GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear

theorem prod_unit_anti {S T : Finset ℕ} (f : ℕ → ℝ) (hST : S ⊆ T)
    (hf : ∀ p ∈ T, 0 ≤ f p ∧ f p ≤ 1) : ∏ p ∈ T, f p ≤ ∏ p ∈ S, f p := by
  rw [← Finset.prod_sdiff hST]
  have h1 : ∏ p ∈ T \ S, f p ≤ 1 :=
    Finset.prod_le_one₀ (fun p hp => (hf p (Finset.sdiff_subset hp)).1)
      (fun p hp => (hf p (Finset.sdiff_subset hp)).2)
  have h2 : 0 ≤ ∏ p ∈ S, f p := Finset.prod_nonneg (fun p hp => (hf p (hST hp)).1)
  nlinarith

/-- The Mertens constant for condition (3). -/
noncomputable def mertensK (w₀ : ℕ) : ℝ :=
  (1 + 1 / (2 * Real.log w₀ ^ 2)) /
    ((1 - 1 / ((w₀ : ℝ) - 2)) * (1 - 1 / (2 * Real.log w₀ ^ 2)))

theorem allLevelsMertensCond_siftR (hM : MertensRSPremise) {B N : ℕ} (h2 : 2 ∣ B * N)
    (z : ℝ) {w₀ : ℕ} (hw₀ : (286 : ℝ) ≤ w₀) :
    AllLevelsMertensCond gT (siftR B N z w₀) (mertensK w₀) := by
  intro w z₁ hw hwz
  set R := siftR B N z w₀ with hR
  have hunit : ∀ p ∈ R, 0 ≤ 1 - gT p ∧ 1 - gT p ≤ 1 := fun p hp => by
    have := gT_unit (mem_siftP.mp (mem_filter.mp hp).1).1
    constructor <;> linarith
  set A := R.filter (fun p : ℕ => (p : ℝ) < z₁) with hA
  have hAw : R.filter (fun p : ℕ => (p : ℝ) < w) = A.filter (fun p : ℕ => (p : ℝ) < w) := by
    ext p; simp only [hA, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, lt_of_lt_of_le h2 hwz⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
  have hsplit : sieveV gT A = sieveV gT (A.filter (fun p : ℕ => (p : ℝ) < w)) *
      ∏ p ∈ A.filter (fun p : ℕ => ¬ (p : ℝ) < w), (1 - gT p) := by
    unfold sieveV; rw [Finset.prod_filter_mul_prod_filter_not]
  rw [hAw, hsplit]
  set Vw := sieveV gT (A.filter (fun p : ℕ => (p : ℝ) < w))
  set Pint := ∏ p ∈ A.filter (fun p : ℕ => ¬ (p : ℝ) < w), (1 - gT p)
  have hVw : 0 ≤ Vw := Finset.prod_nonneg fun p hp =>
    (hunit p (mem_filter.mp (mem_filter.mp hp).1).1).1
  -- parameters
  have hlw₀ : 0 < Real.log w₀ := Real.log_pos (by linarith)
  have hlw : 0 < Real.log w := Real.log_pos hw
  have hlz : Real.log w ≤ Real.log z₁ := Real.log_le_log (by linarith) hwz
  set η₀ := 1 / (2 * Real.log w₀ ^ 2) with hη₀
  set q₀ := 1 - 1 / ((w₀ : ℝ) - 2) with hq₀
  have hlog286 : (5 : ℝ) < Real.log w₀ := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    calc Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
      _ < 3 ^ 5 := by gcongr; linarith
      _ ≤ _ := by linarith
  have hη0 : 0 ≤ η₀ := by positivity
  have hη1 : η₀ < 1 := by
    rw [hη₀, div_lt_one (by positivity)]; nlinarith
  have hq0 : 0 < q₀ := by rw [hq₀, sub_pos, div_lt_one (by linarith)]; linarith
  have hq1 : q₀ ≤ 1 := by
    rw [hq₀]; have : 0 ≤ 1 / ((w₀ : ℝ) - 2) := by apply div_nonneg <;> linarith
    linarith
  have hden : 0 < q₀ * (1 - η₀) := mul_pos hq0 (by linarith)
  have hK1 : 1 ≤ mertensK w₀ := by
    show 1 ≤ (1 + η₀) / (q₀ * (1 - η₀))
    rw [le_div_iff₀ hden]; nlinarith
  have hratio : 1 ≤ Real.log z₁ / Real.log w := by rw [le_div_iff₀ hlw]; linarith
  -- comparison interval
  set a := max w (w₀ : ℝ)
  set b := min z₁ z
  set I := oddPrimesBelow b \ oddPrimesBelow a
  have hsubI : A.filter (fun p : ℕ => ¬ (p : ℝ) < w) ⊆ I := by
    intro p hp
    simp only [hA, hR, siftR, mem_filter] at hp
    obtain ⟨⟨⟨hpP, hpw₀⟩, hpz₁⟩, hpw⟩ := hp
    obtain ⟨hp, hpz, hpd⟩ := mem_siftP.mp hpP
    have hp2 : 2 < p := by
      rcases lt_or_eq_of_le hp.two_le with h | h
      · exact h
      · exact absurd (h ▸ h2) hpd
    simp only [I, oddPrimesBelow, mem_sdiff, mem_filter, mem_range, Nat.lt_ceil]
    refine ⟨⟨lt_min hpz₁ hpz, hp, hp2⟩, fun h => ?_⟩
    have hpa : (p : ℝ) < a := h.1
    have : a ≤ (p : ℝ) := max_le (not_lt.mp hpw) (by exact_mod_cast not_lt.mp hpw₀)
    linarith
  have hIunit : ∀ p ∈ I, 0 ≤ 1 - gT p ∧ 1 - gT p ≤ 1 := fun p hp => by
    have := gT_unit (mem_filter.mp (mem_sdiff.mp hp).1).2.1
    constructor <;> linarith
  have hPi : ∏ p ∈ I, (1 - gT p) ≤ Pint := prod_unit_anti _ hsubI hIunit
  have hDp0 : 0 ≤ ∏ p ∈ I, (1 - gT p) := Finset.prod_nonneg fun p hp => (hIunit p hp).1
  -- suffices `1 ≤ K (Lz/Lw) Pint`
  suffices hmain : 1 ≤ mertensK w₀ * (Real.log z₁ / Real.log w) * Pint by
    calc Vw = Vw * 1 := (mul_one _).symm
      _ ≤ Vw * (mertensK w₀ * (Real.log z₁ / Real.log w) * Pint) :=
          mul_le_mul_of_nonneg_left hmain hVw
      _ = _ := by ring
  rcases lt_or_ge b a with hba | hab
  · have hIe : I = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr (oddPrimesBelow_mono hba.le)
    rw [hIe, Finset.prod_empty] at hPi
    have := one_le_mul_of_one_le_of_one_le hK1 hratio
    exact one_le_mul_of_one_le_of_one_le this hPi
  · have ha286 : 286 ≤ a := le_trans hw₀ (le_max_right _ _)
    have h := interval_prod_lower_mertens hM ha286 hab
    -- monotone parameters
    have hla : Real.log w₀ ≤ Real.log a := Real.log_le_log (by linarith) (le_max_right _ _)
    have hlb : Real.log a ≤ Real.log b := Real.log_le_log (by linarith) hab
    have hlwa : Real.log w ≤ Real.log a := Real.log_le_log (by linarith) (le_max_left _ _)
    have hlbz : Real.log b ≤ Real.log z₁ := Real.log_le_log (by linarith) (min_le_left _ _)
    have hηa : 1 / (2 * Real.log a ^ 2) ≤ η₀ :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hηb : 1 / (2 * Real.log b ^ 2) ≤ η₀ :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hqa : q₀ ≤ 1 - 1 / ((⌈a⌉₊ : ℝ) - 2) := by
      have hc : (w₀ : ℝ) ≤ (⌈a⌉₊ : ℝ) := by
        have := Nat.le_ceil a; linarith [le_max_right w (w₀ : ℝ)]
      have : 1 / ((⌈a⌉₊ : ℝ) - 2) ≤ 1 / ((w₀ : ℝ) - 2) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      rw [hq₀]; linarith
    set Dp := ∏ p ∈ I, (1 - gT p)
    have hb0 : 0 < Real.log b := by linarith
    -- q₀ (1-η₀) Lw ≤ Dp (1+η₀) Lz₁
    have hstep : q₀ * (1 - η₀) * Real.log w ≤ Dp * (1 + η₀) * Real.log z₁ := by
      have e1 : q₀ * (1 - η₀) * Real.log w ≤
          (1 - 1 / ((⌈a⌉₊ : ℝ) - 2)) * (1 - 1 / (2 * Real.log b ^ 2)) * Real.log a := by
        have : q₀ * (1 - η₀) ≤ (1 - 1 / ((⌈a⌉₊ : ℝ) - 2)) * (1 - 1 / (2 * Real.log b ^ 2)) :=
          mul_le_mul hqa (by linarith) (by linarith) (by linarith)
        calc q₀ * (1 - η₀) * Real.log w ≤ q₀ * (1 - η₀) * Real.log a :=
              mul_le_mul_of_nonneg_left hlwa hden.le
          _ ≤ _ := mul_le_mul_of_nonneg_right this (by linarith)
      have e2 : Dp * (1 + 1 / (2 * Real.log a ^ 2)) * Real.log b ≤
          Dp * (1 + η₀) * Real.log z₁ := by
        have : Dp * (1 + 1 / (2 * Real.log a ^ 2)) ≤ Dp * (1 + η₀) :=
          mul_le_mul_of_nonneg_left (by linarith) hDp0
        exact mul_le_mul this hlbz hb0.le (by nlinarith)
      linarith
    have hK : mertensK w₀ = (1 + η₀) / (q₀ * (1 - η₀)) := rfl
    rw [hK]
    have hpos : 0 ≤ (1 + η₀) / (q₀ * (1 - η₀)) * (Real.log z₁ / Real.log w) := by positivity
    calc (1 : ℝ) ≤ (1 + η₀) / (q₀ * (1 - η₀)) * (Real.log z₁ / Real.log w) * Dp := by
          rw [div_mul_div_comm, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hPi hpos

end GoldbachBelowTwo.Distribution.TransferEuler.Inputs
