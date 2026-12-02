import GoldbachBelowTwo.Lower170.LinearSieveHyp
import GoldbachBelowTwo.Sieve.Linear.Fundamental

/-!
# `DimOne g P K → AllLevelsMertensCond g P (1 + ε)` when `0 ≤ K ≤ ε · log 2`
-/

namespace GoldbachBelowTwo.Lower170.Bridge

open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Lower170 Finset

theorem sieveV_filter_lt_eq (g : ℕ → ℝ) (P : Finset ℕ) (hg : ∀ p ∈ P, g p < 1) {w z : ℝ}
    (hwz : w ≤ z) :
    sieveV g (P.filter (fun p : ℕ => (p : ℝ) < w)) =
      sieveV g (P.filter (fun p : ℕ => (p : ℝ) < z)) *
        ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - g p)⁻¹ := by
  have hsplit : P.filter (fun p : ℕ => (p : ℝ) < z) =
      P.filter (fun p : ℕ => (p : ℝ) < w) ∪
        P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) := by
    ext p
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hp, hpz⟩
      by_cases hpw : (p : ℝ) < w
      · exact Or.inl ⟨hp, hpw⟩
      · exact Or.inr ⟨hp, le_of_not_gt hpw, hpz⟩
    · rintro (⟨hp, hpw⟩ | ⟨hp, _, hpz⟩)
      · exact ⟨hp, lt_of_lt_of_le hpw hwz⟩
      · exact ⟨hp, hpz⟩
  have hdisj : Disjoint (P.filter (fun p : ℕ => (p : ℝ) < w))
      (P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z)) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2
    linarith [h2.1]
  unfold sieveV
  rw [hsplit, Finset.prod_union hdisj, mul_assoc, ← Finset.prod_mul_distrib]
  have : ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), ((1 - g p) * (1 - g p)⁻¹)
      = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    have := hg p (Finset.mem_filter.mp hp).1
    field_simp [show (1 - g p) ≠ 0 by linarith]
  rw [this, mul_one]

/-- **Bridge (a)**: Iwaniec's `Ω₁(K)` with `0 ≤ K ≤ ε log 2` gives the all-levels two-variable
Mertens condition with constant `1 + ε` used by `linear_sieve_lower/upper`. -/
theorem allLevelsMertensCond_of_dimOne {g : ℕ → ℝ} {P : Finset ℕ} {K ε : ℝ}
    (hd : DimOne g P K) (hK0 : 0 ≤ K) (hK : K ≤ ε * Real.log 2) :
    AllLevelsMertensCond g P (1 + ε) := by
  intro w z hw hwz
  have hg1 : ∀ p ∈ P, g p < 1 := fun p hp => (hd.1 p hp).2.2
  rw [sieveV_filter_lt_eq g P hg1 hwz]
  have hV0 : 0 ≤ sieveV g (P.filter (fun p : ℕ => (p : ℝ) < z)) :=
    sieveV_nonneg fun p hp => le_of_lt (hg1 p (Finset.mem_filter.mp hp).1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε : 0 ≤ ε := by
    by_contra h; push Not at h; nlinarith
  have hlw : 0 < Real.log w := Real.log_pos hw
  have hlwz : Real.log w ≤ Real.log z := Real.log_le_log (by linarith) hwz
  have hratio : 1 ≤ Real.log z / Real.log w := by rw [le_div_iff₀ hlw]; linarith
  -- the middle product is bounded by `(1 + ε) log z / log w`
  set m := max w 2 with hm
  have hmid : P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z) =
      P.filter (fun p : ℕ => m ≤ (p : ℝ) ∧ (p : ℝ) < z) := by
    refine Finset.filter_congr fun p hp => ?_
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hd.1 p hp).1.two_le
    constructor
    · rintro ⟨h1, h3⟩; exact ⟨max_le h1 h2, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨le_trans (le_max_left _ _) h1, h3⟩
  have hprod : ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - g p)⁻¹
      ≤ (1 + ε) * (Real.log z / Real.log w) := by
    rw [hmid]
    by_cases hmz : m ≤ z
    · have h2m : (2 : ℝ) ≤ m := le_max_right _ _
      have hlm : 0 < Real.log m := Real.log_pos (by linarith)
      have hlwm : Real.log w ≤ Real.log m := Real.log_le_log (by linarith) (le_max_left _ _)
      have hl2m : Real.log 2 ≤ Real.log m := Real.log_le_log (by norm_num) h2m
      have hb := hd.2 m z h2m hmz
      have hlz : 0 ≤ Real.log z := by linarith
      have hKm : K / Real.log m ≤ ε := by
        rw [div_le_iff₀ hlm]; nlinarith
      have h1 : Real.log z / Real.log m * (1 + K / Real.log m)
          ≤ Real.log z / Real.log m * (1 + ε) :=
        mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hlz hlm.le)
      have h2 : Real.log z / Real.log m ≤ Real.log z / Real.log w :=
        div_le_div_of_nonneg_left hlz hlw hlwm
      nlinarith
    · have hempty : P.filter (fun p : ℕ => m ≤ (p : ℝ) ∧ (p : ℝ) < z) = ∅ := by
        refine Finset.filter_false_of_mem fun p _ h => ?_
        exact hmz (le_trans h.1 h.2.le)
      rw [hempty, Finset.prod_empty]
      nlinarith
  calc sieveV g (P.filter (fun p : ℕ => (p : ℝ) < z)) *
        ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), (1 - g p)⁻¹
      ≤ sieveV g (P.filter (fun p : ℕ => (p : ℝ) < z)) * ((1 + ε) * (Real.log z / Real.log w)) :=
        mul_le_mul_of_nonneg_left hprod hV0
    _ = (1 + ε) * (Real.log z / Real.log w) * sieveV g (P.filter (fun p : ℕ => (p : ℝ) < z)) := by
        ring

end GoldbachBelowTwo.Lower170.Bridge
