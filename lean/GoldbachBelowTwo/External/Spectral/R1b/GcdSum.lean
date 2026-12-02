import Mathlib

/-!
# R1b, step 1': the divisor-sum average over `c`

For `M ≤ 5C/2` and weights `w ≤ 1` supported on `c ≥ C/2`:
```
∑_{1 ≤ c ≤ M} w(c) · (∑_{e | N, e | c} e) / c ≤ 5 τ(N).
```
(For each `e | N`: `∑_{C/2 ≤ ek ≤ 5C/2} 1/k ≤ (4y+1)/max(1,y) ≤ 5`, `y = C/(2e)`.)
Since `(N, c) ≤ ∑_{e | (N,c)} e`, this contains `∑_{C/2 ≤ c ≤ 5C/2} (N,c)/c ≤ 5τ(N)`.
-/

open Finset

namespace GoldbachBelowTwo.Spectral.R1b

theorem sum_Icc_filter_dvd (M e : ℕ) (he : 0 < e) (f : ℕ → ℝ) :
    ∑ c ∈ (Icc 1 M).filter (e ∣ ·), f c = ∑ k ∈ Icc 1 (M / e), f (e * k) := by
  refine sum_nbij' (fun c => c / e) (fun k => e * k) ?_ ?_ ?_ ?_ ?_
  · intro c hc
    simp only [mem_filter, mem_Icc] at hc ⊢
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hc.2) he, Nat.div_le_div_right hc.1.2⟩
  · intro k hk
    simp only [mem_filter, mem_Icc] at hk ⊢
    refine ⟨⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero he.ne' (by omega)), ?_⟩,
      dvd_mul_right e k⟩
    calc e * k ≤ e * (M / e) := Nat.mul_le_mul_left e hk.2
      _ ≤ M := Nat.mul_div_le M e
  · intro c hc
    simp only [mem_filter] at hc
    exact Nat.mul_div_cancel' hc.2
  · intro k _; exact Nat.mul_div_cancel_left k he
  · intro c hc
    simp only [mem_filter] at hc
    rw [Nat.mul_div_cancel' hc.2]

/-- One divisor `e`: `∑_{c ≤ M, e | c} w(c) e / c ≤ 5`. -/
theorem sum_multiples_le_five (M e : ℕ) (he : 0 < e) (C : ℝ)
    (hM : (M : ℝ) ≤ 5 * C / 2) (w : ℕ → ℝ) (hw1 : ∀ c, w c ≤ 1)
    (hws : ∀ c : ℕ, w c ≠ 0 → C / 2 ≤ c) :
    ∑ c ∈ Icc 1 M, (if e ∣ c then w c * e / c else 0) ≤ 5 := by
  rw [← sum_filter, sum_Icc_filter_dvd M e he]
  set y : ℝ := C / (2 * e) with hy
  set a : ℕ := max 1 ⌈y⌉₊ with ha
  have ha1 : 1 ≤ a := le_max_left _ _
  have hapos : (0 : ℝ) < a := by exact_mod_cast ha1
  have hya : y ≤ a := (Nat.le_ceil y).trans (by exact_mod_cast le_max_right 1 ⌈y⌉₊)
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hterm : ∀ k ∈ Icc 1 (M / e),
      w (e * k) * e / ((e * k : ℕ) : ℝ) ≤ if a ≤ k then 1 / (a : ℝ) else 0 := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.1 hk).1
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
    have hrw : w (e * k) * e / ((e * k : ℕ) : ℝ) = w (e * k) / k := by
      push_cast; field_simp
    rw [hrw]
    by_cases hw : w (e * k) = 0
    · rw [hw, zero_div]; split_ifs <;> positivity
    have h1 := hws _ hw
    have hyk : y ≤ k := by
      rw [hy, div_le_iff₀ (by positivity)]; push_cast at h1; nlinarith
    have hak : a ≤ k := max_le hk1 (Nat.ceil_le.2 hyk)
    simp only [hak, ↓reduceIte]
    calc w (e * k) / k ≤ 1 / k := div_le_div_of_nonneg_right (hw1 _) hk'.le
      _ ≤ 1 / a := one_div_le_one_div_of_le hapos (by exact_mod_cast hak)
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hK : ((M / e : ℕ) : ℝ) ≤ 5 * a := by
    calc ((M / e : ℕ) : ℝ) ≤ (M : ℝ) / e := Nat.cast_div_le
      _ ≤ 5 * y := by
          rw [hy, div_le_iff₀ he']; field_simp; linarith
      _ ≤ 5 * a := by linarith
  have hK' : M / e ≤ 5 * a := by exact_mod_cast hK
  have hcard : ((Icc 1 (M / e)).filter (fun k => a ≤ k)).card ≤ 5 * a := by
    calc ((Icc 1 (M / e)).filter (fun k => a ≤ k)).card ≤ (Icc a (M / e)).card := by
          apply card_le_card; intro k hk
          simp only [mem_filter, mem_Icc] at hk ⊢; omega
      _ = M / e + 1 - a := Nat.card_Icc _ _
      _ ≤ 5 * a := by omega
  have hc' : (((Icc 1 (M / e)).filter (fun k => a ≤ k)).card : ℝ) ≤ 5 * a := by
    exact_mod_cast hcard
  calc (((Icc 1 (M / e)).filter (fun k => a ≤ k)).card : ℝ) * (1 / a)
      ≤ 5 * a * (1 / a) := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 5 := by field_simp

/-- **Divisor-sum average**: `∑_{c ≤ M} w(c) (∑_{e | N, e | c} e)/c ≤ 5 τ(N)`. -/
theorem sum_divisorSum_le (N M : ℕ) (C : ℝ)
    (hM : (M : ℝ) ≤ 5 * C / 2) (w : ℕ → ℝ) (hw1 : ∀ c, w c ≤ 1)
    (hws : ∀ c : ℕ, w c ≠ 0 → C / 2 ≤ c) :
    ∑ c ∈ Icc 1 M, w c * ((∑ e ∈ N.divisors, if e ∣ c then (e : ℝ) else 0) / c)
      ≤ 5 * (N.divisors.card : ℝ) := by
  have h1 : ∀ c ∈ Icc 1 M, w c * ((∑ e ∈ N.divisors, if e ∣ c then (e : ℝ) else 0) / c) =
      ∑ e ∈ N.divisors, if e ∣ c then w c * e / c else 0 := by
    intro c _
    rw [sum_div, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [sum_congr rfl h1, sum_comm]
  calc ∑ e ∈ N.divisors, ∑ c ∈ Icc 1 M, (if e ∣ c then w c * e / c else 0)
      ≤ ∑ _e ∈ N.divisors, (5 : ℝ) :=
        sum_le_sum fun e he => sum_multiples_le_five M e (Nat.pos_of_mem_divisors he) C hM
          w hw1 hws
    _ = 5 * (N.divisors.card : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring

end GoldbachBelowTwo.Spectral.R1b
