import Mathlib

/-!
# Odd harmonic sums (paper §4.1, "Large-sieve denominators")

* `oddHarm x = ∑_{u ≤ x, u odd} 1/u ≥ (log x)/2 + 0.45` for real `x ≥ 1`
  (integrate `1/t` on the intervals `[u, u+2]`, `u ≥ 3` odd; the constant is
  `1 - (log 3)/2 = 0.4507 > 0.45`).
* `oddDouble x = ∑_{uv ≤ x, u,v odd} 1/(uv) ≥ log₊²x/8 + 0.45 log₊ x`
  (in fact `+ 0.2025` for `x ≥ 1`), by summing twice.
-/

open Real

namespace GoldbachBelowTwo

/-- The odd positive integers `u ≤ x`. -/
noncomputable def oddUpTo (x : ℝ) : Finset ℕ := (Finset.range (⌊x⌋₊ + 1)).filter Odd

/-- The odd harmonic sum `∑_{u ≤ x, u odd} 1/u`. -/
noncomputable def oddHarm (x : ℝ) : ℝ := ∑ u ∈ oddUpTo x, 1 / (u : ℝ)

/-- The double odd harmonic sum `∑_{uv ≤ x, u, v odd} 1/(uv)`, summed as
`∑_{u ≤ x odd} ∑_{v ≤ x/u odd} 1/(uv)`. -/
noncomputable def oddDouble (x : ℝ) : ℝ :=
  ∑ u ∈ oddUpTo x, ∑ v ∈ oddUpTo (x / u), 1 / ((u : ℝ) * v)

theorem mem_oddUpTo {x : ℝ} {u : ℕ} : u ∈ oddUpTo x ↔ Odd u ∧ u ≤ ⌊x⌋₊ := by
  unfold oddUpTo
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩

theorem oddUpTo_pos {x : ℝ} {u : ℕ} (hu : u ∈ oddUpTo x) : 1 ≤ u := by
  have := (mem_oddUpTo.mp hu).1
  obtain ⟨k, rfl⟩ := this
  omega

theorem oddUpTo_le {x : ℝ} {u : ℕ} (hu : u ∈ oddUpTo x) : (u : ℝ) ≤ x := by
  have h := (mem_oddUpTo.mp hu).2
  have h1 := oddUpTo_pos hu
  have hx : 0 < x := by
    by_contra hx
    push Not at hx
    rw [Nat.floor_eq_zero.mpr (by linarith)] at h
    omega
  exact le_trans (by exact_mod_cast h) (Nat.floor_le hx.le)

theorem oddUpTo_of_lt_one {x : ℝ} (hx : x < 1) : oddUpTo x = ∅ := by
  ext u
  simp only [Finset.notMem_empty, iff_false]
  intro hu
  have h1 := oddUpTo_pos hu
  have := oddUpTo_le hu
  have : (1 : ℝ) ≤ u := by exact_mod_cast h1
  linarith

/-- The odd numbers `≤ x` are `2j+1`, `j ≤ k`, with `2k+1 ≤ x < 2k+3`. -/
theorem oddUpTo_eq_image {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, oddUpTo x = (Finset.range (k + 1)).image (fun j => 2 * j + 1) ∧
      ((2 * k + 1 : ℕ) : ℝ) ≤ x ∧ x < ((2 * k + 3 : ℕ) : ℝ) := by
  set n := ⌊x⌋₊ with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact Nat.le_floor (by exact_mod_cast hx)
  refine ⟨(n - 1) / 2, ?_, ?_, ?_⟩
  · ext u
    rw [mem_oddUpTo, Finset.mem_image]
    constructor
    · rintro ⟨⟨j, rfl⟩, h2⟩
      exact ⟨j, Finset.mem_range.mpr (by omega), by ring⟩
    · rintro ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      exact ⟨⟨j, by ring⟩, by omega⟩
  · have h1 : 2 * ((n - 1) / 2) + 1 ≤ n := by omega
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
  · have h1 : n + 1 ≤ 2 * ((n - 1) / 2) + 3 := by omega
    have := Nat.lt_floor_add_one x
    rw [← hn] at this
    calc x < (n : ℝ) + 1 := this
      _ ≤ _ := by exact_mod_cast h1

theorem sum_oddUpTo_eq {x : ℝ} {k : ℕ}
    (hk : oddUpTo x = (Finset.range (k + 1)).image (fun j => 2 * j + 1)) (f : ℕ → ℝ) :
    ∑ u ∈ oddUpTo x, f u = ∑ j ∈ Finset.range (k + 1), f (2 * j + 1) := by
  rw [hk, Finset.sum_image (fun a _ b _ h => by simpa using h)]

theorem log_three_lt : Real.log 3 < 11 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (x := (11 / 10 : ℝ)) (by norm_num) 8
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  linarith

/-- `T k = ∑_{j ≤ k} 1/(2j+1)`. -/
noncomputable def oddT (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), 1 / (2 * (j : ℝ) + 1)

/-- `log (2k+3) + 0.9 ≤ 2 T k`. -/
theorem oddT_ge (k : ℕ) : Real.log (2 * (k : ℝ) + 3) + 9 / 10 ≤ 2 * oddT k := by
  induction k with
  | zero =>
    simp [oddT]
    have := log_three_lt
    linarith
  | succ k ih =>
    unfold oddT at ih ⊢
    rw [Finset.sum_range_succ]
    push_cast
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hpos : (0 : ℝ) < 2 * k + 3 := by linarith
    have hstep : Real.log (2 * ((k : ℝ) + 1) + 3) - Real.log (2 * k + 3) ≤ 2 / (2 * k + 3) := by
      rw [← Real.log_div (by linarith) (by linarith)]
      have := Real.log_le_sub_one_of_pos (x := (2 * ((k : ℝ) + 1) + 3) / (2 * k + 3))
        (by positivity)
      have e : (2 * ((k : ℝ) + 1) + 3) / (2 * k + 3) - 1 = 2 / (2 * k + 3) := by
        field_simp; ring
      linarith
    have e2 : 2 * ((k : ℝ) + 1) + 1 = 2 * k + 3 := by ring
    rw [e2]
    have : 2 * (1 / (2 * (k : ℝ) + 3)) = 2 / (2 * k + 3) := by ring
    linarith

/-- **Odd harmonic sum.** For `x ≥ 1`, `∑_{u ≤ x odd} 1/u ≥ (log x)/2 + 0.45`. -/
theorem oddHarm_ge {x : ℝ} (hx : 1 ≤ x) : Real.log x / 2 + 45 / 100 ≤ oddHarm x := by
  obtain ⟨k, hk, hk1, hk2⟩ := oddUpTo_eq_image hx
  unfold oddHarm
  rw [sum_oddUpTo_eq hk]
  have h := oddT_ge k
  unfold oddT at h
  push_cast at hk2 h ⊢
  have hlog : Real.log x ≤ Real.log (2 * (k : ℝ) + 3) :=
    Real.log_le_log (by linarith) hk2.le
  linarith

/-- Partial sums `A k = ∑_{j ≤ k} log(2j+1)/(2j+1)`. -/
noncomputable def oddA (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), Real.log (2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 1)

/-- The weighted step: for `2k+1 ≤ x ≤ 2k+3`,
`log²x/4 + 0.45 log x ≤ (log x) T k - A k = ∑_{j ≤ k} log(x/(2j+1))/(2j+1)`. -/
theorem oddLog_step (k : ℕ) : ∀ x : ℝ, 2 * (k : ℝ) + 1 ≤ x → x ≤ 2 * (k : ℝ) + 3 →
    Real.log x ^ 2 / 4 + 45 / 100 * Real.log x ≤ Real.log x * oddT k - oddA k := by
  induction k with
  | zero =>
    intro x hx1 hx2
    simp [oddT, oddA] at hx1 hx2 ⊢
    have h0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have h3 : Real.log x ≤ Real.log 3 := Real.log_le_log (by linarith) hx2
    have := log_three_lt
    nlinarith
  | succ k ih =>
    intro x hx1 hx2
    push_cast at hx1 hx2
    set y : ℝ := 2 * (k : ℝ) + 3 with hy
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hIH := ih y (by linarith) le_rfl
    have hT : oddT (k + 1) = oddT k + 1 / y := by
      unfold oddT
      rw [Finset.sum_range_succ]
      push_cast
      rw [show 2 * ((k : ℝ) + 1) + 1 = y by rw [hy]; ring]
    have hA : oddA (k + 1) = oddA k + Real.log y / y := by
      unfold oddA
      rw [Finset.sum_range_succ]
      push_cast
      rw [show 2 * ((k : ℝ) + 1) + 1 = y by rw [hy]; ring]
    have hT2 := oddT_ge (k + 1)
    push_cast at hT2
    have hly : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    have hlxy : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
    have hlx2 : Real.log x ≤ Real.log (2 * ((k : ℝ) + 1) + 3) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [hT, hA]
    have hypos : 0 < y := by linarith
    have e : Real.log x * (oddT k + 1 / y) - (oddA k + Real.log y / y) =
        (Real.log x - Real.log y) * (oddT k + 1 / y) + (Real.log y * oddT k - oddA k) := by
      field_simp; ring
    rw [e]
    have hT3 : Real.log x + 9 / 10 ≤ 2 * (oddT k + 1 / y) := by rw [← hT]; linarith
    nlinarith

/-- For `x ≥ 1`: `∑_{u ≤ x odd} log(x/u)/u ≥ log²x/4 + 0.45 log x`. -/
theorem sum_oddUpTo_log_ge {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ 2 / 4 + 45 / 100 * Real.log x ≤
      ∑ u ∈ oddUpTo x, Real.log (x / u) / u := by
  obtain ⟨k, hk, hk1, hk2⟩ := oddUpTo_eq_image hx
  rw [sum_oddUpTo_eq hk]
  push_cast at hk1 hk2 ⊢
  have h := oddLog_step k x hk1 hk2.le
  have e : Real.log x * oddT k - oddA k =
      ∑ j ∈ Finset.range (k + 1), Real.log (x / (2 * (j : ℝ) + 1)) / (2 * (j : ℝ) + 1) := by
    unfold oddT oddA
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hj : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
    rw [Real.log_div (by linarith) hj.ne']
    field_simp
  linarith

/-- **Double odd harmonic sum**, sharp form for `x ≥ 1`:
`∑_{uv ≤ x, u,v odd} 1/(uv) ≥ log²x/8 + 0.45 log x + 0.2025`. -/
theorem oddDouble_ge_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ 2 / 8 + 45 / 100 * Real.log x + 2025 / 10000 ≤ oddDouble x := by
  have hstep : ∀ u ∈ oddUpTo x,
      1 / (u : ℝ) * (Real.log (x / u) / 2 + 45 / 100) ≤
        ∑ v ∈ oddUpTo (x / u), 1 / ((u : ℝ) * v) := by
    intro u hu
    have hu1 : (1 : ℝ) ≤ u := by exact_mod_cast oddUpTo_pos hu
    have hxu : 1 ≤ x / u := by rw [le_div_iff₀ (by linarith)]; linarith [oddUpTo_le hu]
    have h := oddHarm_ge hxu
    unfold oddHarm at h
    have e : ∑ v ∈ oddUpTo (x / u), 1 / ((u : ℝ) * v) =
        1 / (u : ℝ) * ∑ v ∈ oddUpTo (x / u), 1 / (v : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [one_div_mul_one_div]
    rw [e]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  have hsum := Finset.sum_le_sum hstep
  have e2 : ∑ u ∈ oddUpTo x, 1 / (u : ℝ) * (Real.log (x / u) / 2 + 45 / 100) =
      (∑ u ∈ oddUpTo x, Real.log (x / u) / u) / 2 + 45 / 100 * oddHarm x := by
    unfold oddHarm
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  have h1 := sum_oddUpTo_log_ge hx
  have h2 := oddHarm_ge hx
  unfold oddDouble
  linarith

/-- **Double odd harmonic sum** (paper):
`∑_{uv ≤ x, u,v odd} 1/(uv) ≥ log₊²x/8 + 0.45 log₊ x` for every real `x > 0`. -/
theorem oddDouble_ge {x : ℝ} (hx0 : 0 < x) :
    max 0 (Real.log x) ^ 2 / 8 + 45 / 100 * max 0 (Real.log x) ≤ oddDouble x := by
  rcases lt_or_ge x 1 with hx | hx
  · have hl : Real.log x ≤ 0 := (Real.log_neg hx0 hx).le
    rw [max_eq_left hl]
    unfold oddDouble
    rw [oddUpTo_of_lt_one hx]
    simp
  · rw [max_eq_right (Real.log_nonneg hx)]
    have := oddDouble_ge_of_one_le hx
    linarith

theorem oddHarm_nonneg (x : ℝ) : 0 ≤ oddHarm x :=
  Finset.sum_nonneg (fun _ _ => by positivity)

theorem oddDouble_nonneg (x : ℝ) : 0 ≤ oddDouble x :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))

end GoldbachBelowTwo
