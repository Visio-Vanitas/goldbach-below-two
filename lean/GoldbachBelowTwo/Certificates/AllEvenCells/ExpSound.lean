import GoldbachBelowTwo.Certificates.AllEvenCells.Defs

/-!
# Soundness of the exponential checkers `expNegLe`, `expGe`, `expPosLe`, `qTay`

* `expLow_le`        : `expLow p q / 10^50 ≤ exp (p/q)`;
* `exp_neg_le_of`    : `expNegLe s U = true → exp (-s) ≤ U`;
* `le_exp_of`        : `expGe s n = true → n ≤ exp s`;
* `exp_le_of_pos`    : `expPosLe x U = true → exp x ≤ U`;
* `qTay_cast`        : `qTay x n = ∑_{i<n} x^i/i!`.
-/

open Real Finset

namespace GoldbachBelowTwo.AllEvenCells

theorem SC_pos : (0 : ℝ) < (SC : ℝ) := by
  unfold SC; positivity

theorem qTay_cast (x : ℚ) (n : ℕ) :
    ((qTay x n : ℚ) : ℝ) = ∑ i ∈ range n, (x : ℝ) ^ i / (i.factorial : ℝ) := by
  induction n with
  | zero => simp [qTay]
  | succ n ih => rw [qTay, sum_range_succ, ← ih]; push_cast; ring

theorem natCast_div_le' (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := Nat.cast_div_le

/-- Invariant of the rounded-down Taylor sum. -/
theorem taySum_le (p d : ℕ) (hd : 0 < d) :
    ∀ (k j t acc : ℕ),
      (t : ℝ) / SC ≤ ((p : ℝ) / d) ^ j / (j.factorial : ℝ) →
      (acc : ℝ) / SC ≤ ∑ i ∈ range (j + 1), ((p : ℝ) / d) ^ i / (i.factorial : ℝ) →
      (taySum p d k j t acc : ℝ) / SC ≤
        ∑ i ∈ range (j + k + 1), ((p : ℝ) / d) ^ i / (i.factorial : ℝ) := by
  intro k
  induction k with
  | zero => intro j t acc _ hacc; simpa [taySum] using hacc
  | succ k ih =>
    intro j t acc ht hacc
    have hS := SC_pos
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd
    set x : ℝ := (p : ℝ) / d with hx
    have hx0 : 0 ≤ x := by positivity
    set t' := t * p / (d * (j + 1)) with ht'
    have ht'le : (t' : ℝ) / SC ≤ x ^ (j + 1) / ((j + 1).factorial : ℝ) := by
      have h1 : (t' : ℝ) ≤ (t : ℝ) * p / (d * (j + 1)) := by
        have := natCast_div_le' (t * p) (d * (j + 1)); push_cast at this; exact this
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      calc (t' : ℝ) / SC ≤ (t : ℝ) * p / (d * (j + 1)) / SC := by gcongr
        _ = ((t : ℝ) / SC) * x / ((j : ℝ) + 1) := by rw [hx]; field_simp
        _ ≤ (x ^ j / (j.factorial : ℝ)) * x / ((j : ℝ) + 1) := by gcongr
        _ = x ^ (j + 1) / ((j + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; field_simp; ring
    have := ih (j + 1) t' (acc + t') ht'le (by
      rw [sum_range_succ]; push_cast
      rw [add_div]; exact add_le_add hacc ht'le)
    have e : j + (k + 1) + 1 = j + 1 + k + 1 := by omega
    rw [e]
    exact this

/-- Repeated squaring with downward rounding. -/
theorem powDown_le (A : ℕ) (y : ℝ) (hy : 0 ≤ y) (hA : (A : ℝ) / SC ≤ y) :
    ∀ f n, (powDown A f n : ℝ) / SC ≤ y ^ n := by
  have hS := SC_pos
  intro f
  induction f with
  | zero => intro n; simp [powDown]; positivity
  | succ f ih =>
    intro n
    simp only [powDown]
    split_ifs with h0 h2
    · subst h0; simp [hS.ne']
    · set h := powDown A f (n / 2)
      have hh := ih (n / 2)
      have hh0 : 0 ≤ (h : ℝ) / SC := by positivity
      calc ((h * h / SC : ℕ) : ℝ) / SC ≤ ((h : ℝ) * h / SC) / SC := by
            gcongr; have := natCast_div_le' (h * h) SC; push_cast at this; exact this
        _ = ((h : ℝ) / SC) ^ 2 := by field_simp
        _ ≤ (y ^ (n / 2)) ^ 2 := by gcongr
        _ = y ^ n := by rw [← pow_mul]; congr 1; omega
    · set h := powDown A f (n / 2)
      have hh := ih (n / 2)
      have hh0 : 0 ≤ (h : ℝ) / SC := by positivity
      have hA0 : 0 ≤ (A : ℝ) / SC := by positivity
      calc ((h * h / SC * A / SC : ℕ) : ℝ) / SC
          ≤ (((h * h / SC : ℕ) : ℝ) * A / SC) / SC := by
            gcongr; have := natCast_div_le' (h * h / SC * A) SC; push_cast at this; exact this
        _ ≤ (((h : ℝ) * h / SC) * A / SC) / SC := by
            gcongr; have := natCast_div_le' (h * h) SC; push_cast at this; exact this
        _ = ((h : ℝ) / SC) ^ 2 * ((A : ℝ) / SC) := by field_simp
        _ ≤ (y ^ (n / 2)) ^ 2 * y := by gcongr
        _ = y ^ n := by rw [← pow_mul, ← pow_succ]; congr 1; omega

theorem expLow_le (p q : ℕ) (hq : 0 < q) :
    (expLow p q : ℝ) / SC ≤ Real.exp ((p : ℝ) / q) := by
  have hS := SC_pos
  unfold expLow
  set n := p / q + 1 with hn
  have hn0 : 0 < n := Nat.succ_pos _
  have hd : 0 < q * n := Nat.mul_pos hq hn0
  set x : ℝ := (p : ℝ) / ((q * n : ℕ) : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hT := taySum_le p (q * n) hd 40 0 SC SC (by simp [hS.ne']) (by simp [hS.ne'])
  have hT' : (taySum p (q * n) 40 0 SC SC : ℝ) / SC ≤ Real.exp x :=
    hT.trans (Real.sum_le_exp_of_nonneg hx0 _)
  have hP := powDown_le _ (Real.exp x) (Real.exp_pos x).le hT' 64 n
  refine hP.trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]
  congr 1
  rw [hx]; push_cast
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  field_simp

theorem rat_cast_eq_natAbs_div {s : ℚ} (hs : 0 ≤ s) :
    (s : ℝ) = (s.num.natAbs : ℝ) / (s.den : ℝ) := by
  have h0 : (0 : ℝ) ≤ (s.num : ℝ) := by exact_mod_cast Rat.num_nonneg.mpr hs
  rw [Rat.cast_def, Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg h0]

theorem expLow_rat_le {s : ℚ} (hs : 0 ≤ s) :
    ((expLow s.num.natAbs s.den : ℚ) / (SC : ℚ) : ℚ) ≤ Real.exp s := by
  push_cast
  rw [rat_cast_eq_natAbs_div hs]
  exact expLow_le _ _ s.den_pos

theorem exp_neg_le_of {s U : ℚ} (h : expNegLe s U = true) : Real.exp (-(s : ℝ)) ≤ U := by
  simp only [expNegLe, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hs, hU⟩ := h
  have hL := expLow_rat_le hs
  set R : ℚ := (expLow s.num.natAbs s.den : ℚ) / (SC : ℚ)
  have hR0 : (0 : ℚ) ≤ R := by positivity
  have hU' : (1 : ℝ) ≤ (U : ℝ) * (R : ℝ) := by exact_mod_cast hU
  have hRpos : (0 : ℝ) < R := by
    rcases (show (0 : ℝ) ≤ R by exact_mod_cast hR0).lt_or_eq with h | h
    · exact h
    · rw [← h] at hU'; simp at hU'; linarith
  have hUpos : (0 : ℝ) < U := by
    by_contra hc; push Not at hc
    nlinarith
  rw [Real.exp_neg]
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  calc (1 : ℝ) ≤ U * R := hU'
    _ ≤ U * Real.exp s := by gcongr

theorem le_exp_of {s : ℚ} {n : ℕ} (h : expGe s n = true) : (n : ℝ) ≤ Real.exp s := by
  simp only [expGe, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hs, hn⟩ := h
  have hn' : ((n : ℚ) : ℝ) ≤ (((expLow s.num.natAbs s.den : ℚ) / (SC : ℚ) : ℚ) : ℝ) := by
    exact_mod_cast hn
  push_cast at hn'
  have := expLow_rat_le hs
  push_cast at this
  linarith

theorem exp_le_of_pos {x U : ℚ} (h : expPosLe x U = true) : Real.exp x ≤ U := by
  simp only [expPosLe, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0, h1⟩, hU⟩ := h
  have hb := Real.exp_bound' (x := (x : ℝ)) (by exact_mod_cast h0) (by exact_mod_cast h1)
    (n := 12) (by norm_num)
  have hU' : ((taylorUpQ x : ℚ) : ℝ) ≤ U := by exact_mod_cast hU
  refine hb.trans (le_of_eq_of_le ?_ hU')
  unfold taylorUpQ
  push_cast
  rw [qTay_cast]

end GoldbachBelowTwo.AllEvenCells
