import GoldbachBelowTwo.AllEvenExcl.SieveFiber

/-!
# Weighted fibre: superlevel sets (paper §4.1, "The lengths and the weights")

For the linear weight the sum `∑_{q ∈ S} q` is `r |S| + ∑_{j < ⌊H⌋} #{q ∈ S : q ≥ r + j + 1}`;
each superlevel set lies in a real interval of length `H - j - 1`, so the large sieve gives
`G_N(Q) ∑_{q ∈ S} q ≤ r H + H²/2 + (r + H)(1 + ⌊Q⌋²) = ((r+H)² - r²)/2 + (r+H)(1 + ⌊Q⌋²)`.
-/

open Real Finset

namespace GoldbachBelowTwo.AllEvenExcl

theorem sum_range_succ_cast (M : ℕ) : ∑ j ∈ range M, ((j : ℝ) + 1) = M * (M + 1) / 2 := by
  induction M with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

theorem sum_mul_GN_le {N r : ℕ} (hNe : Even N) (hr : r.Prime) {Q : ℝ} (hQ : 0 ≤ Q)
    (hrQ : Q < r) (S : Finset ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hS : ∀ q ∈ S, (r : ℝ) ≤ q ∧ (q : ℝ) ≤ r + H)
    (hq : ∀ q ∈ S, q.Prime ∧ Q < q ∧ r * q ≤ N ∧ (N - r * q).Prime ∧ Q < ((N - r * q : ℕ) : ℝ)) :
    (∑ q ∈ S, (q : ℝ)) * GN N Q ≤ r * H + H ^ 2 / 2 + (r + H) * (1 + (⌊Q⌋₊ : ℝ) ^ 2) := by
  classical
  set M := ⌊H⌋₊
  set c : ℝ := 1 + (⌊Q⌋₊ : ℝ) ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  -- pointwise layer decomposition
  have hlayer : ∀ q ∈ S, (q : ℝ) = r + ∑ j ∈ range M, (if r + j + 1 ≤ q then (1 : ℝ) else 0) := by
    intro q hqS
    obtain ⟨h1, h2⟩ := hS q hqS
    have hrq : r ≤ q := by exact_mod_cast h1
    have hqM : q - r ≤ M := by
      apply Nat.le_floor
      rw [Nat.cast_sub hrq]; linarith
    rw [sum_boole]
    have : (range M).filter (fun j => r + j + 1 ≤ q) = range (q - r) := by
      ext j; simp only [mem_filter, mem_range]; omega
    rw [this, card_range, Nat.cast_sub hrq]; ring
  have hsum : ∑ q ∈ S, (q : ℝ) = r * S.card +
      ∑ j ∈ range M, ((S.filter (fun q => r + j + 1 ≤ q)).card : ℝ) := by
    rw [sum_congr rfl hlayer, sum_add_distrib, sum_const, nsmul_eq_mul, sum_comm]
    congr 1
    · ring
    · refine sum_congr rfl (fun j _ => ?_)
      rw [sum_boole]
  have hS0 : (S.card : ℝ) * GN N Q ≤ H + c := by
    have := card_mul_GN_le hNe hr hQ hrQ S r H hH hS hq
    rw [hc]; linarith
  have hlev : ∀ j ∈ range M,
      ((S.filter (fun q => r + j + 1 ≤ q)).card : ℝ) * GN N Q ≤ (H - (j + 1)) + c := by
    intro j hj
    have hjM : j + 1 ≤ M := mem_range.mp hj
    have hjH : ((j : ℝ) + 1) ≤ H := by
      have : ((j + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hjM
      push_cast at this
      exact this.trans (Nat.floor_le hH)
    have := card_mul_GN_le hNe hr hQ hrQ (S.filter (fun q => r + j + 1 ≤ q))
      ((r : ℝ) + j + 1) (H - (j + 1)) (by linarith)
      (fun q hqf => by
        have hqf' := mem_filter.mp hqf
        have h2 := (hS q hqf'.1).2
        have h3 : ((r + j + 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast hqf'.2
        push_cast at h3
        constructor <;> linarith)
      (fun q hqf => hq q (mem_filter.mp hqf).1)
    rw [hc]; linarith
  have hMH : (M : ℝ) ≤ H := Nat.floor_le hH
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hlevsum : (∑ j ∈ range M, ((S.filter (fun q => r + j + 1 ≤ q)).card : ℝ)) * GN N Q ≤
      M * (H + c) - M * (M + 1) / 2 := by
    rw [sum_mul]
    refine (sum_le_sum hlev).trans (le_of_eq ?_)
    have e : ∀ j ∈ range M, (H - ((j : ℝ) + 1)) + c = (H + c) - ((j : ℝ) + 1) := fun j _ => by ring
    rw [sum_congr rfl e, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
      sum_range_succ_cast]
  rw [hsum, add_mul, mul_assoc]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hS0 hr0
  have h2 : (M : ℝ) * H - M * (M + 1) / 2 ≤ H ^ 2 / 2 := by nlinarith [sq_nonneg (H - M)]
  have h3 : (M : ℝ) * c ≤ H * c := mul_le_mul_of_nonneg_right hMH hc0
  nlinarith

end GoldbachBelowTwo.AllEvenExcl
