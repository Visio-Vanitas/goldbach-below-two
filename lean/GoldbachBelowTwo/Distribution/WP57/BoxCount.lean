import Mathlib

/-!
# WP-5: box count `(3L)^m` and coefficient sum `7^k`

`transfer.tex`, proof of Lemma `transfer-pp`: "Its coefficient sum is at most `7^k` before
dyadic subdivision. There are at most `(3L)^m` boxes."

* `dyadicIndex N`: the dyadic indices `i` with `2^i ≤ 2N` (`Finset.range (Nat.log 2 (2N) + 1)`);
  every `1 ≤ n ≤ 2N` lies in a box `[2^i, 2^{i+1})` with `i` in it (`mem_dyadic_box`).
* `card_dyadicIndex_le`: `#dyadicIndex N ≤ 3 log N` for `N ≥ 4`.
* `card_boxes_le`: the `m`-fold boxes number at most `(3 log N)^m`.
* `coeff_sum_pow`: `∑_{J : Fin k → Fin 3} ∏_i C(3, J i + 1) = 7^k`.
-/

namespace GoldbachBelowTwo.Distribution.WP57

/-- Dyadic indices for integers `1 ≤ n ≤ 2N`. -/
def dyadicIndex (N : ℕ) : Finset ℕ := Finset.range (Nat.log 2 (2 * N) + 1)

theorem mem_dyadic_box {N n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 2 * N) :
    Nat.log 2 n ∈ dyadicIndex N ∧ 2 ^ Nat.log 2 n ≤ n ∧ n < 2 ^ (Nat.log 2 n + 1) := by
  refine ⟨?_, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) n⟩
  simp only [dyadicIndex, Finset.mem_range]
  exact Nat.lt_succ_of_le (Nat.log_mono_right h2)

theorem card_dyadicIndex_le {N : ℕ} (hN : 4 ≤ N) :
    ((dyadicIndex N).card : ℝ) ≤ 3 * Real.log N := by
  simp only [dyadicIndex, Finset.card_range]
  have hN0 : 0 < N := by omega
  have hlog2N : Nat.log 2 (2 * N) = Nat.log 2 N + 1 := by
    rw [mul_comm, Nat.log_mul_base (by norm_num) (by omega)]
  rw [hlog2N]
  -- 2^{log₂ N} ≤ N, so log₂ N · log 2 ≤ log N
  have hpow : ((2 : ℝ) ^ Nat.log 2 N) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hl : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log N := by
    have := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at this
  have hlog2 : 0.69 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlogN : Real.log 4 ≤ Real.log N :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hk : (Nat.log 2 N : ℝ) ≤ Real.log N / Real.log 2 := by
    rw [le_div_iff₀ (by linarith)]; exact hl
  have : Real.log N / Real.log 2 ≤ Real.log N / 0.69 :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) hlog2.le
  push_cast
  nlinarith

/-- The number of `m`-dimensional dyadic boxes is at most `(3L)^m`. -/
theorem card_boxes_le {N : ℕ} (hN : 4 ≤ N) (m : ℕ) :
    ((Fintype.piFinset (fun _ : Fin m => dyadicIndex N)).card : ℝ) ≤ (3 * Real.log N) ^ m := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (card_dyadicIndex_le hN) m

/-- The coefficient sum of the `k`-fold order-3 Heath–Brown expansion is `7^k`. -/
theorem coeff_sum_pow (k : ℕ) :
    ∑ J ∈ Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (Fin 3))),
      ∏ i, Nat.choose 3 ((J i : ℕ) + 1) = 7 ^ k := by
  have := Finset.sum_prod_piFinset (ι := Fin k) (Finset.univ : Finset (Fin 3))
    (fun (_ : Fin k) (j : Fin 3) => Nat.choose 3 ((j : ℕ) + 1))
  rw [this]
  simp [Fin.sum_univ_three, Nat.choose]

end GoldbachBelowTwo.Distribution.WP57
