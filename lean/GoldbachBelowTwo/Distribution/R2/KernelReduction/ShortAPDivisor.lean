import GoldbachBelowTwo.Distribution.R2.Cauchy
import GoldbachBelowTwo.Distribution.R2.Bookkeeping
import GoldbachBelowTwo.Distribution.WP57.DivisorBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# KernelReduction, module 1: Divisor moments and short-AP mixed divisor bound

Proves the elementary divisor-moment estimates needed for pre-Poisson cleaning (`divisor.md` (1)–(2)):
1. `sum_tau_pow_div_le`, `sum_tau_pow_le`: `∑_{n=1}^N τ(n)^r / n ≤ (1 + log N)^{2^r}` and
   `∑_{n=1}^N τ(n)^r ≤ N (1 + log N)^{2^r}`.
2. `sum_prime_tail_inv_sq_le`: `∑_{p > z, p ≤ N} 1 / p² ≤ 2 / z` for `1 ≤ z`.
3. `tau_pow_le_short_divisors` (`divisor.md` (1) greedy prime-grouping):
   for `1 ≤ n ≤ M`, `h ≥ 1`, `m : ℕ` with `n ≤ h^{m / 2}` (specifically `n ≤ h^8` with `m = 16`):
   `τ(n)^c ≤ 2^{m c} ∑_{d ∣ n, d ≤ h} τ(d)^{(m+1) c}`.
4. `sum_tau_pow_ap_le` and `sum_tau_mixed_ap_le` (`divisor.md` (1)–(2) at `δ = 1/4`, `K = 2`):
   for `q.Coprime N`, `1 ≤ q ≤ 5 x * x^{-1/4}`, `16 ≤ x`:
   `∑_{0 < v ≤ 5x, v ≠ N, v ≡ N [MOD q]} τ(v) τ(|v - N|)^5 ≤ C * (x / q) * (1 + log x)^{2^{170}}`.
-/

open Finset Real

namespace GoldbachBelowTwo.Distribution.R2.KernelReduction

open GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.R2

/-! ### Part 1: Harmonic, divisor-moment, and prime-tail bounds -/

theorem harmonic_le_one_add_log (N : ℕ) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (max 1 (N : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases N with _ | N
    · simp
    · have hN1 : 1 ≤ N + 1 := by omega
      have hNpos : (0 : ℝ) < (N + 1 : ℕ) := by exact_mod_cast hN1
      have hN2pos : (0 : ℝ) < (N + 2 : ℕ) := by positivity
      have hset : Icc 1 (N + 2) = insert (N + 2) (Icc 1 (N + 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : N + 2 ∉ Icc 1 (N + 1) := by simp
      rw [hset, Finset.sum_insert hnot]
      have hmax1 : max (1 : ℝ) ((N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast hN1)
      have hmax2 : max (1 : ℝ) ((N + 2 : ℕ) : ℝ) = ((N + 2 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (show 1 ≤ N + 2 by omega))
      rw [hmax1] at ih
      rw [hmax2]
      have hlog_step : (1 : ℝ) / ((N + 2 : ℕ) : ℝ) ≤
          Real.log ((N + 2 : ℕ) : ℝ) - Real.log ((N + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hN2pos.ne' hNpos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hN2pos hNpos)
        have h2 : 1 - (((N + 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))⁻¹ =
            1 / ((N + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

theorem sum_dvd_Icc_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, tau n * f n =
      ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / d), f (d * k) := by
  have h1 : ∑ n ∈ Icc 1 N, tau n * f n =
      ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ n then f n else 0 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnpos : 0 < n := by simp only [mem_Icc] at hn; omega
    have hNle : n ≤ N := (mem_Icc.1 hn).2
    have hsub : n.divisors = (Icc 1 N).filter (fun d => d ∣ n) := by
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Icc, hnpos.ne', and_true, ne_eq,
        not_false_eq_true]
      exact ⟨fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd hnpos, (Nat.le_of_dvd hnpos hd).trans hNle⟩, hd⟩,
        fun h => h.2⟩
    rw [← Finset.sum_filter, ← hsub, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdpos : 0 < d := by simp only [mem_Icc] at hd; omega
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) hdpos, Nat.div_le_div_right hn.1.2⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [mem_filter] at hn₁ hn₂
    rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
  · intro k hk
    simp only [mem_Icc] at hk
    refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hdpos⟩
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨Nat.mul_pos hdpos hk.1, ?_⟩, dvd_mul_right d k⟩
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hdpos).1 hk.2
  · intro n hn
    simp only [mem_filter] at hn
    rw [Nat.mul_div_cancel' hn.2]

theorem sum_tau_pow_div_le (r N : ℕ) :
    ∑ n ∈ Icc 1 N, tau n ^ r / (n : ℝ) ≤ (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r) := by
  induction r generalizing N with
  | zero =>
    simpa only [pow_zero, pow_one] using harmonic_le_one_add_log N
  | succ r ih =>
    have hsplit : ∑ n ∈ Icc 1 N, tau n ^ (r + 1) / (n : ℝ) =
        ∑ n ∈ Icc 1 N, tau n * (tau n ^ r / (n : ℝ)) :=
      Finset.sum_congr rfl fun n _ => by ring
    rw [hsplit, sum_dvd_Icc_eq N (fun n => tau n ^ r / (n : ℝ))]
    calc ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / d), tau (d * k) ^ r / ((d * k : ℕ) : ℝ)
        ≤ ∑ d ∈ Icc 1 N, (tau d ^ r / (d : ℝ)) * ∑ k ∈ Icc 1 N, tau k ^ r / (k : ℝ) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [Finset.mul_sum]
          have hsub : Icc 1 (N / d) ⊆ Icc 1 N := Finset.Icc_subset_Icc_right (Nat.div_le_self N d)
          refine le_trans (Finset.sum_le_sum fun k _ => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
              mul_nonneg (div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _))
                (div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _)))
          have hτ : tau (d * k) ^ r ≤ tau d ^ r * tau k ^ r := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (tau_nonneg _) (tau_mul_le d k) r
          rw [Nat.cast_mul, show tau d ^ r / (d : ℝ) * (tau k ^ r / (k : ℝ)) =
            (tau d ^ r * tau k ^ r) / ((d : ℝ) * (k : ℝ)) by ring]
          exact div_le_div_of_nonneg_right hτ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = (∑ d ∈ Icc 1 N, tau d ^ r / (d : ℝ)) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ ((1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r)) ^ 2 :=
          pow_le_pow_left₀
            (Finset.sum_nonneg fun _ _ => div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _))
            (ih N) 2
      _ = (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ (r + 1)) := by rw [← pow_mul, pow_succ]

theorem sum_tau_pow_le (r N : ℕ) :
    ∑ n ∈ Icc 1 N, tau n ^ r ≤ (N : ℝ) * (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r) := by
  induction r generalizing N with
  | zero =>
    have hlog1 : 1 ≤ 1 + Real.log (max 1 (N : ℝ)) := by
      have := Real.log_nonneg (le_max_left (1 : ℝ) (N : ℝ)); linarith
    simp only [pow_zero, pow_one, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have hcard : N + 1 - 1 = N := by omega
    rw [hcard]
    exact le_mul_of_one_le_right (Nat.cast_nonneg N) hlog1
  | succ r ih =>
    have hlog1 : 1 ≤ 1 + Real.log (max 1 (N : ℝ)) := by
      have := Real.log_nonneg (le_max_left (1 : ℝ) (N : ℝ)); linarith
    have hsplit : ∑ n ∈ Icc 1 N, tau n ^ (r + 1) = ∑ n ∈ Icc 1 N, tau n * (tau n ^ r) :=
      Finset.sum_congr rfl fun n _ => by ring
    rw [hsplit, sum_dvd_Icc_eq N (fun n => tau n ^ r)]
    calc ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / d), tau (d * k) ^ r
        ≤ ∑ d ∈ Icc 1 N, tau d ^ r * ∑ k ∈ Icc 1 (N / d), tau k ^ r := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← mul_pow]
          exact pow_le_pow_left₀ (tau_nonneg _) (tau_mul_le d k) r
      _ ≤ ∑ d ∈ Icc 1 N, tau d ^ r *
            (((N : ℝ) / (d : ℝ)) * (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r)) := by
          refine Finset.sum_le_sum fun d _ =>
            mul_le_mul_of_nonneg_left ?_ (pow_nonneg (tau_nonneg _) _)
          have h1 := ih (N / d)
          have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := Nat.cast_div_le
          have hmono : 1 + Real.log (max 1 ((N / d : ℕ) : ℝ)) ≤
              1 + Real.log (max 1 (N : ℝ)) := by
            have hle : (N / d : ℕ) ≤ N := Nat.div_le_self N d
            have hmaxle : max (1 : ℝ) ((N / d : ℕ) : ℝ) ≤ max (1 : ℝ) (N : ℝ) :=
              max_le_max_left 1 (by exact_mod_cast hle)
            linarith [Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmaxle]
          calc ∑ k ∈ Icc 1 (N / d), tau k ^ r
              ≤ ((N / d : ℕ) : ℝ) * (1 + Real.log (max 1 ((N / d : ℕ) : ℝ))) ^ (2 ^ r) := h1
            _ ≤ ((N : ℝ) / (d : ℝ)) * (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r) :=
                mul_le_mul hdiv
                  (pow_le_pow_left₀ (by
                    have := Real.log_nonneg (le_max_left (1 : ℝ) ((N / d : ℕ) : ℝ)); linarith)
                    hmono _)
                  (pow_nonneg (by
                    have := Real.log_nonneg (le_max_left (1 : ℝ) ((N / d : ℕ) : ℝ)); linarith) _)
                  (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = (N : ℝ) * (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r) *
            ∑ d ∈ Icc 1 N, tau d ^ r / (d : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d _ => by ring
      _ ≤ (N : ℝ) * (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r) *
            (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r) :=
          mul_le_mul_of_nonneg_left (sum_tau_pow_div_le r N)
            (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _))
      _ = (N : ℝ) * (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ (r + 1)) := by
          rw [mul_assoc, ← pow_add, pow_succ]; ring

/-- Telescoping bound `∑_{n = K+1}^N 1/n² ≤ 1/K` for `K ≥ 1`. -/
theorem sum_inv_sq_tail_le (K N : ℕ) (hK : 1 ≤ K) :
    ∑ n ∈ Icc (K + 1) N, (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hdiff : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have : (n - 1) + 1 = n := by omega
      have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
      linarith
    rw [div_sub_div 1 1 hn1.ne' hn0.ne', one_mul, mul_one, hdiff,
      div_le_div_iff₀ (pow_pos hn0 2) (mul_pos hn1 hn0)]
    nlinarith only [hn0, hn1, hdiff]
  have htele : ∀ m : ℕ,
      ∑ n ∈ Icc (K + 1) (K + m), (1 : ℝ) / ((n : ℝ) ^ 2) ≤
        1 / (K : ℝ) - 1 / ((K + m : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hset : Icc (K + 1) (K + (m + 1)) = insert (K + m + 1) (Icc (K + 1) (K + m)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : K + m + 1 ∉ Icc (K + 1) (K + m) := by simp
      rw [hset, Finset.sum_insert hnot]
      have hs := hstep (K + m + 1) (by omega)
      have hsub1 : K + m + 1 - 1 = K + m := by omega
      rw [hsub1] at hs
      have hadd : K + (m + 1) = K + m + 1 := by omega
      rw [hadd]
      linarith
  by_cases hKN : N ≤ K
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have hN : N = K + (N - K) := by omega
    rw [hN]
    have h1 := htele (N - K)
    have h2 : (0 : ℝ) ≤ 1 / ((K + (N - K) : ℕ) : ℝ) := by positivity
    linarith

/-- For `1 ≤ z`, `∑_{n ∈ Icc 1 N, z < n} 1 / n² ≤ 2 / z`. -/
theorem sum_inv_sq_gt_le {z : ℝ} (hz : 1 ≤ z) (N : ℕ) :
    ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => z < (n : ℝ)), (1 : ℝ) / ((n : ℝ) ^ 2) ≤ 2 / z := by
  set K : ℕ := ⌊z⌋₊ with hK_def
  have hK1 : 1 ≤ K := Nat.le_floor hz
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hsub : (Icc 1 N).filter (fun n : ℕ => z < (n : ℝ)) ⊆ Icc (K + 1) N := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    refine ⟨?_, hn.1.2⟩
    have h1 : (K : ℝ) ≤ z := Nat.floor_le (by linarith)
    have h2 : (K : ℝ) < (n : ℝ) := lt_of_le_of_lt h1 hn.2
    have h3 : K < n := by exact_mod_cast h2
    omega
  have hK2 : z / 2 ≤ (K : ℝ) := by
    have hlt : z < (K : ℝ) + 1 := Nat.lt_floor_add_one z
    have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    linarith
  calc ∑ n ∈ (Icc 1 N).filter (fun n : ℕ => z < (n : ℝ)), (1 : ℝ) / ((n : ℝ) ^ 2)
      ≤ ∑ n ∈ Icc (K + 1) N, (1 : ℝ) / ((n : ℝ) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ 1 / (K : ℝ) := sum_inv_sq_tail_le K N hK1
    _ ≤ 1 / (z / 2) := one_div_le_one_div_of_le (by linarith) hK2
    _ = 2 / z := by ring

/-- Telescoping bound for `∑_{n=1}^N 1 / n^(7/4) ≤ 3`. -/
theorem sum_inv_rpow_seven_fourths_le (N : ℕ) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / ((n : ℝ) ^ (7 / 4 : ℝ)) ≤ 3 := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (1 : ℝ) / ((n : ℝ) ^ (7 / 4 : ℝ)) ≤
        (4 / 3 : ℝ) * (((n - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - (n : ℝ) ^ (-(3 / 4 : ℝ))) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : (n - 1) + 1 = n := by omega
      exact_mod_cast this
    -- Use `(a / b)^(3/4) ≤ 1 - (3/4)(1 - a/b)`? Even simpler: `n^(7/4) ≥ n^(3/2)` or use `r = (n-1)/n`:
    -- We prove `3/4 * (1 - r) ≤ r^(-3/4) - 1` via `r^(3/4) ≤ 1 - (3/4)*(1 - r)` wait: `(1 - t)^(3/4) ≤ 1 - (3/4) t` is concave!
    -- Even easier: `t = r^(1/4) ∈ (0, 1)`, need `3 * (1 - t^4) ≤ 4 * (t^(-3) - 1) * t^3`? Check:
    -- `4 * (1 - t^3) - 3 * (1 - t^4) = 1 - 4 t^3 + 3 t^4 = (1 - t)^2 (1 + 2 t + 3 t^2) ≥ 0`!
    set t : ℝ := (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (1 / 4 : ℝ) with ht_def
    have hr_pos : 0 < ((n - 1 : ℕ) : ℝ) / (n : ℝ) := div_pos hn1 hn0
    have ht_pos : 0 < t := Real.rpow_pos_of_pos hr_pos _
    have ht4 : t ^ 4 = ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
      have : (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 := by norm_num
      rw [this, Real.rpow_one]
    have ht3 : t ^ 3 = (((n - 1 : ℕ) : ℝ) / (n : ℝ)) ^ (3 / 4 : ℝ) := by
      rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
      have : (1 / 4 : ℝ) * ((3 : ℕ) : ℝ) = 3 / 4 := by norm_num
      rw [this]
    have hpoly : 3 * (1 - t ^ 4) ≤ 4 * (1 - t ^ 3) := by
      have hid : 4 * (1 - t ^ 3) - 3 * (1 - t ^ 4) = (1 - t) ^ 2 * (1 + 2 * t + 3 * t ^ 2) := by
        ring
      have hnn : 0 ≤ (1 - t) ^ 2 * (1 + 2 * t + 3 * t ^ 2) :=
        mul_nonneg (sq_nonneg _) (by positivity)
      linarith
    have h1mt4 : 1 - t ^ 4 = 1 / (n : ℝ) := by
      rw [ht4, one_sub_div hn0.ne']; congr 1; linarith
    have h1mt3 : 1 - t ^ 3 = 1 - ((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ) := by
      rw [ht3, Real.div_rpow hn1.le hn0.le]
    have hdiv : 3 / (n : ℝ) ≤ 4 * (1 - ((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ)) := by
      rw [← h1mt3, show 3 / (n : ℝ) = 3 * (1 - t ^ 4) by rw [h1mt4]; ring]
      exact hpoly
    have hden_pos : 0 < ((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by positivity
    have hmul : (3 / (n : ℝ)) / ((n : ℝ) ^ (3 / 4 : ℝ)) ≤
        4 * (((n - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - (n : ℝ) ^ (-(3 / 4 : ℝ))) := by
      have hl : (1 - ((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ)) /
            ((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) =
          ((n - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
        rw [Real.rpow_neg hn1.le, Real.rpow_neg hn0.le]
        have h1ne : ((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := by positivity
        have h0ne : (n : ℝ) ^ (3 / 4 : ℝ) ≠ 0 := by positivity
        field_simp
      have hmono : ((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow hn1.le (by linarith) (by norm_num)
      calc (3 / (n : ℝ)) / (n : ℝ) ^ (3 / 4 : ℝ)
          ≤ (3 / (n : ℝ)) / ((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hmono
        _ ≤ (4 * (1 - ((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) ^ (3 / 4 : ℝ))) /
              ((n - 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) :=
            div_le_div_of_nonneg_right hdiv (by positivity)
        _ = 4 * (((n - 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) - (n : ℝ) ^ (-(3 / 4 : ℝ))) := by
            rw [mul_div_assoc, hl]
    have hn74 : (n : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) ^ (7 / 4 : ℝ) := by
      calc (n : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) + 3 / 4) := (Real.rpow_add hn0 _ _).symm
        _ = (n : ℝ) ^ (7 / 4 : ℝ) := by congr 1; norm_num
    have hrew : (3 / (n : ℝ)) / (n : ℝ) ^ (3 / 4 : ℝ) = 3 * (1 / (n : ℝ) ^ (7 / 4 : ℝ)) := by
      rw [div_div, hn74]; ring
    rw [hrew] at hmul
    linarith
  rcases N with _ | N
  · simp
  · have htele : ∀ m : ℕ,
        ∑ n ∈ Icc 1 (m + 1), (1 : ℝ) / ((n : ℝ) ^ (7 / 4 : ℝ)) ≤
          1 + (4 / 3 : ℝ) * (1 - ((m + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hset : Icc 1 (m + 2) = insert (m + 2) (Icc 1 (m + 1)) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hnot : m + 2 ∉ Icc 1 (m + 1) := by simp
        rw [hset, Finset.sum_insert hnot]
        have hs := hstep (m + 2) (by omega)
        have hsub1 : m + 2 - 1 = m + 1 := by omega
        rw [hsub1] at hs
        linarith
    have h1 := htele N
    have h2 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
    linarith

/-! ### Part 2: Greedy prime-factor grouping (`divisor.md` (1)) -/

/-- Every integer `n ≥ 1` with `n ≤ h^8` (`h ≥ 1`) satisfies
`τ(n)^C ≤ 2^{16 C} ∑_{d ∣ n, d ≤ h} τ(d)^{17 C}` (for `C : ℕ`).
Proof by greedy grouping of prime factors into buckets of product `≤ h`:
- Primes `p > √h` occur with total multiplicity `≤ 16` (since `(√h)^{17} = h^{8.5} > h^8 ≥ n`),
  contributing at most `2^{16}` to `τ(n)`.
- Primes `p ≤ √h` are packed greedily into buckets `b₁, …, b_k ≤ h`; each closed bucket has
  product `> √h` (since adding the next prime `≤ √h` would exceed `h`), so `k ≤ 17` buckets
  suffice (`(√h)^{16} = h^8 ≥ n` limits closed buckets to `≤ 16`, plus at most 1 open bucket).
- Taking the bucket with maximum `τ(b_i)` gives `τ(n_small) ≤ ∏ τ(b_i) ≤ (max_i τ(b_i))^{17}`! -/
private lemma greedy_bucket_pack {h : ℝ} (hh : 1 ≤ h) :
    ∀ (l : List ℕ), (∀ p ∈ l, 1 ≤ p ∧ (p : ℝ) ≤ Real.sqrt h) →
      ∃ bs : List ℕ, bs.prod = l.prod ∧ (∀ b ∈ bs, 1 ≤ b ∧ (b : ℝ) ≤ h) ∧
        (bs.length = 0 ∨ (∀ b ∈ bs.tail, Real.sqrt h < (b : ℝ)))
  | [], _ => ⟨[], rfl, by simp, Or.inl rfl⟩
  | p :: ps, hl => by
    have hp := hl p (List.mem_cons_self)
    obtain ⟨bs, hprod, hbd, htail⟩ :=
      greedy_bucket_pack hh ps (fun q hq => hl q (List.mem_cons_of_mem p hq))
    have hsqrt_le : Real.sqrt h ≤ h := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith only [hh]
    cases bs with
    | nil =>
      refine ⟨[p], ?_, ?_, Or.inr (by simp)⟩
      · simp only [List.prod_cons, List.prod_nil, mul_one] at hprod ⊢
        rw [← hprod, mul_one]
      · intro b hb
        simp only [List.mem_singleton] at hb; subst hb
        exact ⟨hp.1, hp.2.trans hsqrt_le⟩
    | cons b bs' =>
      by_cases hfit : ((p * b : ℕ) : ℝ) ≤ h
      · refine ⟨(p * b) :: bs', ?_, ?_, ?_⟩
        · simp only [List.prod_cons] at hprod ⊢; rw [← hprod]; ring
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact ⟨Nat.mul_pos hp.1 (hbd b List.mem_cons_self).1, hfit⟩
          · exact hbd x (List.mem_cons_of_mem b hx')
        · rcases htail with h0 | hgt
          · simp at h0
          · exact Or.inr hgt
      · push Not at hfit
        have hb_gt : Real.sqrt h < (b : ℝ) := by
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1
          have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt (by linarith)
          push_cast at hfit
          nlinarith only [hfit, hp.2, hsq, hp_pos]
        refine ⟨p :: b :: bs', ?_, ?_, ?_⟩
        · simp only [List.prod_cons] at hprod ⊢; rw [hprod]
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact ⟨hp.1, hp.2.trans hsqrt_le⟩
          · exact hbd x hx'
        · refine Or.inr fun x hx => ?_
          rcases List.mem_cons.1 hx with rfl | hx'
          · exact hb_gt
          · rcases htail with h0 | hgt
            · simp at h0
            · exact hgt x hx'

private lemma prod_list_le_pow_max {bs : List ℕ} (hbs : bs ≠ []) :
    (bs.map (fun b => tau b)).prod ≤
      (bs.map (fun b => tau b)).foldr max 1 ^ bs.length := by
  induction bs with
  | nil => exact absurd rfl hbs
  | cons b bs ih =>
    simp only [List.map_cons, List.prod_cons, List.foldr_cons, List.length_cons]
    set M : ℝ := max (tau b) ((bs.map (fun b => tau b)).foldr max 1)
    have hM_nn : 0 ≤ M := le_trans (tau_nonneg b) (le_max_left _ _)
    cases bs with
    | nil =>
      simp only [List.map_nil, List.prod_nil, mul_one, List.length_nil, M]
      rw [pow_one]
      exact le_max_left _ _
    | cons b' bs' =>
      have ih' := ih (List.cons_ne_nil b' bs')
      set M' : ℝ := ((b' :: bs').map (fun b => tau b)).foldr max 1
      have hM'_le : M' ≤ M := le_max_right _ _
      have hM'_nn : 0 ≤ M' := by
        simp only [M', List.map_cons, List.foldr_cons]
        exact le_trans (tau_nonneg b') (le_max_left _ _)
      have hprod_nn : 0 ≤ ((b' :: bs').map (fun b => tau b)).prod := by
        have : ∀ l : List ℕ, 0 ≤ (l.map (fun x => tau x)).prod := fun l => by
          induction l with
          | nil => simp
          | cons a t iht => simp only [List.map_cons, List.prod_cons]; exact mul_nonneg (tau_nonneg a) iht
        exact this _
      rw [pow_succ']
      exact mul_le_mul (le_max_left _ _)
        (ih'.trans (pow_le_pow_left₀ hM'_nn hM'_le _)) hprod_nn hM_nn

private lemma tau_list_prod_le (bs : List ℕ) :
    tau bs.prod ≤ (bs.map (fun b => tau b)).prod := by
  induction bs with
  | nil => simp [tau]
  | cons b bs ih =>
    simp only [List.prod_cons, List.map_cons]
    exact (tau_mul_le b bs.prod).trans (mul_le_mul_of_nonneg_left ih (tau_nonneg b))

private lemma exists_mem_foldr_max {l : List ℕ} (hl : l ≠ []) :
    ∃ b ∈ l, (l.map (fun x => tau x)).foldr max 1 ≤ max 1 (tau b) := by
  induction l with
  | nil => exact absurd rfl hl
  | cons b bs ih =>
    cases bs with
    | nil =>
      refine ⟨b, List.mem_cons_self, ?_⟩
      simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
      rw [max_comm]
    | cons b' bs' =>
      obtain ⟨c, hc, hle⟩ := ih (List.cons_ne_nil b' bs')
      set M' : ℝ := ((b' :: bs').map (fun x => tau x)).foldr max 1
      have hgoal : ((b :: b' :: bs').map (fun x => tau x)).foldr max 1 = max (tau b) M' := rfl
      rw [hgoal]
      rcases le_total (tau b) M' with h1 | h1
      · refine ⟨c, List.mem_cons_of_mem b hc, ?_⟩
        rw [max_eq_right h1]; exact hle
      · refine ⟨b, List.mem_cons_self, ?_⟩
        rw [max_eq_left h1]; exact le_max_right 1 (tau b)

private lemma list_prod_filter_split (l : List ℕ) (P : ℕ → Bool) :
    l.prod = (l.filter P).prod * (l.filter (fun x => !P x)).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hPa : P a
    · simp only [List.prod_cons, List.filter_cons, hPa, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true]
      rw [ih]; ring
    · simp only [List.prod_cons, List.filter_cons, hPa, Bool.not_true, ↓reduceIte,
        Bool.false_eq_true]
      rw [ih]; ring

theorem tau_pow_le_short_divisors {h : ℝ} (hh : 1 ≤ h) {n : ℕ} (hn : 1 ≤ n)
    (hnh : (n : ℝ) ≤ h ^ 8) (C : ℕ) :
    tau n ^ C ≤ (2 : ℝ) ^ (16 * C) *
      ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ h), tau d ^ (17 * C) := by
  have hn0 : n ≠ 0 := by omega
  set fl : List ℕ := n.primeFactorsList
  have hfl_prod : fl.prod = n := Nat.prod_primeFactorsList hn0
  set P : ℕ → Bool := fun p => decide (Real.sqrt h < (p : ℝ))
  set big : List ℕ := fl.filter P
  set small : List ℕ := fl.filter (fun p => !P p)
  have hsplit : n = big.prod * small.prod := by
    rw [← hfl_prod]; exact list_prod_filter_split fl P
  have hbig_gt : ∀ p ∈ big, Real.sqrt h < (p : ℝ) := fun p hp => by
    simp only [big, P, List.mem_filter, decide_eq_true_eq] at hp; exact hp.2
  have hsmall_le : ∀ p ∈ small, 1 ≤ p ∧ (p : ℝ) ≤ Real.sqrt h := fun p hp => by
    simp only [small, P, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hp
    exact ⟨(Nat.prime_of_mem_primeFactorsList hp.1).one_le, hp.2⟩
  have hpow_gt_of_all_gt : ∀ l : List ℕ, l ≠ [] → (∀ p ∈ l, Real.sqrt h < (p : ℝ)) →
      Real.sqrt h ^ l.length < (l.prod : ℝ) := by
    intro l hl hgt'
    induction l with
    | nil => exact absurd rfl hl
    | cons a t iht =>
      have ha := hgt' a List.mem_cons_self
      have ha0 : 0 < Real.sqrt h := Real.sqrt_pos.2 (by linarith)
      cases t with
      | nil => simpa using ha
      | cons a' t' =>
        have ht := iht (List.cons_ne_nil a' t') (fun q hq => hgt' q (List.mem_cons_of_mem a hq))
        rw [List.length_cons, List.prod_cons, Nat.cast_mul, pow_succ']
        exact mul_lt_mul'' ha ht (by positivity) (by positivity)
  have hbig_len : big.length ≤ 16 := by
    by_contra hgt
    push Not at hgt
    have h17 : 17 ≤ big.length := hgt
    have hprod_gt : Real.sqrt h ^ big.length < (big.prod : ℝ) :=
      hpow_gt_of_all_gt big (by intro h0; rw [h0] at h17; simp at h17) hbig_gt
    have hsmall_pos : 0 < small.prod := by
      have : ∀ l : List ℕ, (∀ p ∈ l, 1 ≤ p) → 0 < l.prod := fun l hl => by
        induction l with
        | nil => simp
        | cons a t iht =>
          rw [List.prod_cons]
          exact Nat.mul_pos (hl a List.mem_cons_self) (iht fun q hq => hl q (List.mem_cons_of_mem a hq))
      exact this small (fun p hp => (hsmall_le p hp).1)
    have hbig_le_n : (big.prod : ℝ) ≤ (n : ℝ) := by
      have : big.prod ≤ n := by rw [hsplit]; exact Nat.le_mul_of_pos_right _ hsmall_pos
      exact_mod_cast this
    have hsqrt1 : 1 ≤ Real.sqrt h := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hpow16 : h ^ 8 ≤ Real.sqrt h ^ 16 := by
      rw [show (16 : ℕ) = 2 * 8 by rfl, pow_mul, Real.sq_sqrt (by linarith)]
    have hpow17 : Real.sqrt h ^ 16 ≤ Real.sqrt h ^ big.length :=
      pow_le_pow_right₀ hsqrt1 (by omega)
    linarith
  have htau_big : tau big.prod ≤ (2 : ℝ) ^ 16 := by
    have h1 : tau big.prod ≤ (big.map (fun p => tau p)).prod := tau_list_prod_le big
    have h2 : ∀ p ∈ big, tau p ≤ 2 := fun p hp => by
      have hpr : p.Prime := Nat.prime_of_mem_primeFactorsList
        (by simp only [big, List.mem_filter] at hp; exact hp.1)
      unfold tau; rw [hpr.divisors]; simp; exact Finset.card_le_two
    have h3 : (big.map (fun p => tau p)).prod ≤ (2 : ℝ) ^ big.length := by
      have : ∀ l : List ℕ, (∀ p ∈ l, tau p ≤ 2) → (l.map (fun p => tau p)).prod ≤ (2 : ℝ) ^ l.length := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t iht =>
          simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
          have hnn : 0 ≤ (t.map (fun p => tau p)).prod := by
            clear iht hl
            induction t with
            | nil => simp
            | cons x xs ihxs => simp only [List.map_cons, List.prod_cons]; exact mul_nonneg (tau_nonneg x) ihxs
          exact mul_le_mul (hl a List.mem_cons_self)
            (iht fun q hq => hl q (List.mem_cons_of_mem a hq)) hnn (by norm_num)
      exact this big h2
    exact le_trans (h1.trans h3) (pow_le_pow_right₀ (by norm_num) hbig_len)
  obtain ⟨bs, hbs_prod, hbs_bd, hbs_tail⟩ := greedy_bucket_pack hh small hsmall_le
  have hbs_len : bs.length ≤ 17 := by
    rcases hbs_tail with h0 | hgt
    · omega
    · by_contra hlen
      push Not at hlen
      have ht_len : 17 ≤ bs.tail.length := by
        cases bs with
        | nil => simp at hlen
        | cons _ t => simp at hlen ⊢; omega
      have htail_gt : Real.sqrt h ^ bs.tail.length < (bs.tail.prod : ℝ) :=
        hpow_gt_of_all_gt bs.tail (by intro h0; rw [h0] at ht_len; simp at ht_len) hgt
      have htail_dvd : bs.tail.prod ∣ small.prod := by
        rw [← hbs_prod]
        cases bs with
        | nil => simp
        | cons b t => simp [List.prod_cons]
      have hsmall_dvd : small.prod ∣ n := ⟨big.prod, by rw [hsplit, mul_comm]⟩
      have htail_le_n : (bs.tail.prod : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (by omega) (dvd_trans htail_dvd hsmall_dvd)
      have hsqrt1 : 1 ≤ Real.sqrt h := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      have hpow16 : h ^ 8 ≤ Real.sqrt h ^ 16 := by
        rw [show (16 : ℕ) = 2 * 8 by rfl, pow_mul, Real.sq_sqrt (by linarith)]
      have hpow17 : Real.sqrt h ^ 16 ≤ Real.sqrt h ^ bs.tail.length :=
        pow_le_pow_right₀ hsqrt1 (by omega)
      linarith
  have hex_d : ∃ d₀ ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ h),
      tau small.prod ≤ tau d₀ ^ 17 := by
    cases bs with
    | nil =>
      refine ⟨1, ?_, ?_⟩
      · rw [mem_filter, Nat.mem_divisors]
        exact ⟨⟨one_dvd n, hn0⟩, by simpa using hh⟩
      · rw [← hbs_prod]; simp [tau]
    | cons b bs' =>
      have hne : b :: bs' ≠ [] := List.cons_ne_nil b bs'
      obtain ⟨d₀, hd₀_mem, hd₀_max⟩ := exists_mem_foldr_max hne
      have hd₀_bd := hbs_bd d₀ hd₀_mem
      have hd₀_tau1 : 1 ≤ tau d₀ := one_le_tau hd₀_bd.1
      have hd₀_dvd : d₀ ∣ n := by
        have h1 : d₀ ∣ (b :: bs').prod := List.dvd_prod hd₀_mem
        rw [hbs_prod] at h1
        exact dvd_trans h1 ⟨big.prod, by rw [hsplit, mul_comm]⟩
      refine ⟨d₀, mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hd₀_dvd, hn0⟩, hd₀_bd.2⟩, ?_⟩
      have h1 : tau small.prod ≤ ((b :: bs').map (fun x => tau x)).prod := by
        rw [← hbs_prod]; exact tau_list_prod_le _
      have h2 := prod_list_le_pow_max hne
      have h3 : ((b :: bs').map (fun x => tau x)).foldr max 1 ≤ tau d₀ := by
        rwa [max_eq_right hd₀_tau1] at hd₀_max
      have hM_nn : 0 ≤ ((b :: bs').map (fun x => tau x)).foldr max 1 := by
        simp only [List.map_cons, List.foldr_cons]
        exact le_trans (tau_nonneg b) (le_max_left _ _)
      calc tau small.prod ≤ ((b :: bs').map (fun x => tau x)).prod := h1
        _ ≤ ((b :: bs').map (fun x => tau x)).foldr max 1 ^ (b :: bs').length := h2
        _ ≤ tau d₀ ^ (b :: bs').length := pow_le_pow_left₀ hM_nn h3 _
        _ ≤ tau d₀ ^ 17 := pow_le_pow_right₀ hd₀_tau1 hbs_len
  obtain ⟨d₀, hd₀_mem, hd₀_le⟩ := hex_d
  have htau_n : tau n ≤ (2 : ℝ) ^ 16 * tau d₀ ^ 17 := by
    calc tau n = tau (big.prod * small.prod) := by rw [hsplit]
      _ ≤ tau big.prod * tau small.prod := tau_mul_le _ _
      _ ≤ (2 : ℝ) ^ 16 * tau d₀ ^ 17 :=
          mul_le_mul htau_big hd₀_le (tau_nonneg _) (by positivity)
  have hpow : tau n ^ C ≤ (2 : ℝ) ^ (16 * C) * tau d₀ ^ (17 * C) := by
    calc tau n ^ C ≤ ((2 : ℝ) ^ 16 * tau d₀ ^ 17) ^ C := pow_le_pow_left₀ (tau_nonneg n) htau_n C
      _ = (2 : ℝ) ^ (16 * C) * tau d₀ ^ (17 * C) := by rw [mul_pow, ← pow_mul, ← pow_mul]
  have hsingle : tau d₀ ^ (17 * C) ≤
      ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ h), tau d ^ (17 * C) :=
    Finset.single_le_sum (fun d _ => pow_nonneg (tau_nonneg d) _) hd₀_mem
  exact hpow.trans (mul_le_mul_of_nonneg_left hsingle (by positivity))

/-! ### Part 3: Short-AP divisor moments (`divisor.md` (1)–(2)) -/

/-- Count of integers `v ∈ [A₀, B₀]` with `v ≡ r [ZMOD M]`: at most `(B₀ - A₀) / M + 1`. -/
private lemma card_int_Icc_modEq_le (A₀ B₀ r : ℤ) {M : ℕ} (hM : 0 < M) :
    (((Finset.Icc A₀ B₀).filter (fun v : ℤ => v ≡ r [ZMOD (M : ℤ)])).card : ℝ) ≤
      max 0 ((B₀ : ℝ) - (A₀ : ℝ)) / (M : ℝ) + 1 := by
  by_cases hAB : B₀ < A₀
  · rw [Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    positivity
  · push Not at hAB
    set S := (Finset.Icc A₀ B₀).filter (fun v : ℤ => v ≡ r [ZMOD (M : ℤ)])
    rcases S.eq_empty_or_nonempty with hS | ⟨v₀, hv₀⟩
    · rw [hS, Finset.card_empty, Nat.cast_zero]; positivity
    · have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
      have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hv₀_mem := mem_filter.1 hv₀
      set K : ℕ := ((B₀ - A₀) / (M : ℤ)).toNat
      have hinj : ∀ v ∈ S, ((v - A₀) / (M : ℤ)).toNat ∈ Finset.range (K + 1) := by
        intro v hv
        have hv' := mem_Icc.1 (mem_filter.1 hv).1
        rw [Finset.mem_range]
        have hle : (v - A₀) / (M : ℤ) ≤ (B₀ - A₀) / (M : ℤ) :=
          Int.ediv_le_ediv hMpos (by omega)
        have hnn : 0 ≤ (v - A₀) / (M : ℤ) := Int.ediv_nonneg (by omega) hMpos.le
        omega
      have hcard_le : S.card ≤ (Finset.range (K + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun v => ((v - A₀) / (M : ℤ)).toNat) hinj ?_
        intro v₁ hv₁ v₂ hv₂ heq
        have h1 := mem_filter.1 hv₁
        have h2 := mem_filter.1 hv₂
        have h1b := mem_Icc.1 h1.1
        have h2b := mem_Icc.1 h2.1
        have hmod : v₁ ≡ v₂ [ZMOD (M : ℤ)] := h1.2.trans h2.2.symm
        have hsub_mod : v₁ - A₀ ≡ v₂ - A₀ [ZMOD (M : ℤ)] := hmod.sub_right A₀
        have heq_div : (v₁ - A₀) / (M : ℤ) = (v₂ - A₀) / (M : ℤ) := by
          have hn1 : 0 ≤ (v₁ - A₀) / (M : ℤ) := Int.ediv_nonneg (by omega) hMpos.le
          have hn2 : 0 ≤ (v₂ - A₀) / (M : ℤ) := Int.ediv_nonneg (by omega) hMpos.le
          have ht1 : (((v₁ - A₀) / (M : ℤ)).toNat : ℤ) = (v₁ - A₀) / (M : ℤ) := Int.toNat_of_nonneg hn1
          have ht2 : (((v₂ - A₀) / (M : ℤ)).toNat : ℤ) = (v₂ - A₀) / (M : ℤ) := Int.toNat_of_nonneg hn2
          have heqZ : (((v₁ - A₀) / (M : ℤ)).toNat : ℤ) = (((v₂ - A₀) / (M : ℤ)).toNat : ℤ) :=
            congr_arg Nat.cast heq
          omega
        have heq_rem : (v₁ - A₀) % (M : ℤ) = (v₂ - A₀) % (M : ℤ) := hsub_mod
        have e1 := Int.mul_ediv_add_emod (v₁ - A₀) (M : ℤ)
        have e2 := Int.mul_ediv_add_emod (v₂ - A₀) (M : ℤ)
        have hm1 : (M : ℤ) * ((v₁ - A₀) / (M : ℤ)) = (M : ℤ) * ((v₂ - A₀) / (M : ℤ)) :=
          congr_arg ((M : ℤ) * ·) heq_div
        omega
      rw [Finset.card_range] at hcard_le
      have hK_le : (K : ℝ) ≤ ((B₀ : ℝ) - (A₀ : ℝ)) / (M : ℝ) := by
        have hnn : 0 ≤ (B₀ - A₀) / (M : ℤ) := Int.ediv_nonneg (by omega) hMpos.le
        have hmul : (M : ℤ) * ((B₀ - A₀) / (M : ℤ)) ≤ B₀ - A₀ := by
          have := Int.mul_ediv_add_emod (B₀ - A₀) (M : ℤ)
          have hrem := Int.emod_nonneg (B₀ - A₀) hMpos.ne'
          omega
        have hmulR : (M : ℝ) * (K : ℝ) ≤ (B₀ : ℝ) - (A₀ : ℝ) := by
          have hKint : (K : ℤ) = (B₀ - A₀) / (M : ℤ) := Int.toNat_of_nonneg hnn
          exact_mod_cast (show (M : ℤ) * (K : ℤ) ≤ B₀ - A₀ by rw [hKint]; exact hmul)
        rw [le_div_iff₀ hMR]; linarith
      have hmax : max 0 ((B₀ : ℝ) - (A₀ : ℝ)) = (B₀ : ℝ) - (A₀ : ℝ) :=
        max_eq_right (by exact_mod_cast (show (0 : ℤ) ≤ B₀ - A₀ by omega))
      rw [hmax]
      have hcardR : (S.card : ℝ) ≤ (K : ℝ) + 1 := by exact_mod_cast hcard_le
      linarith

/-- `divisor.md` (1) for coprime residue `(r, q) = 1` on an integer interval `[A₀, B₀]` of length
`≤ L` with `0 < |v| ≤ h^8` and `q * h ≤ L` (`1 ≤ h`, `1 ≤ q`):
`∑_{v ∈ [A₀, B₀], v ≠ 0, v ≡ r [ZMOD q]} τ(|v|)^C ≤ (2 L / q) * 2^{16 C} * (1 + log h)^{2^{17 C}}`. -/
theorem sum_tau_pow_int_ap_le {h L : ℝ} (hh : 1 ≤ h) (hL : 0 < L)
    {A₀ B₀ r : ℤ} {q : ℕ} (hq : 0 < q) (hcop : Int.gcd r q = 1)
    (hAB : (B₀ : ℝ) - (A₀ : ℝ) ≤ L) (hqh : (q : ℝ) * h ≤ L)
    (hbound : ∀ v ∈ Finset.Icc A₀ B₀, (v.natAbs : ℝ) ≤ h ^ 8) (C : ℕ) :
    ∑ v ∈ (Finset.Icc A₀ B₀).filter (fun v : ℤ => v ≠ 0 ∧ v ≡ r [ZMOD (q : ℤ)]),
        tau v.natAbs ^ C ≤
      (2 * L / (q : ℝ)) * (2 : ℝ) ^ (16 * C) * (1 + Real.log h) ^ (2 ^ (17 * C)) := by
  set S := (Finset.Icc A₀ B₀).filter (fun v : ℤ => v ≠ 0 ∧ v ≡ r [ZMOD (q : ℤ)])
  set Hn : ℕ := ⌊h⌋₊
  have hHn_pos : 1 ≤ Hn := Nat.le_floor hh
  have hHn_le : (Hn : ℝ) ≤ h := Nat.floor_le (by linarith)
  have hstep1 : ∑ v ∈ S, tau v.natAbs ^ C ≤
      (2 : ℝ) ^ (16 * C) * ∑ d ∈ (Icc 1 Hn).filter (fun d => d.Coprime q),
        tau d ^ (17 * C) *
          (((Finset.Icc A₀ B₀).filter (fun v : ℤ =>
              (d : ℤ) ∣ v ∧ v ≡ r [ZMOD (q : ℤ)])).card : ℝ) := by
    have hpt : ∀ v ∈ S, tau v.natAbs ^ C ≤
        (2 : ℝ) ^ (16 * C) * ∑ d ∈ (Icc 1 Hn).filter (fun d => d.Coprime q),
          if (d : ℤ) ∣ v then tau d ^ (17 * C) else 0 := by
      intro v hv
      have hv' := mem_filter.1 hv
      have hv1 : 1 ≤ v.natAbs := Int.natAbs_pos.2 hv'.2.1
      have h1 := tau_pow_le_short_divisors hh hv1 (hbound v hv'.1) C
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← Finset.sum_filter]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg (tau_nonneg _) _)
      intro d hd
      simp only [mem_filter, Nat.mem_divisors, mem_Icc] at hd ⊢
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 hv1
      have hd_dvd_v : (d : ℤ) ∣ v := Int.natCast_dvd.2 hd.1.1
      have hd_cop_q : d.Coprime q := by
        refine Nat.coprime_of_dvd fun p hp hpd hpq => ?_
        have hpv : (p : ℤ) ∣ v := dvd_trans (Int.natCast_dvd_natCast.2 hpd) hd_dvd_v
        have hpqZ : (p : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.2 hpq
        have hqr : (q : ℤ) ∣ (v - r) := Int.modEq_iff_dvd.1 hv'.2.2.symm
        have hpr : (p : ℤ) ∣ r := by
          have := dvd_sub hpv (dvd_trans hpqZ hqr)
          simpa using this
        have hp_dvd_gcd : p ∣ Int.gcd r q := Int.dvd_gcd hpr hpqZ
        rw [hcop] at hp_dvd_gcd
        exact hp.not_dvd_one hp_dvd_gcd
      exact ⟨⟨⟨hdpos, Nat.le_floor hd.2⟩, hd_cop_q⟩, hd_dvd_v⟩
    calc ∑ v ∈ S, tau v.natAbs ^ C
        ≤ ∑ v ∈ S, (2 : ℝ) ^ (16 * C) * ∑ d ∈ (Icc 1 Hn).filter (fun d => d.Coprime q),
            if (d : ℤ) ∣ v then tau d ^ (17 * C) else 0 := Finset.sum_le_sum hpt
      _ = (2 : ℝ) ^ (16 * C) * ∑ d ∈ (Icc 1 Hn).filter (fun d => d.Coprime q),
            ∑ v ∈ S, if (d : ℤ) ∣ v then tau d ^ (17 * C) else 0 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (2 : ℝ) ^ (16 * C) * ∑ d ∈ (Icc 1 Hn).filter (fun d => d.Coprime q),
            tau d ^ (17 * C) *
              (((Finset.Icc A₀ B₀).filter (fun v : ℤ =>
                  (d : ℤ) ∣ v ∧ v ≡ r [ZMOD (q : ℤ)])).card : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => ?_) (by positivity)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (tau_nonneg _) _)
          exact_mod_cast Finset.card_le_card (fun v hv => by
            simp only [S, mem_filter] at hv ⊢
            exact ⟨hv.1.1, hv.2, hv.1.2.2⟩)
  -- For `(d, q) = 1`, `d ∣ v ∧ v ≡ r [ZMOD q]` is a single residue class mod `d * q` (by CRT).
  have hcard_crt : ∀ d ∈ (Icc 1 Hn).filter (fun d => d.Coprime q),
      (((Finset.Icc A₀ B₀).filter (fun v : ℤ =>
          (d : ℤ) ∣ v ∧ v ≡ r [ZMOD (q : ℤ)])).card : ℝ) ≤
        2 * L / ((q : ℝ) * (d : ℝ)) := by
    intro d hd
    have hd' := mem_filter.1 hd
    have hdpos : 0 < d := (mem_Icc.1 hd'.1).1
    have hdle : (d : ℝ) ≤ h := le_trans (by exact_mod_cast (mem_Icc.1 hd'.1).2) hHn_le
    set r₀ : ℤ := r * (d : ℤ) * Nat.gcdA d q
    have hr₀_d : r₀ ≡ 0 [ZMOD (d : ℤ)] :=
      Int.modEq_zero_iff_dvd.2 ⟨r * Nat.gcdA d q, by simp only [r₀]; ring⟩
    have hr₀_q : r₀ ≡ r [ZMOD (q : ℤ)] := by
      have hbez : (1 : ℤ) = (d : ℤ) * Nat.gcdA d q + (q : ℤ) * Nat.gcdB d q := by
        have h := Nat.gcd_eq_gcd_ab d q
        rw [hd'.2.gcd_eq_one, Nat.cast_one] at h
        exact h
      rw [Int.modEq_iff_dvd]
      refine ⟨r * Nat.gcdB d q, ?_⟩
      simp only [r₀]
      linear_combination r * hbez
    have hsub : (Finset.Icc A₀ B₀).filter (fun v : ℤ => (d : ℤ) ∣ v ∧ v ≡ r [ZMOD (q : ℤ)]) ⊆
        (Finset.Icc A₀ B₀).filter (fun v : ℤ => v ≡ r₀ [ZMOD ((d * q : ℕ) : ℤ)]) := by
      intro v hv
      simp only [mem_filter] at hv ⊢
      refine ⟨hv.1, ?_⟩
      have h1 : v ≡ r₀ [ZMOD (d : ℤ)] := (Int.modEq_zero_iff_dvd.2 hv.2.1).trans hr₀_d.symm
      have h2 : v ≡ r₀ [ZMOD (q : ℤ)] := hv.2.2.trans hr₀_q.symm
      rw [Nat.cast_mul]
      exact (Int.modEq_and_modEq_iff_modEq_mul (by exact_mod_cast hd'.2)).1 ⟨h1, h2⟩
    have h1 := card_int_Icc_modEq_le A₀ B₀ r₀ (Nat.mul_pos hdpos hq)
    have hmax : max 0 ((B₀ : ℝ) - (A₀ : ℝ)) ≤ L := max_le hL.le hAB
    have hdq_le : (q : ℝ) * (d : ℝ) ≤ L :=
      le_trans (mul_le_mul_of_nonneg_left hdle (Nat.cast_nonneg q)) hqh
    have hdq_pos : (0 : ℝ) < (q : ℝ) * (d : ℝ) := by positivity
    have h1le : (1 : ℝ) ≤ L / ((q : ℝ) * (d : ℝ)) := (one_le_div hdq_pos).2 hdq_le
    calc (((Finset.Icc A₀ B₀).filter (fun v : ℤ =>
            (d : ℤ) ∣ v ∧ v ≡ r [ZMOD (q : ℤ)])).card : ℝ)
        ≤ (((Finset.Icc A₀ B₀).filter (fun v : ℤ =>
            v ≡ r₀ [ZMOD ((d * q : ℕ) : ℤ)])).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ max 0 ((B₀ : ℝ) - (A₀ : ℝ)) / ((d * q : ℕ) : ℝ) + 1 := h1
      _ ≤ L / ((q : ℝ) * (d : ℝ)) + 1 := by
          rw [Nat.cast_mul, mul_comm (d : ℝ) (q : ℝ)]
          linarith [div_le_div_of_nonneg_right hmax hdq_pos.le]
      _ ≤ 2 * L / ((q : ℝ) * (d : ℝ)) := by
          rw [show 2 * L / ((q : ℝ) * (d : ℝ)) = L / ((q : ℝ) * (d : ℝ)) + L / ((q : ℝ) * (d : ℝ)) by ring]
          linarith
  have hsum_d : ∑ d ∈ (Icc 1 Hn).filter (fun d => d.Coprime q),
      tau d ^ (17 * C) * (2 * L / ((q : ℝ) * (d : ℝ))) ≤
      (2 * L / (q : ℝ)) * (1 + Real.log h) ^ (2 ^ (17 * C)) := by
    have hrew : ∀ d : ℕ, tau d ^ (17 * C) * (2 * L / ((q : ℝ) * (d : ℝ))) =
        (2 * L / (q : ℝ)) * (tau d ^ (17 * C) / (d : ℝ)) := fun d => by ring
    simp_rw [hrew, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsub : (Icc 1 Hn).filter (fun d => d.Coprime q) ⊆ Icc 1 Hn := Finset.filter_subset _ _
    have h1 : ∑ d ∈ (Icc 1 Hn).filter (fun d => d.Coprime q), tau d ^ (17 * C) / (d : ℝ) ≤
        ∑ d ∈ Icc 1 Hn, tau d ^ (17 * C) / (d : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
        div_nonneg (pow_nonneg (tau_nonneg d) (17 * C)) (Nat.cast_nonneg d)
    have h2 := sum_tau_pow_div_le (17 * C) Hn
    have hmax_le : max 1 (Hn : ℝ) ≤ h := max_le hh hHn_le
    have hlog_le : 1 + Real.log (max 1 (Hn : ℝ)) ≤ 1 + Real.log h := by
      linarith [Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le]
    have hnn : 0 ≤ 1 + Real.log (max 1 (Hn : ℝ)) := by
      have := Real.log_nonneg (le_max_left (1 : ℝ) (Hn : ℝ)); linarith
    exact h1.trans (h2.trans (pow_le_pow_left₀ hnn hlog_le _))
  calc ∑ v ∈ S, tau v.natAbs ^ C
      ≤ (2 : ℝ) ^ (16 * C) * ∑ d ∈ (Icc 1 Hn).filter (fun d => d.Coprime q),
          tau d ^ (17 * C) *
            (((Finset.Icc A₀ B₀).filter (fun v : ℤ =>
                (d : ℤ) ∣ v ∧ v ≡ r [ZMOD (q : ℤ)])).card : ℝ) := hstep1
    _ ≤ (2 : ℝ) ^ (16 * C) * ∑ d ∈ (Icc 1 Hn).filter (fun d => d.Coprime q),
          tau d ^ (17 * C) * (2 * L / ((q : ℝ) * (d : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun d hd =>
            mul_le_mul_of_nonneg_left (hcard_crt d hd) (pow_nonneg (tau_nonneg d) _))
          (by positivity)
    _ ≤ (2 : ℝ) ^ (16 * C) * ((2 * L / (q : ℝ)) * (1 + Real.log h) ^ (2 ^ (17 * C))) :=
        mul_le_mul_of_nonneg_left hsum_d (by positivity)
    _ = (2 * L / (q : ℝ)) * (2 : ℝ) ^ (16 * C) * (1 + Real.log h) ^ (2 ^ (17 * C)) := by ring

private lemma pow_two_pow_eq_rpow (a : ℝ) (k : ℕ) :
    a ^ (2 ^ k : ℕ) = a ^ ((2 : ℝ) ^ k) := by
  rw [← Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]

/-- **Mixed short-AP divisor moment (`divisor.md` (2) at `δ = 1/4, K = 2`, `B = 1, C = 5`)**:
for `x ≥ 16`, `N ≤ x^(3/2)`, `1 ≤ q ≤ 5 x^(3/4)`, `q.Coprime N`:
`∑_{v ∈ Icc 1 ⌊5x⌋₊, v ≠ N, v ≡ N [MOD q]} τ(v) * τ(|v - N|)^5 ≤
  16 * 2^96 * (x / q) * τ(q)^5 * (1 + log x)^{2^{170}}`. -/
theorem sum_tau_mixed_ap_le {x : ℝ} (hx : 16 ≤ x) {N q : ℕ}
    (hN : (N : ℝ) ≤ x ^ (3 / 2 : ℝ)) (hq : 0 < q) (hcop : q.Coprime N)
    (hq_le : (q : ℝ) ≤ 5 * x ^ (3 / 4 : ℝ)) :
    ∑ v ∈ (Icc 1 ⌊5 * x⌋₊).filter (fun v => v ≠ N ∧ v ≡ N [MOD q]),
        tau v * tau ((v : ℤ) - (N : ℤ)).natAbs ^ 5 ≤
      (16 * (2 : ℝ) ^ 96) * (x / (q : ℝ)) * tau q ^ 5 * (1 + Real.log x) ^ ((2 : ℝ) ^ (170 : ℕ)) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  set h : ℝ := x ^ (1 / 4 : ℝ) with hh_def
  have hh1 : 1 ≤ h := Real.one_le_rpow hx1 (by norm_num)
  have hh8 : h ^ 8 = x ^ 2 := by
    rw [hh_def, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    have : (1 / 4 : ℝ) * ((8 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast]
  have hqh : (q : ℝ) * h ≤ 5 * x := by
    have hx34 : x ^ (3 / 4 : ℝ) * h = x := by
      rw [hh_def, ← Real.rpow_add hx0]
      have : (3 / 4 : ℝ) + 1 / 4 = 1 := by norm_num
      rw [this, Real.rpow_one]
    calc (q : ℝ) * h ≤ (5 * x ^ (3 / 4 : ℝ)) * h :=
          mul_le_mul_of_nonneg_right hq_le (by linarith)
      _ = 5 * (x ^ (3 / 4 : ℝ) * h) := by ring
      _ = 5 * x := by rw [hx34]
  have hlogh : 1 + Real.log h ≤ 1 + Real.log x := by
    have hle : h ≤ x := by
      calc h = x ^ (1 / 4 : ℝ) := rfl
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x := Real.rpow_one x
    linarith [Real.log_le_log (by linarith) hle]
  have hlog1 : 1 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx1]
  have hlogh1 : 1 ≤ 1 + Real.log h := by linarith [Real.log_nonneg hh1]
  have h5x_le_x2 : 5 * x ≤ x ^ 2 := by nlinarith only [hx]
  have hN_le_x2 : (N : ℝ) ≤ x ^ 2 := by
    calc (N : ℝ) ≤ x ^ (3 / 2 : ℝ) := hN
      _ ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x ^ 2 := Real.rpow_two x
  set S := (Icc 1 ⌊5 * x⌋₊).filter (fun v => v ≠ N ∧ v ≡ N [MOD q])
  have hCS : (∑ v ∈ S, tau v * tau ((v : ℤ) - (N : ℤ)).natAbs ^ 5) ^ 2 ≤
      (∑ v ∈ S, tau v ^ 2) * (∑ v ∈ S, tau ((v : ℤ) - (N : ℤ)).natAbs ^ 10) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun v => tau v)
      (fun v => tau ((v : ℤ) - (N : ℤ)).natAbs ^ 5)
    simpa only [← pow_mul] using h
  -- Factor 1: `∑_{v ∈ S} τ(v)^2`.
  have hF1 : ∑ v ∈ S, tau v ^ 2 ≤
      (10 * x / (q : ℝ)) * (2 : ℝ) ^ 32 * (1 + Real.log x) ^ ((2 : ℝ) ^ (170 : ℕ)) := by
    set S1 := (Finset.Icc (1 : ℤ) (⌊5 * x⌋₊ : ℤ)).filter
      (fun v : ℤ => v ≠ 0 ∧ v ≡ (N : ℤ) [ZMOD (q : ℤ)])
    have hmap : ∑ v ∈ S, tau v ^ 2 ≤ ∑ v ∈ S1, tau v.natAbs ^ 2 := by
      have heq : ∑ v ∈ S, tau v ^ 2 =
          ∑ v ∈ S.image (Nat.cast : ℕ → ℤ), tau v.natAbs ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h => Nat.cast_injective h)]
        rfl
      rw [heq]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
      intro z hz
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz
      simp only [S, S1, mem_filter, mem_Icc] at hv ⊢
      exact ⟨⟨by exact_mod_cast hv.1.1, by exact_mod_cast hv.1.2⟩,
        by omega, Int.natCast_modEq_iff.2 hv.2.2⟩
    have hAB : ((⌊5 * x⌋₊ : ℤ) : ℝ) - ((1 : ℤ) : ℝ) ≤ 5 * x := by
      push_cast
      linarith [Nat.floor_le (show 0 ≤ 5 * x by linarith)]
    have hbd : ∀ v ∈ Finset.Icc (1 : ℤ) (⌊5 * x⌋₊ : ℤ), (v.natAbs : ℝ) ≤ h ^ 8 := by
      intro v hv
      rw [hh8]
      simp only [mem_Icc] at hv
      have hv_nn : 0 ≤ v := by omega
      have h1Z : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg hv_nn
      have h1 : (v.natAbs : ℝ) = (v : ℝ) := by rw [← Int.cast_natCast, h1Z]
      have h2 : (v : ℝ) ≤ (⌊5 * x⌋₊ : ℝ) := by exact_mod_cast hv.2
      linarith only [h1, h2, h5x_le_x2, Nat.floor_le (show 0 ≤ 5 * x by linarith only [hx])]
    have hcopZ : Int.gcd (N : ℤ) q = 1 := by
      show Nat.gcd N q = 1; rw [Nat.gcd_comm]; exact hcop
    have hap := sum_tau_pow_int_ap_le hh1 (by linarith only [hx] : (0 : ℝ) < 5 * x) hq hcopZ hAB hqh hbd 2
    rw [pow_two_pow_eq_rpow (1 + Real.log h) (17 * 2)] at hap
    have hlogpow : (1 + Real.log h) ^ ((2 : ℝ) ^ (17 * 2 : ℕ)) ≤
        (1 + Real.log x) ^ ((2 : ℝ) ^ (170 : ℕ)) := by
      calc (1 + Real.log h) ^ ((2 : ℝ) ^ (17 * 2 : ℕ))
          ≤ (1 + Real.log x) ^ ((2 : ℝ) ^ (17 * 2 : ℕ)) :=
            Real.rpow_le_rpow (zero_le_one.trans hlogh1) hlogh (pow_nonneg (by norm_num) _)
        _ ≤ (1 + Real.log x) ^ ((2 : ℝ) ^ (170 : ℕ)) :=
            Real.rpow_le_rpow_of_exponent_le hlog1 (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h16_2 : 16 * 2 = 32 := by norm_num
    calc ∑ v ∈ S, tau v ^ 2 ≤ ∑ v ∈ S1, tau v.natAbs ^ 2 := hmap
      _ ≤ (2 * (5 * x) / (q : ℝ)) * (2 : ℝ) ^ (16 * 2) * (1 + Real.log h) ^ ((2 : ℝ) ^ (17 * 2 : ℕ)) := hap
      _ ≤ (10 * x / (q : ℝ)) * (2 : ℝ) ^ 32 * (1 + Real.log x) ^ ((2 : ℝ) ^ (170 : ℕ)) := by
          rw [h16_2, show 2 * (5 * x) = 10 * x by ring]
          exact mul_le_mul_of_nonneg_left hlogpow
            (mul_nonneg (div_nonneg (by linarith only [hx]) hqR.le) (pow_nonneg (by norm_num) 32))
  -- Factor 2: `∑_{v ∈ S} τ(|v - N|)^10`. Write `v - N = q * u` (`u ≠ 0`) and apply `sum_tau_pow_int_ap_le` with `q' = 1`, `L' = 8x / q`.
  have hF2 : ∑ v ∈ S, tau ((v : ℤ) - (N : ℤ)).natAbs ^ 10 ≤
      (16 * x / (q : ℝ)) * tau q ^ 10 * (2 : ℝ) ^ 160 * (1 + Real.log x) ^ ((2 : ℝ) ^ (170 : ℕ)) := by
    have hqZ : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
    set A₀ : ℤ := ((1 : ℤ) - (N : ℤ)) / (q : ℤ)
    set B₀ : ℤ := ((⌊5 * x⌋₊ : ℤ) - (N : ℤ)) / (q : ℤ)
    set S2 := (Finset.Icc A₀ B₀).filter (fun u : ℤ => u ≠ 0 ∧ u ≡ 0 [ZMOD (1 : ℤ)])
    have hstep_u : ∑ v ∈ S, tau ((v : ℤ) - (N : ℤ)).natAbs ^ 10 ≤
        tau q ^ 10 * ∑ u ∈ S2, tau u.natAbs ^ 10 := by
      have hinj : Set.InjOn (fun v : ℕ => ((v : ℤ) - (N : ℤ)) / (q : ℤ)) (S : Set ℕ) := by
        intro v₁ hv₁ v₂ hv₂ heq
        simp only [Finset.mem_coe, S, mem_filter] at hv₁ hv₂
        have hd1 : (q : ℤ) ∣ ((v₁ : ℤ) - (N : ℤ)) :=
          Int.modEq_iff_dvd.1 (Int.natCast_modEq_iff.2 hv₁.2.2).symm
        have hd2 : (q : ℤ) ∣ ((v₂ : ℤ) - (N : ℤ)) :=
          Int.modEq_iff_dvd.1 (Int.natCast_modEq_iff.2 hv₂.2.2).symm
        have e1 := Int.mul_ediv_cancel' hd1
        have e2 := Int.mul_ediv_cancel' hd2
        dsimp only at heq
        have : (v₁ : ℤ) - (N : ℤ) = (v₂ : ℤ) - (N : ℤ) := by rw [← e1, ← e2, heq]
        omega
      have hterm : ∀ v ∈ S, tau ((v : ℤ) - (N : ℤ)).natAbs ^ 10 ≤
          tau q ^ 10 * tau (((v : ℤ) - (N : ℤ)) / (q : ℤ)).natAbs ^ 10 := by
        intro v hv
        simp only [S, mem_filter] at hv
        have hd : (q : ℤ) ∣ ((v : ℤ) - (N : ℤ)) :=
          Int.modEq_iff_dvd.1 (Int.natCast_modEq_iff.2 hv.2.2).symm
        have heq : ((v : ℤ) - (N : ℤ)).natAbs = q * (((v : ℤ) - (N : ℤ)) / (q : ℤ)).natAbs := by
          conv_lhs => rw [← Int.mul_ediv_cancel' hd]
          rw [Int.natAbs_mul, Int.natAbs_natCast]
        rw [heq, ← mul_pow]
        exact pow_le_pow_left₀ (tau_nonneg _) (tau_mul_le _ _) 10
      have hsub : S.image (fun v : ℕ => ((v : ℤ) - (N : ℤ)) / (q : ℤ)) ⊆ S2 := by
        intro u hu
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hu
        simp only [S, S2, mem_filter, mem_Icc] at hv ⊢
        have hd : (q : ℤ) ∣ ((v : ℤ) - (N : ℤ)) :=
          Int.modEq_iff_dvd.1 (Int.natCast_modEq_iff.2 hv.2.2).symm
        have hlo : A₀ ≤ ((v : ℤ) - (N : ℤ)) / (q : ℤ) := Int.ediv_le_ediv hqZ (by omega)
        have hhi : ((v : ℤ) - (N : ℤ)) / (q : ℤ) ≤ B₀ := Int.ediv_le_ediv hqZ (by omega)
        have hne0 : ((v : ℤ) - (N : ℤ)) / (q : ℤ) ≠ 0 := by
          intro h0
          have e := Int.mul_ediv_cancel' hd
          rw [h0, mul_zero] at e
          omega
        exact ⟨⟨hlo, hhi⟩, hne0, Int.modEq_one⟩
      calc ∑ v ∈ S, tau ((v : ℤ) - (N : ℤ)).natAbs ^ 10
          ≤ ∑ v ∈ S, tau q ^ 10 * tau (((v : ℤ) - (N : ℤ)) / (q : ℤ)).natAbs ^ 10 :=
            Finset.sum_le_sum hterm
        _ = tau q ^ 10 * ∑ v ∈ S, tau (((v : ℤ) - (N : ℤ)) / (q : ℤ)).natAbs ^ 10 := by
            rw [← Finset.mul_sum]
        _ = tau q ^ 10 * ∑ u ∈ S.image (fun v : ℕ => ((v : ℤ) - (N : ℤ)) / (q : ℤ)),
              tau u.natAbs ^ 10 := by
            congr 1; exact (Finset.sum_image (f := fun u : ℤ => tau u.natAbs ^ 10) hinj).symm
        _ ≤ tau q ^ 10 * ∑ u ∈ S2, tau u.natAbs ^ 10 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (tau_nonneg _) _)
              (pow_nonneg (tau_nonneg _) _)
    have hh2 : (2 : ℝ) ≤ h := by
      have h16 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
      have h4 := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 16) hx (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← h16, ← Real.rpow_mul (by norm_num)] at h4
      norm_num at h4; exact h4
    have h5x_q_ge : h ≤ 5 * x / (q : ℝ) := (le_div_iff₀ hqR).2 (by linarith only [hqh])
    have hlen : (B₀ : ℝ) - (A₀ : ℝ) ≤ 8 * x / (q : ℝ) := by
      have h1 : B₀ - A₀ ≤ ((⌊5 * x⌋₊ : ℤ) - 1) / (q : ℤ) + 1 := by
        have e1 := Int.mul_ediv_add_emod ((1 : ℤ) - (N : ℤ)) (q : ℤ)
        have e2 := Int.mul_ediv_add_emod ((⌊5 * x⌋₊ : ℤ) - (N : ℤ)) (q : ℤ)
        have e3 := Int.mul_ediv_add_emod ((⌊5 * x⌋₊ : ℤ) - 1) (q : ℤ)
        have r1' := Int.emod_lt_of_pos ((1 : ℤ) - (N : ℤ)) hqZ
        have r2 := Int.emod_nonneg ((⌊5 * x⌋₊ : ℤ) - (N : ℤ)) hqZ.ne'
        have r3' := Int.emod_lt_of_pos ((⌊5 * x⌋₊ : ℤ) - 1) hqZ
        have hlt : (q : ℤ) * (B₀ - A₀) < (q : ℤ) * (((⌊5 * x⌋₊ : ℤ) - 1) / (q : ℤ) + 2) := by
          change (q : ℤ) * (((⌊5 * x⌋₊ : ℤ) - (N : ℤ)) / (q : ℤ) - ((1 : ℤ) - (N : ℤ)) / (q : ℤ)) < _
          linarith only [e1, e2, e3, r1', r2, r3']
        have hlt2 : B₀ - A₀ < ((⌊5 * x⌋₊ : ℤ) - 1) / (q : ℤ) + 2 := lt_of_mul_lt_mul_left hlt hqZ.le
        omega
      set Dq : ℤ := ((⌊5 * x⌋₊ : ℤ) - 1) / (q : ℤ)
      have h1R : (B₀ : ℝ) - (A₀ : ℝ) ≤ (Dq : ℝ) + 1 := by
        exact_mod_cast h1
      have h2 : (Dq : ℝ) ≤ 5 * x / (q : ℝ) := by
        have hfl : (⌊5 * x⌋₊ : ℝ) ≤ 5 * x := Nat.floor_le (by linarith only [hx])
        have hmul : (q : ℤ) * Dq ≤ (⌊5 * x⌋₊ : ℤ) - 1 := by
          have e := Int.mul_ediv_add_emod ((⌊5 * x⌋₊ : ℤ) - 1) (q : ℤ)
          have r := Int.emod_nonneg ((⌊5 * x⌋₊ : ℤ) - 1) hqZ.ne'
          change (q : ℤ) * (((⌊5 * x⌋₊ : ℤ) - 1) / (q : ℤ)) ≤ _
          linarith only [e, r]
        have hmulR : (q : ℝ) * (Dq : ℝ) ≤ (⌊5 * x⌋₊ : ℝ) - 1 := by
          exact_mod_cast hmul
        rw [le_div_iff₀ hqR]; linarith only [hmulR, hfl]
      have h3 : (1 : ℝ) ≤ 3 * x / (q : ℝ) := by
        have h2le : (2 : ℝ) ≤ 5 * (x / (q : ℝ)) := by
          rw [← mul_div_assoc]; exact le_trans hh2 h5x_q_ge
        rw [mul_div_assoc]; linarith only [h2le]
      have hsum8 : 5 * x / (q : ℝ) + 3 * x / (q : ℝ) = 8 * x / (q : ℝ) := by ring
      linarith only [h1R, h2, h3, hsum8]
    have hbd : ∀ u ∈ Finset.Icc A₀ B₀, (u.natAbs : ℝ) ≤ h ^ 8 := by
      intro u hu
      rw [hh8]
      simp only [mem_Icc] at hu
      have hA_lo : -(N : ℤ) ≤ A₀ := by
        have e := Int.mul_ediv_add_emod ((1 : ℤ) - (N : ℤ)) (q : ℤ)
        have r' := Int.emod_lt_of_pos ((1 : ℤ) - (N : ℤ)) hqZ
        have hq1 : (1 : ℤ) ≤ (q : ℤ) := by omega
        have hNnn : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
        have hprod : (0 : ℤ) ≤ ((q : ℤ) - 1) * (N : ℤ) := mul_nonneg (by omega) hNnn
        have hlt : (q : ℤ) * (-(N : ℤ) - 1) < (q : ℤ) * A₀ := by
          change _ < (q : ℤ) * (((1 : ℤ) - (N : ℤ)) / (q : ℤ))
          linarith only [e, r', hprod]
        have hlt2 : -(N : ℤ) - 1 < A₀ := lt_of_mul_lt_mul_left hlt hqZ.le
        omega
      have hB_hi : B₀ ≤ (⌊5 * x⌋₊ : ℤ) := by
        have e := Int.mul_ediv_add_emod ((⌊5 * x⌋₊ : ℤ) - (N : ℤ)) (q : ℤ)
        have r := Int.emod_nonneg ((⌊5 * x⌋₊ : ℤ) - (N : ℤ)) hqZ.ne'
        have hq1 : (1 : ℤ) ≤ (q : ℤ) := by omega
        have hNnn : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
        have hFnn : (0 : ℤ) ≤ (⌊5 * x⌋₊ : ℤ) := Int.natCast_nonneg _
        have hprod : (0 : ℤ) ≤ ((q : ℤ) - 1) * (⌊5 * x⌋₊ : ℤ) := mul_nonneg (by omega) hFnn
        have hle : (q : ℤ) * B₀ ≤ (q : ℤ) * (⌊5 * x⌋₊ : ℤ) := by
          change (q : ℤ) * (((⌊5 * x⌋₊ : ℤ) - (N : ℤ)) / (q : ℤ)) ≤ _
          linarith only [e, r, hNnn, hprod]
        exact le_of_mul_le_mul_left hle hqZ
      have hfl : (⌊5 * x⌋₊ : ℝ) ≤ 5 * x := Nat.floor_le (by linarith only [hx])
      have habs : (u.natAbs : ℝ) = |(u : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
      rw [habs, abs_le]
      have hloR : -(N : ℝ) ≤ (u : ℝ) := by exact_mod_cast le_trans hA_lo hu.1
      have hhiR : (u : ℝ) ≤ (⌊5 * x⌋₊ : ℝ) := by exact_mod_cast le_trans hu.2 hB_hi
      constructor
      · linarith only [hloR, hN_le_x2]
      · linarith only [hhiR, hfl, h5x_le_x2]
    have h1h : ((1 : ℕ) : ℝ) * h ≤ 8 * x / (q : ℝ) := by
      rw [Nat.cast_one, one_mul, mul_div_assoc]
      have hxq : 0 < x / (q : ℝ) := div_pos hx0 hqR
      have h5' : h ≤ 5 * (x / (q : ℝ)) := by rwa [← mul_div_assoc]
      linarith only [h5', hxq]
    have h16_10 : 16 * 10 = 160 := by norm_num
    have h17_10 : 17 * 10 = 170 := by norm_num
    have hap := sum_tau_pow_int_ap_le hh1 (by positivity : 0 < 8 * x / (q : ℝ)) (r := 0) (q := 1)
      (by norm_num) (by decide) hlen h1h hbd 10
    rw [pow_two_pow_eq_rpow (1 + Real.log h) (17 * 10), h16_10, h17_10, Nat.cast_one, Nat.cast_one,
      div_one] at hap
    have hlogpow : (1 + Real.log h) ^ ((2 : ℝ) ^ (170 : ℕ)) ≤
        (1 + Real.log x) ^ ((2 : ℝ) ^ (170 : ℕ)) :=
      Real.rpow_le_rpow (zero_le_one.trans hlogh1) hlogh (pow_nonneg (by norm_num) 170)
    set Lh170 : ℝ := (1 + Real.log h) ^ ((2 : ℝ) ^ (170 : ℕ))
    set Lx170 : ℝ := (1 + Real.log x) ^ ((2 : ℝ) ^ (170 : ℕ))
    set c160 : ℝ := (2 : ℝ) ^ 160
    have hmul_id : ∀ (a b c d : ℝ), a * (2 * (8 * b) * c * d) = (16 * b * a * c) * d := fun _ _ _ _ => by ring
    have hap' : ∑ u ∈ S2, tau u.natAbs ^ 10 ≤ 2 * (8 * x / (q : ℝ)) * c160 * Lh170 := hap
    calc ∑ v ∈ S, tau ((v : ℤ) - (N : ℤ)).natAbs ^ 10
        ≤ tau q ^ 10 * ∑ u ∈ S2, tau u.natAbs ^ 10 := hstep_u
      _ ≤ tau q ^ 10 * (2 * (8 * x / (q : ℝ)) * c160 * Lh170) :=
          mul_le_mul_of_nonneg_left hap' (pow_nonneg (tau_nonneg q) 10)
      _ = ((16 * x / (q : ℝ)) * tau q ^ 10 * c160) * Lh170 := by
          have := hmul_id (tau q ^ 10) (x / (q : ℝ)) c160 Lh170
          simpa only [mul_div_assoc] using this
      _ ≤ ((16 * x / (q : ℝ)) * tau q ^ 10 * c160) * Lx170 :=
          mul_le_mul_of_nonneg_left hlogpow
            (mul_nonneg (mul_nonneg (div_nonneg (by linarith only [hx]) hqR.le) (pow_nonneg (tau_nonneg q) 10))
              (pow_nonneg (by norm_num) 160))
  -- Combine `hF1`, `hF2` via `hCS`.
  set Lx170 : ℝ := (1 + Real.log x) ^ ((2 : ℝ) ^ (170 : ℕ))
  have hLx_nn : 0 ≤ Lx170 := Real.rpow_nonneg (zero_le_one.trans hlog1) _
  set c32 : ℝ := (2 : ℝ) ^ 32
  set c160 : ℝ := (2 : ℝ) ^ 160
  set c96 : ℝ := (2 : ℝ) ^ 96
  have hc32_nn : 0 ≤ c32 := pow_nonneg (by norm_num) 32
  have hc96_nn : 0 ≤ c96 := pow_nonneg (by norm_num) 96
  have hc_mul : c32 * c160 = c96 ^ 2 := by
    simp only [c32, c160, c96]
    rw [← pow_add, ← pow_mul]
  set R : ℝ := (16 * c96) * (x / (q : ℝ)) * tau q ^ 5 * Lx170
  have hR_nn : 0 ≤ R :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc96_nn) (div_nonneg hx0.le hqR.le))
      (pow_nonneg (tau_nonneg q) 5)) hLx_nn
  have halg1 : ∀ (a b c t L : ℝ), (10 * a * b * L) * (16 * a * t ^ 10 * c * L) =
      160 * (b * c) * (a * t ^ 5 * L) ^ 2 := fun _ _ _ _ _ => by ring
  have halg2 : ∀ (c96' u : ℝ), 160 * c96' ^ 2 * u ^ 2 = 160 * (c96' * u) ^ 2 := fun _ _ => by ring
  have halg3 : ∀ (c96' a t L : ℝ), 256 * (c96' * (a * t * L)) ^ 2 = (16 * c96' * a * t * L) ^ 2 :=
    fun _ _ _ _ => by ring
  have hsq : (∑ v ∈ S, tau v * tau ((v : ℤ) - (N : ℤ)).natAbs ^ 5) ^ 2 ≤ R ^ 2 := by
    have hF1_rhs_nn : 0 ≤ (10 * x / (q : ℝ)) * c32 * Lx170 :=
      mul_nonneg (mul_nonneg (div_nonneg (by linarith only [hx]) hqR.le) hc32_nn) hLx_nn
    calc (∑ v ∈ S, tau v * tau ((v : ℤ) - (N : ℤ)).natAbs ^ 5) ^ 2
        ≤ (∑ v ∈ S, tau v ^ 2) * (∑ v ∈ S, tau ((v : ℤ) - (N : ℤ)).natAbs ^ 10) := hCS
      _ ≤ ((10 * x / (q : ℝ)) * c32 * Lx170) *
          ((16 * x / (q : ℝ)) * tau q ^ 10 * c160 * Lx170) :=
          mul_le_mul hF1 hF2
            (Finset.sum_nonneg fun _ _ => pow_nonneg (tau_nonneg _) _) hF1_rhs_nn
      _ = (160 : ℝ) * (c32 * c160) * ((x / (q : ℝ)) * tau q ^ 5 * Lx170) ^ 2 := by
          simpa only [mul_div_assoc] using halg1 (x / (q : ℝ)) c32 c160 (tau q) Lx170
      _ = (160 : ℝ) * (c96 * ((x / (q : ℝ)) * tau q ^ 5 * Lx170)) ^ 2 := by
          rw [hc_mul]; exact halg2 c96 ((x / (q : ℝ)) * tau q ^ 5 * Lx170)
      _ ≤ (256 : ℝ) * (c96 * ((x / (q : ℝ)) * tau q ^ 5 * Lx170)) ^ 2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
      _ = R ^ 2 := halg3 c96 (x / (q : ℝ)) (tau q ^ 5) Lx170
  exact le_of_sq_le_sq hsq hR_nn

end GoldbachBelowTwo.Distribution.R2.KernelReduction
