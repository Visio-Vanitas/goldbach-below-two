import GoldbachBelowTwo.Distribution.R2.MainTerms
import GoldbachBelowTwo.Distribution.R2.Bookkeeping
import GoldbachBelowTwo.Distribution.RoughSWProof.Orthogonality
import GoldbachBelowTwo.Distribution.WP57.DivisorBound
import Mathlib.NumberTheory.LSeries.Nonvanishing

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# R2, step 3c: `VarianceMainPremise ψ` (`S3zero - Mgram`)

Discharges `VarianceMainPremise ψ` for every smooth majorant `ψ` satisfying
`GoldbachBelowTwo.Spectral.Bump ψ`, using the `AuxBound` (`dist-aux`) carried by
`DistSequences` and an explicit multiplicative large sieve (`medium.md` eqs. (1)–(3)).

## Proof outline
1. **Elementary divisor-moment bounds** by induction on `r : ℕ` using `τ(ab) ≤ τ(a) τ(b)`:
   `∑_{n=1}^N τ(n)^r / n ≤ (1 + log N)^{2^r}` and `∑_{n=1}^N τ(n)^r ≤ N (1 + log N)^{2^r}`.
2. **Exact algebraic reduction of `S3zero - Mgram`:** using `φ(d₁) φ(d₂) = φ(gcd d₁ d₂) φ(lcm d₁ d₂)`
   and `q ∣ gcd(q m₁, q m₂)`, each `(q, k₁, k₂)` inner sum equals
   `(h₀ V / L) ∑_{a ∈ reduced g} apDisc(dyadic U, α, g, a, m₁) * apDisc(dyadic U, α, g, a, m₂)`.
3. **Splitting at `g₀ = gcd(m₁, m₂) ≤ x^{σ/2}`:**
   - For `g₀ > x^{σ/2}`, the trivial Pythagoras bound `E(g, m) ≤ 3 U²/g + 3 U` together with
     `∑_{g₀ > x^{σ/2}} τ(g₀)² / g₀² ≪ x^{-σ/4}` and `Q / U < x^{-σ}` yields a length-saving
     monomial (`a₁ = σ/4`).
   - For `g₀ ≤ x^{σ/2}`, Cauchy–Schwarz in `a = m / g₀` and reindexing `(q, g₀, a) ↦ (m, g, g₀)`
     reduces the clean part to the unweighted variance `∑_{g ≤ M} E(g, m)` with
     `M ≤ 3 U x^{-σ/2}`.
4. **Unweighted variance bound (`medium.md` (1)):** Parseval on `(ZMod g)ˣ` lifts each
   non-principal character `χ mod g` to its primitive conductor `f ∣ g` (`f > 1`).
   - Small conductors `f ≤ F₀ = ⌊(log x)^{P₀}⌋₊` are bounded via `DistSequences.α_interval`
     (`AuxBound` at `b = auxPrecision A B`), saving a large power of `log x`.
   - Large conductors `F₀ < f ≤ M` are bounded by the multiplicative large sieve (primitive Gauss
     sum conversion via `norm_gaussSum_stdAddChar`, Farey separation on `(0, 1)`, Gallagher's
     1D Sobolev inequality, and trigonometric-polynomial Parseval on `[0, 1]`), saving
     `M / U + 1 / F₀`.
-/

open Finset Real MeasureTheory Complex
open scoped ContDiff

namespace GoldbachBelowTwo.Distribution.R2

open GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.SpectralSplit
  GoldbachBelowTwo.Distribution.RoughSWProof GoldbachBelowTwo.Spectral

/-! ### Part 1: Harmonic, tail, and divisor-moment bounds -/

private lemma harmonic_le_one_add_log (N : ℕ) :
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

private lemma sum_inv_pow_three_halves_tail (K N : ℕ) (hK : 1 ≤ K) :
    ∑ n ∈ Icc (K + 1) N, ((n : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 2 * (K : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        2 * ((n - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) - 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : (n - 1) + 1 = n := by omega
      exact_mod_cast this
    set a := Real.sqrt ((n - 1 : ℕ) : ℝ)
    set b := Real.sqrt (n : ℝ)
    have ha : 0 < a := Real.sqrt_pos.2 hn1
    have hb : 0 < b := Real.sqrt_pos.2 hn0
    have ha2 : a ^ 2 = ((n - 1 : ℕ) : ℝ) := Real.sq_sqrt hn1.le
    have hb2 : b ^ 2 = (n : ℝ) := Real.sq_sqrt hn0.le
    have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
    have hpow32 : (n : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / (b ^ 3) := by
      rw [Real.rpow_neg hn0.le, one_div]
      congr 1
      have : (n : ℝ) ^ (3 / 2 : ℝ) = ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
      rw [this, ← Real.sqrt_eq_rpow]
    have hpow12a : ((n - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / a := by
      simp only [a, Real.sqrt_eq_rpow, Real.rpow_neg hn1.le, one_div]
    have hpow12b : (n : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / b := by
      simp only [b, Real.sqrt_eq_rpow, Real.rpow_neg hn0.le, one_div]
    rw [hpow32, hpow12a, hpow12b]
    have hdiff : b ^ 2 - a ^ 2 = 1 := by linarith
    have hsub : 2 * (1 / a) - 2 * (1 / b) = 2 / (a * b * (a + b)) := by
      field_simp
      nlinarith
    rw [hsub, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    nlinarith [sq_nonneg (b - a)]
  have htele : ∀ m : ℕ,
      ∑ n ∈ Icc (K + 1) (K + m), ((n : ℝ) ^ (-(3 / 2 : ℝ))) ≤
        2 * (K : ℝ) ^ (-(1 / 2 : ℝ)) - 2 * ((K + m : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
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
  · have hempty : Icc (K + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity
  · have hN : N = K + (N - K) := by omega
    rw [hN]
    have h1 := htele (N - K)
    have h2 : 0 ≤ 2 * ((K + (N - K) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    linarith

private lemma tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

private lemma sum_dvd_Icc_le (N : ℕ) (f : ℕ → ℝ) :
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

private lemma sum_tau_pow_div_le (r N : ℕ) :
    ∑ n ∈ Icc 1 N, tau n ^ r / (n : ℝ) ≤ (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r) := by
  induction r generalizing N with
  | zero =>
    simpa only [pow_zero, pow_one] using harmonic_le_one_add_log N
  | succ r ih =>
    have hsplit : ∑ n ∈ Icc 1 N, tau n ^ (r + 1) / (n : ℝ) =
        ∑ n ∈ Icc 1 N, tau n * (tau n ^ r / (n : ℝ)) := by
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hsplit, sum_dvd_Icc_le N (fun n => tau n ^ r / (n : ℝ))]
    calc ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / d), tau (d * k) ^ r / ((d * k : ℕ) : ℝ)
        ≤ ∑ d ∈ Icc 1 N, (tau d ^ r / (d : ℝ)) *
            ∑ k ∈ Icc 1 N, tau k ^ r / (k : ℝ) := by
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
      _ = (∑ d ∈ Icc 1 N, tau d ^ r / (d : ℝ)) ^ 2 := by
          rw [← Finset.sum_mul, sq]
      _ ≤ ((1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r)) ^ 2 :=
          pow_le_pow_left₀
            (Finset.sum_nonneg fun _ _ => div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _))
            (ih N) 2
      _ = (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ (r + 1)) := by
          rw [← pow_mul, pow_succ]

private lemma sum_tau_pow_le (r N : ℕ) :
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
    have hsplit : ∑ n ∈ Icc 1 N, tau n ^ (r + 1) = ∑ n ∈ Icc 1 N, tau n * (tau n ^ r) := by
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hsplit, sum_dvd_Icc_le N (fun n => tau n ^ r)]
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

private lemma le_totient_mul_card_divisors' (n : ℕ) : n ≤ Nat.totient n * n.divisors.card := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => simp
  | one => simp
  | prime_pow p e hp he =>
    rw [Nat.totient_prime_pow hp he, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
    have hpe : p ^ e = p ^ (e - 1) * p := by
      conv_lhs => rw [← Nat.sub_add_cancel he, pow_succ]
    rw [hpe, mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have hp2 : 2 ≤ p := hp.two_le
    have h1 : p ≤ (p - 1) * 2 := by omega
    exact le_trans h1 (Nat.mul_le_mul_left (p - 1) (by omega))
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.totient_mul hab, Nat.Coprime.card_divisors_mul hab]
    calc a * b ≤ (Nat.totient a * a.divisors.card) * (Nat.totient b * b.divisors.card) :=
          Nat.mul_le_mul iha ihb
      _ = (Nat.totient a * Nat.totient b) * (a.divisors.card * b.divisors.card) := by ring

private lemma inv_totient_le_tau_div' {d : ℕ} (hd : 0 < d) :
    (Nat.totient d : ℝ)⁻¹ ≤ tau d / (d : ℝ) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hφpos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.2 hd
  rw [inv_eq_one_div, div_le_div_iff₀ hφpos hdpos, one_mul, mul_comm]
  unfold tau
  exact_mod_cast le_totient_mul_card_divisors' d

/-! ### Part 2: Algebraic reduction of `S3zero - Mgram` -/

private lemma totient_mul_totient_eq_gcd_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.totient a * Nat.totient b = Nat.totient (Nat.gcd a b) * Nat.totient (Nat.lcm a b) := by
  have hgcd : Nat.gcd a b ≠ 0 := (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)).ne'
  have hlcm : Nat.lcm a b ≠ 0 := (Nat.lcm_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)).ne'
  have hpf_union : (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_union, hlcm, ha, hb, ne_eq, not_false_eq_true,
      and_true]
    exact ⟨fun ⟨hp, hd⟩ => (hp.dvd_mul.1 (dvd_trans hd (Nat.lcm_dvd_mul a b))).imp
      (fun h => ⟨hp, h⟩) (fun h => ⟨hp, h⟩),
      fun h => h.elim (fun ⟨hp, hd⟩ => ⟨hp, dvd_trans hd (Nat.dvd_lcm_left a b)⟩)
        (fun ⟨hp, hd⟩ => ⟨hp, dvd_trans hd (Nat.dvd_lcm_right a b)⟩)⟩
  have hpf_inter : (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_inter, hgcd, ha, hb, ne_eq, not_false_eq_true,
      and_true]
    exact ⟨fun ⟨hp, hd⟩ => ⟨⟨hp, dvd_trans hd (Nat.gcd_dvd_left a b)⟩,
      ⟨hp, dvd_trans hd (Nat.gcd_dvd_right a b)⟩⟩,
      fun ⟨⟨hp, h1⟩, ⟨_, h2⟩⟩ => ⟨hp, Nat.dvd_gcd h1 h2⟩⟩
  -- Compare via `n.totient = n * ∏_{p ∈ n.primeFactors} (1 - 1/p)` in `ℚ`.
  have hQ : ∀ n : ℕ, (Nat.totient n : ℚ) = (n : ℚ) * ∏ p ∈ n.primeFactors, (1 - (p : ℚ)⁻¹) :=
    Nat.totient_eq_mul_prod_factors
  suffices h : (Nat.totient a : ℚ) * (Nat.totient b : ℚ) =
      (Nat.totient (Nat.gcd a b) : ℚ) * (Nat.totient (Nat.lcm a b) : ℚ) by
    exact_mod_cast h
  rw [hQ a, hQ b, hQ (Nat.gcd a b), hQ (Nat.lcm a b), hpf_union, hpf_inter]
  have hmul : (a : ℚ) * (b : ℚ) = (Nat.gcd a b : ℚ) * (Nat.lcm a b : ℚ) := by
    exact_mod_cast (Nat.gcd_mul_lcm a b).symm
  have hprod : (∏ p ∈ a.primeFactors, (1 - (p : ℚ)⁻¹)) *
      (∏ p ∈ b.primeFactors, (1 - (p : ℚ)⁻¹)) =
      (∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 - (p : ℚ)⁻¹)) *
      (∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 - (p : ℚ)⁻¹)) := by
    rw [mul_comm (∏ p ∈ a.primeFactors ∩ b.primeFactors, _)]
    exact (Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors)).symm
  calc ((a : ℚ) * ∏ p ∈ a.primeFactors, (1 - (p : ℚ)⁻¹)) *
        ((b : ℚ) * ∏ p ∈ b.primeFactors, (1 - (p : ℚ)⁻¹))
      = ((a : ℚ) * (b : ℚ)) * ((∏ p ∈ a.primeFactors, (1 - (p : ℚ)⁻¹)) *
          (∏ p ∈ b.primeFactors, (1 - (p : ℚ)⁻¹))) := by ring
    _ = ((Nat.gcd a b : ℚ) * (Nat.lcm a b : ℚ)) *
          ((∏ p ∈ a.primeFactors ∩ b.primeFactors, (1 - (p : ℚ)⁻¹)) *
            (∏ p ∈ a.primeFactors ∪ b.primeFactors, (1 - (p : ℚ)⁻¹))) := by rw [hmul, hprod]
    _ = _ := by ring

private lemma copSum_eq_of_dvd_mul (s : Finset ℕ) (α : ℕ → ℝ) {d g : ℕ} (h : g ∣ d) :
    copSum s α (d * g) = copSum s α d := by
  unfold copSum
  congr 1
  ext n
  simp only [mem_filter, Nat.coprime_mul_iff_right]
  exact ⟨fun ⟨hn, hd, _⟩ => ⟨hn, hd⟩, fun ⟨hn, hd⟩ => ⟨hn, hd, hd.coprime_dvd_right h⟩⟩

private lemma apDisc_eq_drop_factor (s : Finset ℕ) (α : ℕ → ℝ) {q m g₀ a : ℕ}
    (ha : a.Coprime (q * g₀)) :
    apDisc s α (q * g₀) a (q * m) = apDisc s α (q * g₀) a m := by
  unfold apDisc apSum copSum
  congr 1
  · congr 1
    ext n
    simp only [mem_filter, Nat.coprime_mul_iff_right]
    refine ⟨fun ⟨hn, hmod, _, hm⟩ => ⟨hn, hmod, hm⟩, fun ⟨hn, hmod, hm⟩ => ⟨hn, hmod, ?_, hm⟩⟩
    have hng : n.Coprime (q * g₀) := by
      unfold Nat.Coprime; rw [Nat.ModEq.gcd_eq hmod]; exact ha
    exact hng.coprime_dvd_right (dvd_mul_right q g₀)
  · congr 1
    congr 1
    ext n
    simp only [mem_filter, Nat.coprime_mul_iff_right]
    refine ⟨fun ⟨hn, ⟨_, hm⟩, hg⟩ => ⟨hn, hm, hg⟩, fun ⟨hn, hm, hg⟩ => ⟨hn, ⟨?_, hm⟩, hg⟩⟩
    exact hg.1

private lemma inner_S3zero_sub_Mgram_eq (s : Finset ℕ) (α : ℕ → ℝ) (c : ℝ) {q m₁ m₂ : ℕ}
    (hq : 0 < q) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    (∑ n₁ ∈ s, ∑ n₂ ∈ s, α n₁ * α n₂ *
        ((if n₁.Coprime (q * m₁) ∧ n₂.Coprime (q * m₂) ∧
            n₁ ≡ n₂ [MOD Nat.gcd (q * m₁) (q * m₂)]
          then c / (Nat.lcm (q * m₁) (q * m₂) : ℝ) else 0) -
          mainInd n₁ (q * m₁) * mainInd n₂ (q * m₂) *
            (c * (Nat.totient (Nat.lcm (q * m₁) (q * m₂)) : ℝ) /
              (Nat.lcm (q * m₁) (q * m₂) : ℝ)))) =
      (c / (Nat.lcm (q * m₁) (q * m₂) : ℝ)) *
        ∑ a ∈ reduced (q * Nat.gcd m₁ m₂),
          apDisc s α (q * Nat.gcd m₁ m₂) a m₁ * apDisc s α (q * Nat.gcd m₁ m₂) a m₂ := by
  set d₁ := q * m₁
  set d₂ := q * m₂
  set g₀ := Nat.gcd m₁ m₂
  set g := q * g₀
  set L := Nat.lcm d₁ d₂
  have hg_eq : Nat.gcd d₁ d₂ = g := Nat.gcd_mul_left q m₁ m₂
  have hd₁ : 0 < d₁ := Nat.mul_pos hq hm₁
  have hd₂ : 0 < d₂ := Nat.mul_pos hq hm₂
  have hg : 0 < g := by rw [← hg_eq]; exact Nat.gcd_pos_of_pos_left d₂ hd₁
  have hL : (0 : ℝ) < (L : ℝ) := by exact_mod_cast Nat.lcm_pos hd₁ hd₂
  have hφd₁ : (0 : ℝ) < (Nat.totient d₁ : ℝ) := by exact_mod_cast Nat.totient_pos.2 hd₁
  have hφd₂ : (0 : ℝ) < (Nat.totient d₂ : ℝ) := by exact_mod_cast Nat.totient_pos.2 hd₂
  have hφg : (0 : ℝ) < (Nat.totient g : ℝ) := by exact_mod_cast Nat.totient_pos.2 hg
  have hφmul : (Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) =
      (Nat.totient g : ℝ) * (Nat.totient L : ℝ) := by
    rw [← hg_eq]
    exact_mod_cast totient_mul_totient_eq_gcd_lcm hd₁.ne' hd₂.ne'
  -- Step 1: evaluate the S3zero part as `(c / L) * ∑_{a ∈ reduced g} apSum(d₁) * apSum(d₂)`.
  have hS3 : ∑ n₁ ∈ s, ∑ n₂ ∈ s, α n₁ * α n₂ *
      (if n₁.Coprime d₁ ∧ n₂.Coprime d₂ ∧ n₁ ≡ n₂ [MOD g] then c / (L : ℝ) else 0) =
      (c / (L : ℝ)) * ∑ a ∈ reduced g, apSum s α g a d₁ * apSum s α g a d₂ := by
    have hrhs : ∑ a ∈ reduced g, apSum s α g a d₁ * apSum s α g a d₂ =
        ∑ n₁ ∈ s, ∑ n₂ ∈ s, α n₁ * α n₂ *
          (if n₁.Coprime d₁ ∧ n₂.Coprime d₂ ∧ n₁ ≡ n₂ [MOD g] then (1 : ℝ) else 0) := by
      unfold apSum
      simp_rw [Finset.sum_filter, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₂ _ => ?_
      have hterm : ∀ a ∈ reduced g,
          (if n₁ ≡ a [MOD g] ∧ n₁.Coprime d₁ then α n₁ else 0) *
          (if n₂ ≡ a [MOD g] ∧ n₂.Coprime d₂ then α n₂ else 0) =
          if n₁ % g = a then
            (if n₁.Coprime d₁ ∧ n₂.Coprime d₂ ∧ n₁ ≡ n₂ [MOD g] then α n₁ * α n₂ else 0)
          else 0 := by
        intro a ha
        have halt : a < g := mem_range.1 (mem_filter.1 ha).1
        have hm1 : n₁ ≡ a [MOD g] ↔ n₁ % g = a := by
          unfold Nat.ModEq; rw [Nat.mod_eq_of_lt halt]
        have hm2 : n₂ ≡ a [MOD g] ↔ n₂ % g = a := by
          unfold Nat.ModEq; rw [Nat.mod_eq_of_lt halt]
        by_cases h1 : n₁ % g = a
        · have h12 : n₁ ≡ n₂ [MOD g] ↔ n₂ % g = a := by
            unfold Nat.ModEq; rw [h1, eq_comm]
          split_ifs <;> simp_all
        · simp [hm1, h1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
      have hmem : n₁ % g ∈ reduced g ↔ n₁.Coprime g := by
        simp only [reduced, mem_filter, mem_range, Nat.mod_lt _ hg, true_and]
        unfold Nat.Coprime; rw [← Nat.gcd_rec, Nat.gcd_comm]
      by_cases hc1 : n₁.Coprime d₁
      · have hng : n₁.Coprime g := by
          rw [← hg_eq]; exact hc1.coprime_dvd_right (Nat.gcd_dvd_left d₁ d₂)
        rw [ite_eq_left (hmem.2 hng)]
        by_cases hc2 : n₂.Coprime d₂ <;> by_cases hmod : n₁ ≡ n₂ [MOD g] <;>
          simp [hc2, hmod]
      · split_ifs <;> simp_all
    rw [hrhs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    split_ifs <;> ring
  -- Step 2: evaluate the Mgram part as `(c / L) * copSum(d₁ * g) * copSum(d₂ * g) / φ(g)`.
  have hMg : ∑ n₁ ∈ s, ∑ n₂ ∈ s, α n₁ * α n₂ *
      (mainInd n₁ d₁ * mainInd n₂ d₂ * (c * (Nat.totient L : ℝ) / (L : ℝ))) =
      (c / (L : ℝ)) * (copSum s α (d₁ * g) * copSum s α (d₂ * g) / (Nat.totient g : ℝ)) := by
    have hgd1 : g ∣ d₁ := hg_eq ▸ Nat.gcd_dvd_left d₁ d₂
    have hgd2 : g ∣ d₂ := hg_eq ▸ Nat.gcd_dvd_right d₁ d₂
    rw [copSum_eq_of_dvd_mul s α hgd1, copSum_eq_of_dvd_mul s α hgd2]
    have hcop : copSum s α d₁ * copSum s α d₂ =
        ∑ n₁ ∈ s, ∑ n₂ ∈ s, α n₁ * α n₂ *
          ((if n₁.Coprime d₁ then (1 : ℝ) else 0) * (if n₂.Coprime d₂ then 1 else 0)) := by
      unfold copSum
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
      split_ifs <;> ring
    rw [hcop, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n₂ _ => ?_
    unfold mainInd
    have hφL : (0 : ℝ) < (Nat.totient L : ℝ) := by
      exact_mod_cast Nat.totient_pos.2 (Nat.lcm_pos hd₁ hd₂)
    have hratio : (Nat.totient L : ℝ) / ((Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ)) =
        1 / (Nat.totient g : ℝ) := by
      rw [hφmul]; field_simp
    calc α n₁ * α n₂ *
          ((if n₁.Coprime d₁ then 1 else 0) / (Nat.totient d₁ : ℝ) *
            ((if n₂.Coprime d₂ then 1 else 0) / (Nat.totient d₂ : ℝ)) *
            (c * (Nat.totient L : ℝ) / (L : ℝ)))
        = (c / (L : ℝ)) * (α n₁ * α n₂ *
            ((if n₁.Coprime d₁ then 1 else 0) * (if n₂.Coprime d₂ then 1 else 0))) *
            ((Nat.totient L : ℝ) / ((Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ))) := by ring
      _ = (c / (L : ℝ)) * (α n₁ * α n₂ *
            ((if n₁.Coprime d₁ then 1 else 0) * (if n₂.Coprime d₂ then 1 else 0))) *
            (1 / (Nat.totient g : ℝ)) := by rw [hratio]
      _ = _ := by ring
  -- Step 3: subtract and use orthogonality of `apDisc` (`sum_reduced_apSum`).
  have hsub : ∑ a ∈ reduced g, apDisc s α g a d₁ * apDisc s α g a d₂ =
      (∑ a ∈ reduced g, apSum s α g a d₁ * apSum s α g a d₂) -
        copSum s α (d₁ * g) * copSum s α (d₂ * g) / (Nat.totient g : ℝ) := by
    set μ₁ := copSum s α (d₁ * g) / (Nat.totient g : ℝ)
    set μ₂ := copSum s α (d₂ * g) / (Nat.totient g : ℝ)
    have hsum1 : ∑ a ∈ reduced g, apSum s α g a d₁ = copSum s α (d₁ * g) :=
      sum_reduced_apSum s α hg d₁
    have hsum2 : ∑ a ∈ reduced g, apSum s α g a d₂ = copSum s α (d₂ * g) :=
      sum_reduced_apSum s α hg d₂
    calc ∑ a ∈ reduced g, apDisc s α g a d₁ * apDisc s α g a d₂
        = ∑ a ∈ reduced g, (apSum s α g a d₁ * apSum s α g a d₂ -
            apSum s α g a d₁ * μ₂ - μ₁ * apSum s α g a d₂ + μ₁ * μ₂) := by
          refine Finset.sum_congr rfl fun a _ => by unfold apDisc; ring
      _ = (∑ a ∈ reduced g, apSum s α g a d₁ * apSum s α g a d₂) -
            (∑ a ∈ reduced g, apSum s α g a d₁) * μ₂ -
            μ₁ * (∑ a ∈ reduced g, apSum s α g a d₂) +
            ((reduced g).card : ℝ) * (μ₁ * μ₂) := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
      _ = (∑ a ∈ reduced g, apSum s α g a d₁ * apSum s α g a d₂) -
            copSum s α (d₁ * g) * copSum s α (d₂ * g) / (Nat.totient g : ℝ) := by
          rw [hsum1, hsum2, card_reduced]
          simp only [μ₁, μ₂]
          field_simp
          ring
  have hdrop : ∑ a ∈ reduced g, apDisc s α g a d₁ * apDisc s α g a d₂ =
      ∑ a ∈ reduced g, apDisc s α g a m₁ * apDisc s α g a m₂ := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hac : a.Coprime g := (mem_filter.1 ha).2
    rw [apDisc_eq_drop_factor s α hac, apDisc_eq_drop_factor s α hac]
  simp_rw [mul_sub, Finset.sum_sub_distrib, hg_eq]
  rw [hS3, hMg, ← mul_sub, ← hsub, hdrop]

/-! ### Part 3: Variance `E(g, m)`, Pythagoras, and `AuxBound` transfer -/

/-- The reduced-residue variance `E(g, m) = ∑_{a ∈ reduced g} apDisc(dyadic U, α, g, a, m)²`. -/
private noncomputable def apVar (U : ℝ) (α : ℕ → ℝ) (g m : ℕ) : ℝ :=
  ∑ a ∈ reduced g, apDisc (dyadic U) α g a m ^ 2

private lemma apVar_nonneg (U : ℝ) (α : ℕ → ℝ) (g m : ℕ) : 0 ≤ apVar U α g m :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma apVar_le_trivial {U : ℝ} {α : ℕ → ℝ} (hU : 1 / 2 < U)
    (hα : ∀ n, |α n| ≤ 1) {g : ℕ} (hg : 0 < g) (m : ℕ) :
    apVar U α g m ≤ 3 * U ^ 2 / (g : ℝ) + 3 * U := by
  have hφ : (0 : ℝ) < (Nat.totient g : ℝ) := by exact_mod_cast Nat.totient_pos.2 hg
  have hpyth : apVar U α g m ≤ ∑ a ∈ reduced g, apSum (dyadic U) α g a m ^ 2 := by
    unfold apVar
    set μ := copSum (dyadic U) α (m * g) / (Nat.totient g : ℝ)
    have hsum : ∑ a ∈ reduced g, apSum (dyadic U) α g a m = copSum (dyadic U) α (m * g) :=
      sum_reduced_apSum (dyadic U) α hg m
    have hexp : ∑ a ∈ reduced g, apDisc (dyadic U) α g a m ^ 2 =
        (∑ a ∈ reduced g, apSum (dyadic U) α g a m ^ 2) -
          copSum (dyadic U) α (m * g) ^ 2 / (Nat.totient g : ℝ) := by
      calc ∑ a ∈ reduced g, apDisc (dyadic U) α g a m ^ 2
          = ∑ a ∈ reduced g, (apSum (dyadic U) α g a m ^ 2 -
              2 * μ * apSum (dyadic U) α g a m + μ ^ 2) := by
            refine Finset.sum_congr rfl fun a _ => by unfold apDisc; ring
        _ = (∑ a ∈ reduced g, apSum (dyadic U) α g a m ^ 2) -
              2 * μ * (∑ a ∈ reduced g, apSum (dyadic U) α g a m) +
              ((reduced g).card : ℝ) * μ ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, nsmul_eq_mul]
        _ = (∑ a ∈ reduced g, apSum (dyadic U) α g a m ^ 2) -
              copSum (dyadic U) α (m * g) ^ 2 / (Nat.totient g : ℝ) := by
            rw [hsum, card_reduced]; simp only [μ]; field_simp; ring
    rw [hexp]
    have : 0 ≤ copSum (dyadic U) α (m * g) ^ 2 / (Nat.totient g : ℝ) := by positivity
    linarith
  have hmax : ∀ a ∈ reduced g, |apSum (dyadic U) α g a m| ≤ U / (g : ℝ) + 1 := by
    intro a _
    unfold apSum
    refine le_trans (abs_sum_le_card _ _ hα) ?_
    have hsub : (dyadic U).filter (fun n => n ≡ a [MOD g] ∧ n.Coprime m) ⊆
        (dyadic U).filter (fun n => n ≡ a [MOD g]) :=
      fun n hn => by simp only [mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub)
      (card_filter_modEq_Ico_le_real (by linarith) hg (Nat.le_ceil U)
        (Nat.ceil_lt_add_one (by linarith)).le)
  have hl1 : ∑ a ∈ reduced g, |apSum (dyadic U) α g a m| ≤ 3 * U := by
    calc ∑ a ∈ reduced g, |apSum (dyadic U) α g a m|
        ≤ ∑ a ∈ reduced g, ∑ n ∈ (dyadic U).filter (fun n => n ≡ a [MOD g] ∧ n.Coprime m),
            (1 : ℝ) := by
          refine Finset.sum_le_sum fun a _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun n _ => hα n)
      _ = ∑ a ∈ reduced g, apSum (dyadic U) (fun _ => 1) g a m := rfl
      _ = copSum (dyadic U) (fun _ => 1) (m * g) := sum_reduced_apSum _ _ hg m
      _ ≤ ((dyadic U).card : ℝ) := by
          unfold copSum
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast Finset.card_filter_le _ _
      _ ≤ U + 1 := card_Ico_le_real (by linarith) (Nat.le_ceil U)
            (Nat.ceil_lt_add_one (by linarith)).le
      _ ≤ 3 * U := by linarith
  calc apVar U α g m
      ≤ ∑ a ∈ reduced g, apSum (dyadic U) α g a m ^ 2 := hpyth
    _ ≤ ∑ a ∈ reduced g, (U / (g : ℝ) + 1) * |apSum (dyadic U) α g a m| := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [← sq_abs, sq]
        exact mul_le_mul_of_nonneg_right (hmax a ha) (abs_nonneg _)
    _ = (U / (g : ℝ) + 1) * ∑ a ∈ reduced g, |apSum (dyadic U) α g a m| := by
        rw [← Finset.mul_sum]
    _ ≤ (U / (g : ℝ) + 1) * (3 * U) :=
        mul_le_mul_of_nonneg_left hl1 (by positivity)
    _ = 3 * U ^ 2 / (g : ℝ) + 3 * U := by ring

private lemma abs_apDisc_dyadic_sub_Ico {U : ℝ} {α : ℕ → ℝ} {A₀ B₀ : ℕ}
    (hα : ∀ n, |α n| ≤ 1) (hA : U ≤ A₀) (hB : (B₀ : ℝ) ≤ 2 * U + 1)
    (hsupp : ∀ n, α n ≠ 0 → A₀ ≤ n ∧ n < B₀) {j h k : ℕ} (hj : 0 < j) :
    |apDisc (dyadic U) α j h k - apDisc (Ico A₀ B₀) α j h k| ≤ 2 := by
  have hdiff : ∀ (P : ℕ → Prop) [DecidablePred P],
      |∑ n ∈ (dyadic U).filter P, α n - ∑ n ∈ (Ico A₀ B₀).filter P, α n| ≤ 1 := by
    intro P _
    set S₁ := (dyadic U).filter (fun n => P n ∧ α n ≠ 0)
    set S₂ := (Ico A₀ B₀).filter (fun n => P n ∧ α n ≠ 0)
    have heq1 : ∑ n ∈ (dyadic U).filter P, α n = ∑ n ∈ S₁, α n := by
      symm
      refine Finset.sum_subset (fun n hn => by simp only [S₁, mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩)
        (fun n hn hnot => by simp only [S₁, mem_filter] at hn hnot; tauto)
    have heq2 : ∑ n ∈ (Ico A₀ B₀).filter P, α n = ∑ n ∈ S₂, α n := by
      symm
      refine Finset.sum_subset (fun n hn => by simp only [S₂, mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩)
        (fun n hn hnot => by simp only [S₂, mem_filter] at hn hnot; tauto)
    have hsub : S₁ ⊆ S₂ := by
      intro n hn
      simp only [S₁, S₂, mem_filter, mem_Ico] at hn ⊢
      exact ⟨hsupp n hn.2.2, hn.2⟩
    have hsdiff : S₂ \ S₁ ⊆ {⌈2 * U⌉₊} := by
      intro n hn
      simp only [Finset.mem_sdiff, S₁, S₂, mem_filter, dyadic, mem_Ico, Finset.mem_singleton] at hn ⊢
      have hge : ⌈U⌉₊ ≤ n := Nat.ceil_le.2 (le_trans hA (by exact_mod_cast hn.1.1.1))
      have hnotlt : ¬ n < ⌈2 * U⌉₊ := fun hlt => hn.2 ⟨⟨hge, hlt⟩, hn.1.2⟩
      have hle : n ≤ ⌈2 * U⌉₊ := by
        by_contra hgt
        push Not at hgt
        have h1 : (⌈2 * U⌉₊ + 1 : ℕ) ≤ n := hgt
        have h2 : (n + 1 : ℕ) ≤ B₀ := hn.1.1.2
        have h3 : ((⌈2 * U⌉₊ + 2 : ℕ) : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast (show ⌈2 * U⌉₊ + 2 ≤ B₀ by omega)
        have h4 : 2 * U ≤ (⌈2 * U⌉₊ : ℝ) := Nat.le_ceil _
        push_cast at h3
        linarith
      omega
    rw [heq1, heq2, ← Finset.sum_sdiff hsub]
    have hcancel : (∑ x ∈ S₁, α x) - ((∑ x ∈ S₂ \ S₁, α x) + ∑ x ∈ S₁, α x) =
        -(∑ x ∈ S₂ \ S₁, α x) := by ring
    rw [hcancel, abs_neg]
    calc |∑ x ∈ S₂ \ S₁, α x| ≤ ((S₂ \ S₁).card : ℝ) := abs_sum_le_card _ _ hα
      _ ≤ (({⌈2 * U⌉₊} : Finset ℕ).card : ℝ) := by exact_mod_cast Finset.card_le_card hsdiff
      _ = 1 := by simp
  have h1 := hdiff (fun n => n ≡ h [MOD j] ∧ n.Coprime k)
  have h2 := hdiff (fun n => n.Coprime (k * j))
  have hφ : (1 : ℝ) ≤ (Nat.totient j : ℝ) := by exact_mod_cast Nat.totient_pos.2 hj
  unfold apDisc apSum copSum
  have hrew : (∑ n ∈ (dyadic U).filter (fun n => n ≡ h [MOD j] ∧ n.Coprime k), α n -
        (∑ n ∈ (dyadic U).filter (fun n => n.Coprime (k * j)), α n) / (Nat.totient j : ℝ)) -
      (∑ n ∈ (Ico A₀ B₀).filter (fun n => n ≡ h [MOD j] ∧ n.Coprime k), α n -
        (∑ n ∈ (Ico A₀ B₀).filter (fun n => n.Coprime (k * j)), α n) / (Nat.totient j : ℝ)) =
      (∑ n ∈ (dyadic U).filter (fun n => n ≡ h [MOD j] ∧ n.Coprime k), α n -
        ∑ n ∈ (Ico A₀ B₀).filter (fun n => n ≡ h [MOD j] ∧ n.Coprime k), α n) -
      (∑ n ∈ (dyadic U).filter (fun n => n.Coprime (k * j)), α n -
        ∑ n ∈ (Ico A₀ B₀).filter (fun n => n.Coprime (k * j)), α n) / (Nat.totient j : ℝ) := by
    ring
  rw [hrew]
  have hdiv : |(∑ n ∈ (dyadic U).filter (fun n => n.Coprime (k * j)), α n -
        ∑ n ∈ (Ico A₀ B₀).filter (fun n => n.Coprime (k * j)), α n) / (Nat.totient j : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos (a := (Nat.totient j : ℝ)) (by linarith)]
    exact (div_le_one (by linarith)).2 (le_trans h2 hφ)
  exact le_trans (abs_sub _ _) (by linarith)

/-! ### Part 4: Gallagher Sobolev, Parseval, and Multiplicative Large Sieve -/

private lemma hasDerivAt_norm_sq {g g' : ℝ → ℂ} (hg : ∀ t, HasDerivAt g (g' t) t) (t : ℝ) :
    HasDerivAt (fun s => ‖g s‖ ^ 2) (2 * (g t).re * (g' t).re + 2 * (g t).im * (g' t).im) t := by
  have hre : HasDerivAt (fun s => (g s).re) (g' t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hg t)
  have him : HasDerivAt (fun s => (g s).im) (g' t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hg t)
  have hsum : HasDerivAt (fun s => (g s).re ^ 2 + (g s).im ^ 2)
      (2 * (g t).re * (g' t).re + 2 * (g t).im * (g' t).im) t := by
    have h1 := hre.pow 2
    have h2 := him.pow 2
    convert h1.add h2 using 1
    ring
  have heq : (fun s => ‖g s‖ ^ 2) = (fun s => (g s).re ^ 2 + (g s).im ^ 2) := by
    ext s; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rwa [heq]

private lemma gallagher_sobolev {g g' : ℝ → ℂ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hg' : Continuous g') (θ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ‖g θ‖ ^ 2 ≤ δ⁻¹ * (∫ t in (θ - δ / 2)..(θ + δ / 2), ‖g t‖ ^ 2) +
      2 * ∫ t in (θ - δ / 2)..(θ + δ / 2), ‖g t‖ * ‖g' t‖ := by
  have hg_cont : Continuous g := continuous_iff_continuousAt.2 fun t => (hg t).continuousAt
  set a := θ - δ / 2
  set b := θ + δ / 2
  set D : ℝ → ℝ := fun s => 2 * (g s).re * (g' s).re + 2 * (g s).im * (g' s).im
  have hD_cont : Continuous D := by
    have h1 := Complex.continuous_re.comp hg_cont
    have h2 := Complex.continuous_re.comp hg'
    have h3 := Complex.continuous_im.comp hg_cont
    have h4 := Complex.continuous_im.comp hg'
    fun_prop
  have hD_bound : ∀ s : ℝ, |D s| ≤ 2 * (‖g s‖ * ‖g' s‖) := by
    intro s
    have hcs : ((g s).re * (g' s).re + (g s).im * (g' s).im) ^ 2 ≤
        ((g s).re ^ 2 + (g s).im ^ 2) * ((g' s).re ^ 2 + (g' s).im ^ 2) := by
      nlinarith [sq_nonneg ((g s).re * (g' s).im - (g s).im * (g' s).re)]
    have hsq : |D s| ^ 2 ≤ (2 * (‖g s‖ * ‖g' s‖)) ^ 2 := by
      rw [sq_abs]
      have hn1 : ‖g s‖ ^ 2 = (g s).re ^ 2 + (g s).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hn2 : ‖g' s‖ ^ 2 = (g' s).re ^ 2 + (g' s).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      calc D s ^ 2 = 4 * ((g s).re * (g' s).re + (g s).im * (g' s).im) ^ 2 := by simp only [D]; ring
        _ ≤ 4 * (‖g s‖ ^ 2 * ‖g' s‖ ^ 2) := by rw [hn1, hn2]; linarith
        _ = (2 * (‖g s‖ * ‖g' s‖)) ^ 2 := by ring
    nlinarith [abs_nonneg (D s), mul_nonneg (norm_nonneg (g s)) (norm_nonneg (g' s))]
  set J : ℝ := 2 * ∫ s in a..b, ‖g s‖ * ‖g' s‖
  have hab : a ≤ b := by simp only [a, b]; linarith
  have hpt : ∀ t ∈ Set.Icc a b, ‖g θ‖ ^ 2 ≤ ‖g t‖ ^ 2 + J := by
    intro t ht
    have hftc : ∫ s in t..θ, D s = ‖g θ‖ ^ 2 - ‖g t‖ ^ 2 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hasDerivAt_norm_sq hg s) (hD_cont.intervalIntegrable _ _)
    have hD_int_ab : |∫ s in t..θ, D s| ≤ ∫ s in a..b, |D s| := by
      rcases le_total t θ with hle | hle
      · have h1 := intervalIntegral.abs_integral_le_integral_abs (f := D) (μ := volume) hle
        have h2 : ∫ s in a..b, |D s| =
            (∫ s in a..t, |D s|) + (∫ s in t..θ, |D s|) + (∫ s in θ..b, |D s|) := by
          rw [intervalIntegral.integral_add_adjacent_intervals
            (hD_cont.abs.intervalIntegrable _ _) (hD_cont.abs.intervalIntegrable _ _),
            intervalIntegral.integral_add_adjacent_intervals
              (hD_cont.abs.intervalIntegrable _ _) (hD_cont.abs.intervalIntegrable _ _)]
        have hnn1 : 0 ≤ ∫ s in a..t, |D s| :=
          intervalIntegral.integral_nonneg ht.1 fun _ _ => abs_nonneg _
        have hnn2 : 0 ≤ ∫ s in θ..b, |D s| :=
          intervalIntegral.integral_nonneg (by simp only [b]; linarith) fun _ _ => abs_nonneg _
        linarith
      · rw [intervalIntegral.integral_symm, abs_neg]
        have h1 := intervalIntegral.abs_integral_le_integral_abs (f := D) (μ := volume) hle
        have h2 : ∫ s in a..b, |D s| =
            (∫ s in a..θ, |D s|) + (∫ s in θ..t, |D s|) + (∫ s in t..b, |D s|) := by
          rw [intervalIntegral.integral_add_adjacent_intervals
            (hD_cont.abs.intervalIntegrable _ _) (hD_cont.abs.intervalIntegrable _ _),
            intervalIntegral.integral_add_adjacent_intervals
              (hD_cont.abs.intervalIntegrable _ _) (hD_cont.abs.intervalIntegrable _ _)]
        have hnn1 : 0 ≤ ∫ s in a..θ, |D s| :=
          intervalIntegral.integral_nonneg (by simp only [a]; linarith) fun _ _ => abs_nonneg _
        have hnn2 : 0 ≤ ∫ s in t..b, |D s| :=
          intervalIntegral.integral_nonneg ht.2 fun _ _ => abs_nonneg _
        linarith
    have hJ : ∫ s in a..b, |D s| ≤ J := by
      calc ∫ s in a..b, |D s|
          ≤ ∫ s in a..b, 2 * (‖g s‖ * ‖g' s‖) :=
            intervalIntegral.integral_mono_on hab
              (hD_cont.abs.intervalIntegrable _ _)
              ((continuous_const.mul (hg_cont.norm.mul hg'.norm)).intervalIntegrable _ _)
              fun s _ => hD_bound s
        _ = J := by rw [intervalIntegral.integral_const_mul]
    have habs : ‖g θ‖ ^ 2 - ‖g t‖ ^ 2 ≤ J := by
      have := le_abs_self (‖g θ‖ ^ 2 - ‖g t‖ ^ 2)
      rw [← hftc] at this
      linarith
    linarith
  have hlen : b - a = δ := by simp only [a, b]; ring
  have hg2_int : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume a b :=
    (by fun_prop : Continuous fun t => ‖g t‖ ^ 2).intervalIntegrable _ _
  have hint : δ * ‖g θ‖ ^ 2 ≤ (∫ t in a..b, ‖g t‖ ^ 2) + δ * J := by
    calc δ * ‖g θ‖ ^ 2 = ∫ _t in a..b, ‖g θ‖ ^ 2 := by
          rw [intervalIntegral.integral_const, hlen, smul_eq_mul]
      _ ≤ ∫ t in a..b, (‖g t‖ ^ 2 + J) :=
          intervalIntegral.integral_mono_on hab intervalIntegrable_const
            (hg2_int.add intervalIntegrable_const) hpt
      _ = (∫ t in a..b, ‖g t‖ ^ 2) + δ * J := by
          rw [intervalIntegral.integral_add hg2_int intervalIntegrable_const,
            intervalIntegral.integral_const, hlen, smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left hint (inv_nonneg.2 hδ.le)
  rw [← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul, mul_add, ← mul_assoc,
    inv_mul_cancel₀ hδ.ne', one_mul] at hmul
  exact hmul

private lemma sum_intervalIntegral_disjoint_le {T : Finset ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hin : ∀ θ ∈ T, δ / 2 ≤ θ ∧ θ + δ / 2 ≤ 1)
    (hsep : ∀ θ₁ ∈ T, ∀ θ₂ ∈ T, θ₁ ≠ θ₂ → δ ≤ |θ₁ - θ₂|)
    {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) :
    ∑ θ ∈ T, ∫ t in (θ - δ / 2)..(θ + δ / 2), f t ≤ ∫ t in (0 : ℝ)..1, f t := by
  have hstep : ∀ θ ∈ T,
      ∫ t in (θ - δ / 2)..(θ + δ / 2), f t = ∫ t in Set.Ioo (θ - δ / 2) (θ + δ / 2), f t := by
    intro θ _
    rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [Finset.sum_congr rfl hstep, intervalIntegral.integral_of_le (by norm_num),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hdisj : Set.PairwiseDisjoint (T : Set ℝ) (fun θ => Set.Ioo (θ - δ / 2) (θ + δ / 2)) := by
    intro θ₁ h₁ θ₂ h₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht1 ht2
    have hd := hsep θ₁ h₁ θ₂ h₂ hne
    have hlt : |θ₁ - θ₂| < δ := abs_lt.2 ⟨by linarith [ht1.2, ht2.1], by linarith [ht1.1, ht2.2]⟩
    linarith
  have hmeas : ∀ θ ∈ T, MeasurableSet (Set.Ioo (θ - δ / 2) (θ + δ / 2)) :=
    fun _ _ => measurableSet_Ioo
  have hint_all : IntegrableOn f (Set.Ioo (0 : ℝ) 1) volume :=
    (hf.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hsub : ∀ θ ∈ T, Set.Ioo (θ - δ / 2) (θ + δ / 2) ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro θ hθ t ht
    have h := hin θ hθ
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hint_each : ∀ θ ∈ T, IntegrableOn f (Set.Ioo (θ - δ / 2) (θ + δ / 2)) volume :=
    fun θ hθ => hint_all.mono_set (hsub θ hθ)
  rw [← MeasureTheory.integral_biUnion_finset T hmeas hdisj hint_each]
  exact MeasureTheory.setIntegral_mono_set hint_all
    (Filter.Eventually.of_forall hf0)
    (Filter.Eventually.of_forall fun t ht => by
      simp only [Set.mem_iUnion] at ht
      obtain ⟨θ, hθ, ht'⟩ := ht
      exact hsub θ hθ ht')

private lemma integral_mul_le_sqrt_mul_sqrt {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hu0 : ∀ t, 0 ≤ u t) (hv0 : ∀ t, 0 ≤ v t) :
    ∫ t in (0 : ℝ)..1, u t * v t ≤
      Real.sqrt (∫ t in (0 : ℝ)..1, u t ^ 2) * Real.sqrt (∫ t in (0 : ℝ)..1, v t ^ 2) := by
  set A := ∫ t in (0 : ℝ)..1, u t ^ 2
  set B := ∫ t in (0 : ℝ)..1, v t ^ 2
  set C := ∫ t in (0 : ℝ)..1, u t * v t
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  have hB : 0 ≤ B := intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  have hquad : ∀ r : ℝ, 0 ≤ r ^ 2 * A - 2 * r * C + B := by
    intro r
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (r * u t - v t) ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
    have hexp : ∫ t in (0 : ℝ)..1, (r * u t - v t) ^ 2 = r ^ 2 * A - 2 * r * C + B := by
      have h1 : ∀ t, (r * u t - v t) ^ 2 =
          r ^ 2 * u t ^ 2 - 2 * r * (u t * v t) + v t ^ 2 := fun t => by ring
      simp_rw [h1]
      have hi1 : IntervalIntegrable (fun t => r ^ 2 * u t ^ 2) volume 0 1 :=
        (by fun_prop : Continuous fun t => r ^ 2 * u t ^ 2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t => 2 * r * (u t * v t)) volume 0 1 :=
        (by fun_prop : Continuous fun t => 2 * r * (u t * v t)).intervalIntegrable _ _
      have hi3 : IntervalIntegrable (fun t => v t ^ 2) volume 0 1 :=
        (by fun_prop : Continuous fun t => v t ^ 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    linarith
  have hC : 0 ≤ C := intervalIntegral.integral_nonneg (by norm_num) fun t _ =>
    mul_nonneg (hu0 t) (hv0 t)
  rcases eq_or_lt_of_le hA with hA0 | hApos
  · have hC0 : C = 0 := by
      by_contra hne
      have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hne)
      have h := hquad ((B + 1) / (2 * C))
      rw [← hA0] at h
      have : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp
      linarith
    rw [hC0, ← hA0]; simp
  · have h := hquad (C / A)
    have h1 : (C / A) ^ 2 * A - 2 * (C / A) * C + B = B - C ^ 2 / A := by field_simp; ring
    have hsq : C ^ 2 ≤ A * B := by
      rw [h1] at h
      have h2 : C ^ 2 / A ≤ B := by linarith
      exact (div_le_iff₀ hApos).1 h2 |>.trans_eq (mul_comm B A)
    calc C = Real.sqrt (C ^ 2) := (Real.sqrt_sq hC).symm
      _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

private lemma intervalIntegral_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun t => ∑ j ∈ s, f j t) volume a b := by
      have h := IntervalIntegrable.sum s fun j hj => hf j (Finset.mem_insert_of_mem hj)
      have heq : (∑ j ∈ s, f j) = (fun t => ∑ j ∈ s, f j t) := by
        funext t; simp [Finset.sum_apply]
      rwa [heq] at h
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi hfs, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_exp_int (k : ℤ) :
    ∫ t in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right hk]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      simp only [c, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
        Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, hk, or_self, not_false_eq_true]
    have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ)) / c)
        (Complex.exp (c * (t : ℂ))) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => c * (s : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      have h2 := h1.cexp.div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h2
    have hcont : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont.intervalIntegrable _ _)]
    have hexp1 : Complex.exp c = 1 := by
      simp only [c]
      rw [show (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hexp1]

private lemma parseval_trig_poly (s : Finset ℕ) (a : ℕ → ℂ) :
    ∫ t in (0 : ℝ)..1, ‖∑ n ∈ s, a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))‖ ^ 2 =
      ∑ n ∈ s, ‖a n‖ ^ 2 := by
  set f : ℝ → ℂ := fun t => ∑ n ∈ s, a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ))
  have hexp : ∀ t : ℝ, (‖f t‖ ^ 2 : ℂ) =
      ∑ n ∈ s, ∑ m ∈ s, a n * star (a m) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
    intro t
    have hsq : (‖f t‖ ^ 2 : ℂ) = f t * star (f t) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hsq]
    simp only [f, star_sum, star_mul, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    have hst : star (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast]
      ring
    rw [hst]
    calc a n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) *
          (Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ))) * star (a m))
        = a n * star (a m) *
            (Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (t : ℂ)) *
              Complex.exp (-(2 * Real.pi * Complex.I * (m : ℂ) * (t : ℂ)))) := by ring
      _ = a n * star (a m) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)) := by
          rw [← Complex.exp_add]; congr 2; push_cast; ring
  have hC : ((∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2 : ℝ) : ℂ) = ((∑ n ∈ s, ‖a n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [Complex.ofReal_pow, hexp]
    rw [intervalIntegral_finset_sum_complex s _ 0 1 fun n _ =>
      (by fun_prop : Continuous fun t : ℝ => ∑ m ∈ s, a n * star (a m) *
        Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ))).intervalIntegrable _ _]
    have hinner : ∀ n ∈ s,
        ∫ t in (0 : ℝ)..1, ∑ m ∈ s, a n * star (a m) *
          Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)) =
        ((‖a n‖ ^ 2 : ℝ) : ℂ) := by
      intro n hn
      rw [intervalIntegral_finset_sum_complex s _ 0 1 fun m _ =>
        (by fun_prop : Continuous fun t : ℝ => a n * star (a m) *
          Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ))).intervalIntegrable _ _]
      have hterm : ∀ m ∈ s,
          ∫ t in (0 : ℝ)..1, a n * star (a m) *
            Complex.exp (2 * Real.pi * Complex.I * (((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * (t : ℂ)) =
          if m = n then ((‖a n‖ ^ 2 : ℝ) : ℂ) else 0 := by
        intro m _
        rw [intervalIntegral.integral_const_mul, integral_exp_int]
        by_cases hmn : m = n
        · subst hmn
          simp only [sub_self, ite_true, mul_one, Complex.star_def, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        · have hne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
          simp [hne, hmn]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s n, ite_eq_left hn]
    rw [Finset.sum_congr rfl hinner, Complex.ofReal_sum]
  exact Complex.ofReal_injective hC

private lemma additive_large_sieve_farey (U : ℝ) (c : ℕ → ℂ) {F : ℕ} (hF : 1 ≤ F)
    (hU : 1 / 2 < U) :
    ∑ f ∈ Ioc F (2 * F), ∑ a ∈ reduced f,
        ‖∑ n ∈ dyadic U, c n *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((a : ℝ) / (f : ℝ) : ℂ))‖ ^ 2 ≤
      (4 * (F : ℝ) ^ 2 + 8 * Real.pi * U) * ∑ n ∈ dyadic U, ‖c n‖ ^ 2 := by
  set n₀ : ℕ := ⌈U⌉₊
  -- Shifted trigonometric polynomial `g(t) = ∑_{n ∈ dyadic U} c n * e((n - n₀) t)` has `‖g(t)‖ = ‖S(t)‖`.
  set g : ℝ → ℂ := fun t => ∑ n ∈ dyadic U,
    c n * Complex.exp (2 * Real.pi * Complex.I * ((n - n₀ : ℕ) : ℂ) * (t : ℂ))
  set g' : ℝ → ℂ := fun t => ∑ n ∈ dyadic U,
    (2 * Real.pi * Complex.I * ((n - n₀ : ℕ) : ℂ) * c n) *
      Complex.exp (2 * Real.pi * Complex.I * ((n - n₀ : ℕ) : ℂ) * (t : ℂ))
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have hsum := HasDerivAt.fun_sum (u := dyadic U) (x := t)
      (A := fun n s => c n * Complex.exp (2 * Real.pi * Complex.I * ((n - n₀ : ℕ) : ℂ) * (s : ℂ)))
      (A' := fun n => (2 * Real.pi * Complex.I * ((n - n₀ : ℕ) : ℂ) * c n) *
        Complex.exp (2 * Real.pi * Complex.I * ((n - n₀ : ℕ) : ℂ) * (t : ℂ)))
      (fun n _ => by
        have h1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * Complex.I * ((n - n₀ : ℕ) : ℂ) * (s : ℂ))
            (2 * Real.pi * Complex.I * ((n - n₀ : ℕ) : ℂ)) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
            (2 * Real.pi * Complex.I * ((n - n₀ : ℕ) : ℂ))
        have h2 := h1.cexp.const_mul (c n)
        convert h2 using 1; ring)
    exact hsum
  have hg_cont : Continuous g := continuous_iff_continuousAt.2 fun t => (hg_deriv t).continuousAt
  have hg'_cont : Continuous g' := by fun_prop
  have hnorm_eq : ∀ θ : ℝ,
      ‖∑ n ∈ dyadic U, c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ))‖ =
      ‖g θ‖ := by
    intro θ
    have hfac : ∑ n ∈ dyadic U, c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (θ : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (n₀ : ℂ) * (θ : ℂ)) * g θ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hge : n₀ ≤ n := (mem_Ico.1 hn).1
      have hadd : (n : ℂ) = (n₀ : ℂ) + ((n - n₀ : ℕ) : ℂ) := by exact_mod_cast (Nat.add_sub_cancel' hge).symm
      rw [hadd, mul_left_comm, ← Complex.exp_add]
      congr 2; ring
    rw [hfac, norm_mul]
    have hunit : ‖Complex.exp (2 * Real.pi * Complex.I * (n₀ : ℂ) * (θ : ℂ))‖ = 1 := by
      rw [show (2 : ℂ) * Real.pi * Complex.I * (n₀ : ℂ) * (θ : ℂ) =
        (((2 * Real.pi * (n₀ : ℝ) * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hunit, one_mul]
  -- Embed the Farey pairs into `T : Finset ℝ`.
  set P := (Ioc F (2 * F)).sigma (fun f => reduced f)
  set φ : (Σ _ : ℕ, ℕ) → ℝ := fun p => (p.2 : ℝ) / (p.1 : ℝ)
  have hφ_inj : Set.InjOn φ (P : Set (Σ _ : ℕ, ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_coe, P, Finset.mem_sigma, mem_Ioc, reduced, mem_filter, mem_range] at hp₁ hp₂
    simp only [φ] at heq
    have hf1 : (0 : ℝ) < (p₁.1 : ℝ) := by exact_mod_cast (show 0 < p₁.1 by omega)
    have hf2 : (0 : ℝ) < (p₂.1 : ℝ) := by exact_mod_cast (show 0 < p₂.1 by omega)
    have hcross : (p₁.2 : ℝ) * (p₂.1 : ℝ) = (p₂.2 : ℝ) * (p₁.1 : ℝ) := by
      rwa [div_eq_div_iff hf1.ne' hf2.ne'] at heq
    have hnat : p₁.2 * p₂.1 = p₂.2 * p₁.1 := by exact_mod_cast hcross
    have hd1 : p₁.1 ∣ p₂.1 := hp₁.2.2.symm.dvd_of_dvd_mul_left ⟨p₂.2, by linarith⟩
    have hd2 : p₂.1 ∣ p₁.1 := hp₂.2.2.symm.dvd_of_dvd_mul_left ⟨p₁.2, by linarith⟩
    have hfeq : p₁.1 = p₂.1 := Nat.dvd_antisymm hd1 hd2
    have haeq : p₁.2 = p₂.2 :=
      Nat.eq_of_mul_eq_mul_right (show 0 < p₁.1 by omega) (by rw [← hfeq] at hnat; exact hnat)
    cases p₁; cases p₂; simp_all
  set T : Finset ℝ := P.image φ
  set δ : ℝ := 1 / (4 * (F : ℝ) ^ 2)
  have hFpos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF
  have hδ : 0 < δ := by positivity
  have hin : ∀ θ ∈ T, δ / 2 ≤ θ ∧ θ + δ / 2 ≤ 1 := by
    intro θ hθ
    obtain ⟨⟨f, a⟩, hp, rfl⟩ := Finset.mem_image.1 hθ
    simp only [P, Finset.mem_sigma, mem_Ioc, reduced, mem_filter, mem_range] at hp
    have hf2 : 2 ≤ f := by omega
    have ha1 : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      have hcop := hp.2.2
      rw [ha0, Nat.coprime_zero_left] at hcop
      omega
    have ha_le : a + 1 ≤ f := hp.2.1
    have hfR : (f : ℝ) ≤ 2 * (F : ℝ) := by exact_mod_cast hp.1.2
    have hfpos : (0 : ℝ) < (f : ℝ) := by positivity
    have hinv : δ / 2 ≤ 1 / (f : ℝ) := by
      simp only [δ]
      rw [div_div, div_le_div_iff₀ (by positivity) hfpos, one_mul]
      have hF1 : (1 : ℝ) ≤ (F : ℝ) := by exact_mod_cast hF
      nlinarith
    have h1 : (1 : ℝ) / (f : ℝ) ≤ (a : ℝ) / (f : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast ha1) hfpos.le
    have h2 : (a : ℝ) / (f : ℝ) + 1 / (f : ℝ) ≤ 1 := by
      rw [← add_div, div_le_one hfpos]
      exact_mod_cast ha_le
    exact ⟨le_trans hinv h1, by linarith⟩
  have hsep : ∀ θ₁ ∈ T, ∀ θ₂ ∈ T, θ₁ ≠ θ₂ → δ ≤ |θ₁ - θ₂| := by
    intro θ₁ h₁ θ₂ h₂ hne
    obtain ⟨⟨f₁, a₁⟩, hp₁, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨⟨f₂, a₂⟩, hp₂, rfl⟩ := Finset.mem_image.1 h₂
    simp only [P, Finset.mem_sigma, mem_Ioc] at hp₁ hp₂
    have hf1 : (0 : ℝ) < (f₁ : ℝ) := by exact_mod_cast (show 0 < f₁ by omega)
    have hf2 : (0 : ℝ) < (f₂ : ℝ) := by exact_mod_cast (show 0 < f₂ by omega)
    have hdiff : (a₁ : ℝ) / (f₁ : ℝ) - (a₂ : ℝ) / (f₂ : ℝ) =
        (((a₁ : ℤ) * (f₂ : ℤ) - (a₂ : ℤ) * (f₁ : ℤ) : ℤ) : ℝ) / ((f₁ : ℝ) * (f₂ : ℝ)) := by
      push_cast; field_simp
    have hnum_ne : (a₁ : ℤ) * (f₂ : ℤ) - (a₂ : ℤ) * (f₁ : ℤ) ≠ 0 := by
      intro hz
      apply hne
      simp only [φ]
      rw [div_eq_div_iff hf1.ne' hf2.ne']
      have hR : ((a₁ : ℤ) * (f₂ : ℤ) - (a₂ : ℤ) * (f₁ : ℤ) : ℝ) = 0 := by exact_mod_cast hz
      push_cast at hR
      linarith
    have hnum_ge : (1 : ℝ) ≤ |(((a₁ : ℤ) * (f₂ : ℤ) - (a₂ : ℤ) * (f₁ : ℤ) : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hnum_ne
    have hden_le : (f₁ : ℝ) * (f₂ : ℝ) ≤ 4 * (F : ℝ) ^ 2 := by
      have h1 : (f₁ : ℝ) ≤ 2 * (F : ℝ) := by exact_mod_cast hp₁.1.2
      have h2 : (f₂ : ℝ) ≤ 2 * (F : ℝ) := by exact_mod_cast hp₂.1.2
      nlinarith
    rw [show φ ⟨f₁, a₁⟩ = (a₁ : ℝ) / (f₁ : ℝ) from rfl,
      show φ ⟨f₂, a₂⟩ = (a₂ : ℝ) / (f₂ : ℝ) from rfl, hdiff, abs_div,
      abs_of_pos (mul_pos hf1 hf2)]
    calc δ = 1 / (4 * (F : ℝ) ^ 2) := rfl
      _ ≤ 1 / ((f₁ : ℝ) * (f₂ : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one (mul_pos hf1 hf2) hden_le
      _ ≤ |(((a₁ : ℤ) * (f₂ : ℤ) - (a₂ : ℤ) * (f₁ : ℤ) : ℤ) : ℝ)| / ((f₁ : ℝ) * (f₂ : ℝ)) :=
          div_le_div_of_nonneg_right hnum_ge (by positivity)
  -- Parseval for `g` and `g'`.
  have hL2_g : ∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2 = ∑ n ∈ dyadic U, ‖c n‖ ^ 2 := by
    have hinj : Set.InjOn (fun n : ℕ => n - n₀) (dyadic U : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 := (mem_Ico.1 hn₁).1; have h2 := (mem_Ico.1 hn₂).1
      simp only at heq; omega
    set S' := (dyadic U).image (fun n => n - n₀)
    set a' : ℕ → ℂ := fun k => c (k + n₀)
    have hg_eq : ∀ t : ℝ, g t = ∑ k ∈ S', a' k *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := by
      intro t
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hge : n₀ ≤ n := (mem_Ico.1 hn).1
      simp only [a', Nat.sub_add_cancel hge]
    simp_rw [hg_eq]
    rw [parseval_trig_poly S' a', Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hge : n₀ ≤ n := (mem_Ico.1 hn).1
    simp only [a', Nat.sub_add_cancel hge]
  have hL2_g' : ∫ t in (0 : ℝ)..1, ‖g' t‖ ^ 2 ≤
      (4 * Real.pi * U) ^ 2 * ∑ n ∈ dyadic U, ‖c n‖ ^ 2 := by
    have hinj : Set.InjOn (fun n : ℕ => n - n₀) (dyadic U : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ heq
      have h1 := (mem_Ico.1 hn₁).1; have h2 := (mem_Ico.1 hn₂).1
      simp only at heq; omega
    set S' := (dyadic U).image (fun n => n - n₀)
    set b' : ℕ → ℂ := fun k => 2 * Real.pi * Complex.I * (k : ℂ) * c (k + n₀)
    have hg'_eq : ∀ t : ℝ, g' t = ∑ k ∈ S', b' k *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := by
      intro t
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hge : n₀ ≤ n := (mem_Ico.1 hn).1
      simp only [b', Nat.sub_add_cancel hge]
    simp_rw [hg'_eq]
    rw [parseval_trig_poly S' b', Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    have hge : n₀ ≤ n := (mem_Ico.1 hn).1
    have hbd := mem_dyadic_bounds hn
    have hsub_le : ((n - n₀ : ℕ) : ℝ) ≤ 2 * U := by
      have h1 : (n - n₀ : ℕ) ≤ n := Nat.sub_le n n₀
      have h2 : ((n - n₀ : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      linarith [hbd.2.2]
    simp only [b', Nat.sub_add_cancel hge, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_natCast]
    have h1 : 2 * Real.pi * ((n - n₀ : ℕ) : ℝ) ≤ 4 * Real.pi * U := by
      nlinarith [Real.pi_pos]
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) h1 2) (sq_nonneg _)
  -- Combine Gallagher, disjoint intervals, Cauchy–Schwarz, and Parseval.
  have hrew_sum : ∑ f ∈ Ioc F (2 * F), ∑ a ∈ reduced f,
      ‖∑ n ∈ dyadic U, c n *
        Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((a : ℝ) / (f : ℝ) : ℂ))‖ ^ 2 =
      ∑ θ ∈ T, ‖g θ‖ ^ 2 := by
    rw [Finset.sum_image hφ_inj, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun a _ => ?_
    have heq := hnorm_eq ((a : ℝ) / (f : ℝ))
    simp only [Complex.ofReal_div] at heq
    rw [heq]
  rw [hrew_sum]
  calc ∑ θ ∈ T, ‖g θ‖ ^ 2
      ≤ ∑ θ ∈ T, (δ⁻¹ * (∫ t in (θ - δ / 2)..(θ + δ / 2), ‖g t‖ ^ 2) +
          2 * ∫ t in (θ - δ / 2)..(θ + δ / 2), ‖g t‖ * ‖g' t‖) :=
        Finset.sum_le_sum fun θ _ => gallagher_sobolev hg_deriv hg'_cont θ hδ
    _ = δ⁻¹ * (∑ θ ∈ T, ∫ t in (θ - δ / 2)..(θ + δ / 2), ‖g t‖ ^ 2) +
          2 * (∑ θ ∈ T, ∫ t in (θ - δ / 2)..(θ + δ / 2), ‖g t‖ * ‖g' t‖) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ δ⁻¹ * (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2) +
          2 * (∫ t in (0 : ℝ)..1, ‖g t‖ * ‖g' t‖) := by
        refine add_le_add
          (mul_le_mul_of_nonneg_left
            (sum_intervalIntegral_disjoint_le hδ hin hsep (hg_cont.norm.pow 2)
              fun _ => sq_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left
            (sum_intervalIntegral_disjoint_le hδ hin hsep (hg_cont.norm.mul hg'_cont.norm)
              fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num))
    _ ≤ δ⁻¹ * (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2) +
          2 * (Real.sqrt (∫ t in (0 : ℝ)..1, ‖g t‖ ^ 2) *
            Real.sqrt (∫ t in (0 : ℝ)..1, ‖g' t‖ ^ 2)) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (integral_mul_le_sqrt_mul_sqrt hg_cont.norm hg'_cont.norm
            (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) (by norm_num))
    _ ≤ (4 * (F : ℝ) ^ 2) * (∑ n ∈ dyadic U, ‖c n‖ ^ 2) +
          2 * (Real.sqrt (∑ n ∈ dyadic U, ‖c n‖ ^ 2) *
            ((4 * Real.pi * U) * Real.sqrt (∑ n ∈ dyadic U, ‖c n‖ ^ 2))) := by
        have hδinv : δ⁻¹ = 4 * (F : ℝ) ^ 2 := by simp only [δ, one_div, inv_inv]
        have hsq : Real.sqrt (∫ t in (0 : ℝ)..1, ‖g' t‖ ^ 2) ≤
            4 * Real.pi * U * Real.sqrt (∑ n ∈ dyadic U, ‖c n‖ ^ 2) := by
          calc Real.sqrt (∫ t in (0 : ℝ)..1, ‖g' t‖ ^ 2)
              ≤ Real.sqrt ((4 * Real.pi * U) ^ 2 * ∑ n ∈ dyadic U, ‖c n‖ ^ 2) :=
                Real.sqrt_le_sqrt hL2_g'
            _ = 4 * Real.pi * U * Real.sqrt (∑ n ∈ dyadic U, ‖c n‖ ^ 2) := by
                rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
        rw [hδinv, hL2_g]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)) (by norm_num))
    _ = (4 * (F : ℝ) ^ 2 + 8 * Real.pi * U) * ∑ n ∈ dyadic U, ‖c n‖ ^ 2 := by
        have hnn : 0 ≤ ∑ n ∈ dyadic U, ‖c n‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hrr : Real.sqrt (∑ n ∈ dyadic U, ‖c n‖ ^ 2) *
            Real.sqrt (∑ n ∈ dyadic U, ‖c n‖ ^ 2) = ∑ n ∈ dyadic U, ‖c n‖ ^ 2 :=
          Real.mul_self_sqrt hnn
        calc 4 * (F : ℝ) ^ 2 * ∑ n ∈ dyadic U, ‖c n‖ ^ 2 +
              2 * (Real.sqrt (∑ n ∈ dyadic U, ‖c n‖ ^ 2) *
                (4 * Real.pi * U * Real.sqrt (∑ n ∈ dyadic U, ‖c n‖ ^ 2)))
            = 4 * (F : ℝ) ^ 2 * ∑ n ∈ dyadic U, ‖c n‖ ^ 2 +
              8 * Real.pi * U * (Real.sqrt (∑ n ∈ dyadic U, ‖c n‖ ^ 2) *
                Real.sqrt (∑ n ∈ dyadic U, ‖c n‖ ^ 2)) := by ring
          _ = (4 * (F : ℝ) ^ 2 + 8 * Real.pi * U) * ∑ n ∈ dyadic U, ‖c n‖ ^ 2 := by
              rw [hrr]; ring

private lemma zmod_unit_inv_eq {f : ℕ} [NeZero f] (u : (ZMod f)ˣ) :
    ((u : ZMod f)⁻¹) = ((u⁻¹ : (ZMod f)ˣ) : ZMod f) := by
  have h1 : (u : ZMod f) * ((u : ZMod f)⁻¹) = 1 := ZMod.mul_inv_of_unit (u : ZMod f) u.isUnit
  have h2 : ((u⁻¹ : (ZMod f)ˣ) : ZMod f) * (u : ZMod f) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc ((u : ZMod f)⁻¹) = 1 * ((u : ZMod f)⁻¹) := (one_mul _).symm
    _ = (((u⁻¹ : (ZMod f)ˣ) : ZMod f) * (u : ZMod f)) * ((u : ZMod f)⁻¹) := by rw [h2]
    _ = ((u⁻¹ : (ZMod f)ˣ) : ZMod f) * ((u : ZMod f) * ((u : ZMod f)⁻¹)) := by ring
    _ = ((u⁻¹ : (ZMod f)ˣ) : ZMod f) := by rw [h1, mul_one]

private lemma zmod_ringInverse_eq_inv {f : ℕ} [NeZero f] {a : ZMod f} (ha : IsUnit a) :
    Ring.inverse a = a⁻¹ := by
  obtain ⟨u, rfl⟩ := ha
  rw [Ring.inverse_unit, zmod_unit_inv_eq]

private lemma star_dirichlet_eq_inv {f : ℕ} [NeZero f] (χ : DirichletCharacter ℂ f) (a : ZMod f) :
    star (χ a) = χ⁻¹ a := by
  by_cases ha : IsUnit a
  · have hnorm1 : ‖χ a‖ = 1 := by
      obtain ⟨u, rfl⟩ := ha
      have hpow : (χ (u : ZMod f)) ^ Fintype.card (ZMod f)ˣ = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
      have hnp : ‖χ (u : ZMod f)‖ ^ Fintype.card (ZMod f)ˣ = 1 := by
        rw [← norm_pow, hpow, norm_one]
      have hpos : 0 < Fintype.card (ZMod f)ˣ := Fintype.card_pos
      have hge : 0 ≤ ‖χ (u : ZMod f)‖ := norm_nonneg _
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := pow_lt_one₀ hge hlt hpos.ne'; linarith
      · have := one_lt_pow₀ hgt hpos.ne'; linarith
    have hmul1 : star (χ a) * χ a = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm1]
      norm_num
    have hmul2 : χ⁻¹ a * χ a = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply ha]
    have hne0 : χ a ≠ 0 := fun hz => by rw [hz, mul_zero] at hmul1; exact zero_ne_one hmul1
    exact mul_right_cancel₀ hne0 (hmul1.trans hmul2.symm)
  · rw [MulChar.map_nonunit _ ha, MulChar.map_nonunit _ ha, star_zero]

private lemma parseval_dirichletCharacter_unit (f : ℕ) [NeZero f] (F : ZMod f → ℂ) :
    ∑ χ : DirichletCharacter ℂ f, ‖∑ a : ZMod f, χ⁻¹ a * F a‖ ^ 2 =
      (Nat.totient f : ℝ) * ∑ a ∈ reduced f, ‖F (a : ZMod f)‖ ^ 2 := by
  have hC : ((∑ χ : DirichletCharacter ℂ f, ‖∑ a : ZMod f, χ⁻¹ a * F a‖ ^ 2 : ℝ) : ℂ) =
      (((Nat.totient f : ℝ) * ∑ a ∈ reduced f, ‖F (a : ZMod f)‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    have hexp : ∀ χ : DirichletCharacter ℂ f,
        (‖∑ a : ZMod f, χ⁻¹ a * F a‖ ^ 2 : ℂ) =
        ∑ a : ZMod f, ∑ b : ZMod f, (χ⁻¹ a * star (χ⁻¹ b)) * (F a * star (F b)) := by
      intro χ
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
      simp only [star_sum, star_mul, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hinner : ∀ a : ZMod f,
        ∑ χ : DirichletCharacter ℂ f, ∑ b : ZMod f,
          (χ⁻¹ a * star (χ⁻¹ b)) * (F a * star (F b)) =
        if IsUnit a then (Nat.totient f : ℂ) * (‖F a‖ ^ 2 : ℂ) else 0 := by
      intro a
      rw [Finset.sum_comm]
      by_cases ha : IsUnit a
      · rw [ite_eq_left ha]
        have hterm : ∀ b : ZMod f,
            ∑ χ : DirichletCharacter ℂ f, (χ⁻¹ a * star (χ⁻¹ b)) * (F a * star (F b)) =
            if b = a then (Nat.totient f : ℂ) * (‖F a‖ ^ 2 : ℂ) else 0 := by
          intro b
          rw [← Finset.sum_mul]
          have horth : ∑ χ : DirichletCharacter ℂ f, χ⁻¹ a * star (χ⁻¹ b) =
              if a = b then (Nat.totient f : ℂ) else 0 := by
            have hstar : ∀ χ : DirichletCharacter ℂ f,
                χ⁻¹ a * star (χ⁻¹ b) = χ a⁻¹ * χ b := by
              intro χ
              rw [star_dirichlet_eq_inv χ⁻¹ b, inv_inv, MulChar.inv_apply,
                zmod_ringInverse_eq_inv ha]
            simp_rw [hstar]
            exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha b
          rw [horth]
          by_cases hba : b = a
          · subst hba
            simp only [ite_true, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              Complex.ofReal_pow]
          · have hab : a ≠ b := Ne.symm hba
            simp [hba, hab]
        rw [Finset.sum_congr rfl fun b _ => hterm b, Finset.sum_ite_eq' Finset.univ a]
        simp
      · rw [ite_eq_right ha]
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun χ _ => ?_
        rw [MulChar.map_nonunit _ ha, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl fun a _ => hinner a, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun a _ => a.val) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [mem_filter, Finset.mem_univ, true_and] at ha
      simp only [reduced, mem_filter, mem_range]
      refine ⟨ZMod.val_lt a, (ZMod.isUnit_iff_coprime a.val f).1 ?_⟩
      simpa [ZMod.natCast_zmod_val] using ha
    · intro a₁ _ a₂ _ heq
      exact ZMod.val_injective f heq
    · intro a ha
      simp only [reduced, mem_filter, mem_range] at ha
      refine ⟨(a : ZMod f), ?_, ZMod.val_natCast_of_lt ha.1⟩
      simp only [mem_filter, Finset.mem_univ, true_and]
      exact (ZMod.isUnit_iff_coprime a f).2 ha.2
    · intro a _
      simp only [ZMod.natCast_zmod_val]
  exact Complex.ofReal_injective hC

private lemma gaussSum_charSum_eq {f : ℕ} [NeZero f] {χ : DirichletCharacter ℂ f}
    (hχ : χ.IsPrimitive) (s : Finset ℕ) (c : ℕ → ℂ) :
    (∑ n ∈ s, c n * χ (n : ZMod f)) * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ a : ZMod f, χ⁻¹ a *
        (∑ n ∈ s, c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((a.val : ℝ) / (f : ℝ) : ℂ))) := by
  have hinv : χ⁻¹.IsPrimitive := hχ.inv
  rw [Finset.sum_mul]
  have hterm : ∀ n ∈ s,
      c n * χ (n : ZMod f) * gaussSum χ⁻¹ ZMod.stdAddChar =
      ∑ a : ZMod f, χ⁻¹ a *
        (c n * Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((a.val : ℝ) / (f : ℝ) : ℂ))) := by
    intro n _
    have hg := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hinv (n : ZMod f)
    rw [inv_inv] at hg
    rw [mul_assoc, ← hg]
    unfold gaussSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [AddChar.mulShift_apply, ZMod.stdAddChar_apply]
    have hmul : (n : ZMod f) * a = ((n * a.val : ℕ) : ZMod f) := by
      rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hmul, ZMod.toCircle_natCast]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((n * a.val : ℕ) : ℂ) / (f : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (((a.val : ℝ) / (f : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hexp]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]

open Classical in
private lemma multiplicative_large_sieve (U : ℝ) (c : ℕ → ℂ) {F : ℕ} (hF : 1 ≤ F)
    (hU : 1 / 2 < U) :
    ∑ f ∈ Ioc F (2 * F),
      ((f : ℝ) / (Nat.totient f : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ dyadic U, c n * χ (n : ZMod f)‖ ^ 2 ≤
      (4 * (F : ℝ) ^ 2 + 8 * Real.pi * U) * ∑ n ∈ dyadic U, ‖c n‖ ^ 2 := by
  refine le_trans ?_ (additive_large_sieve_farey U c hF hU)
  refine Finset.sum_le_sum fun f hf => ?_
  have hfpos : 0 < f := by simp only [mem_Ioc] at hf; omega
  have : NeZero f := ⟨hfpos.ne'⟩
  have hφpos : (0 : ℝ) < (Nat.totient f : ℝ) := by exact_mod_cast Nat.totient_pos.2 hfpos
  have hstep : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
      (f : ℝ) * ‖∑ n ∈ dyadic U, c n * χ (n : ZMod f)‖ ^ 2 =
      ‖∑ a : ZMod f, χ⁻¹ a *
        (∑ n ∈ dyadic U, c n *
          Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((a.val : ℝ) / (f : ℝ) : ℂ)))‖ ^ 2 := by
    intro χ hχ
    have hprim : χ.IsPrimitive := (mem_filter.1 hχ).2
    have hgn : ‖gaussSum χ⁻¹ ZMod.stdAddChar‖ = Real.sqrt (f : ℝ) :=
      DirichletCharacter.norm_gaussSum_stdAddChar hprim.inv
    have h1 := congr_arg (fun z : ℂ => ‖z‖ ^ 2) (gaussSum_charSum_eq hprim (dyadic U) c)
    rw [norm_mul, mul_pow, hgn, Real.sq_sqrt (Nat.cast_nonneg f), mul_comm] at h1
    exact h1
  rw [div_mul_eq_mul_div, div_le_iff₀ hφpos, Finset.mul_sum, Finset.sum_congr rfl hstep]
  have hle_all :
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
        ‖∑ a : ZMod f, χ⁻¹ a *
          (∑ n ∈ dyadic U, c n *
            Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((a.val : ℝ) / (f : ℝ) : ℂ)))‖ ^ 2 ≤
      ∑ χ : DirichletCharacter ℂ f,
        ‖∑ a : ZMod f, χ⁻¹ a *
          (∑ n ∈ dyadic U, c n *
            Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * ((a.val : ℝ) / (f : ℝ) : ℂ)))‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  refine le_trans hle_all ?_
  rw [parseval_dirichletCharacter_unit f, mul_comm]
  refine mul_le_mul_of_nonneg_right (le_of_eq ?_) hφpos.le
  refine Finset.sum_congr rfl fun a ha => ?_
  have halt : a < f := mem_range.1 (mem_filter.1 ha).1
  rw [ZMod.val_natCast_of_lt halt]

/-! ### Part 5: Unweighted variance bound (`medium.md` eq. (1)) -/

open Classical in
private lemma apVar_eq_sum_nonprincipal (U : ℝ) (α : ℕ → ℝ) (g : ℕ) [NeZero g] (m : ℕ) :
    apVar U α g m = (Nat.totient g : ℝ)⁻¹ *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ g)).erase 1,
        ‖charSum (dyadic U) α m χ‖ ^ 2 := by
  have hg : 0 < g := Nat.pos_of_ne_zero (NeZero.ne g)
  have hφpos : (0 : ℝ) < (Nat.totient g : ℝ) := by exact_mod_cast Nat.totient_pos.2 hg
  have hC : ((apVar U α g m : ℝ) : ℂ) =
      (((Nat.totient g : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ g)).erase 1,
          ‖charSum (dyadic U) α m χ‖ ^ 2 : ℝ) : ℂ) := by
    unfold apVar
    push_cast
    have hpt : ∀ a ∈ reduced g, ((apDisc (dyadic U) α g a m : ℝ) : ℂ) ^ 2 =
        (Nat.totient g : ℂ)⁻¹ ^ 2 *
          ∑ χ₁ ∈ (Finset.univ : Finset (DirichletCharacter ℂ g)).erase 1,
          ∑ χ₂ ∈ (Finset.univ : Finset (DirichletCharacter ℂ g)).erase 1,
            (χ₁ (a : ZMod g)⁻¹ * star (χ₂ (a : ZMod g)⁻¹)) *
              (charSum (dyadic U) α m χ₁ * star (charSum (dyadic U) α m χ₂)) := by
      intro a ha
      have hac : a.Coprime g := (mem_filter.1 ha).2
      have hreal : ((apDisc (dyadic U) α g a m : ℝ) : ℂ) ^ 2 =
          ((apDisc (dyadic U) α g a m : ℝ) : ℂ) *
            star ((apDisc (dyadic U) α g a m : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, sq]
      rw [hreal, apDisc_eq_sum_nonprincipal (dyadic U) α hac m]
      simp only [star_mul, star_inv₀, Complex.star_def, Complex.conj_natCast, star_sum]
      set S₁ : ℂ := ∑ χ₁ ∈ Finset.univ.erase 1, χ₁ (a : ZMod g)⁻¹ * charSum (dyadic U) α m χ₁
      set S₂ : ℂ := ∑ χ₂ ∈ Finset.univ.erase 1,
        (starRingEnd ℂ) (charSum (dyadic U) α m χ₂) * (starRingEnd ℂ) (χ₂ (a : ZMod g)⁻¹)
      have hprod : S₁ * S₂ =
          ∑ χ₁ ∈ Finset.univ.erase 1, ∑ χ₂ ∈ Finset.univ.erase 1,
            (χ₁ (a : ZMod g)⁻¹ * (starRingEnd ℂ) (χ₂ (a : ZMod g)⁻¹)) *
              (charSum (dyadic U) α m χ₁ * (starRingEnd ℂ) (charSum (dyadic U) α m χ₂)) := by
        simp only [S₁, S₂, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun χ₁ _ => Finset.sum_congr rfl fun χ₂ _ => by ring
      calc ((Nat.totient g : ℂ)⁻¹ * S₁) * (S₂ * (Nat.totient g : ℂ)⁻¹)
          = (Nat.totient g : ℂ)⁻¹ ^ 2 * (S₁ * S₂) := by ring
        _ = _ := by rw [hprod]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, Finset.sum_comm]
    have hswap : ∑ χ₁ ∈ (Finset.univ : Finset (DirichletCharacter ℂ g)).erase 1,
        ∑ a ∈ reduced g, ∑ χ₂ ∈ (Finset.univ : Finset (DirichletCharacter ℂ g)).erase 1,
          (χ₁ (a : ZMod g)⁻¹ * star (χ₂ (a : ZMod g)⁻¹)) *
            (charSum (dyadic U) α m χ₁ * star (charSum (dyadic U) α m χ₂)) =
        ∑ χ₁ ∈ (Finset.univ : Finset (DirichletCharacter ℂ g)).erase 1,
          (Nat.totient g : ℂ) * (‖charSum (dyadic U) α m χ₁‖ ^ 2 : ℂ) := by
      refine Finset.sum_congr rfl fun χ₁ hχ₁ => ?_
      rw [Finset.sum_comm]
      have hterm : ∀ χ₂ ∈ (Finset.univ : Finset (DirichletCharacter ℂ g)).erase 1,
          ∑ a ∈ reduced g, (χ₁ (a : ZMod g)⁻¹ * star (χ₂ (a : ZMod g)⁻¹)) *
            (charSum (dyadic U) α m χ₁ * star (charSum (dyadic U) α m χ₂)) =
          if χ₂ = χ₁ then (Nat.totient g : ℂ) * (‖charSum (dyadic U) α m χ₁‖ ^ 2 : ℂ) else 0 := by
        intro χ₂ _
        rw [← Finset.sum_mul]
        have horth : ∑ a ∈ reduced g, χ₁ (a : ZMod g)⁻¹ * star (χ₂ (a : ZMod g)⁻¹) =
            if χ₂ = χ₁ then (Nat.totient g : ℂ) else 0 := by
          have hbij : ∑ a ∈ reduced g, χ₁ (a : ZMod g)⁻¹ * star (χ₂ (a : ZMod g)⁻¹) =
              ∑ u : ZMod g, (χ₁ * χ₂⁻¹) u := by
            have h1 : ∑ a ∈ reduced g, χ₁ (a : ZMod g)⁻¹ * star (χ₂ (a : ZMod g)⁻¹) =
                ∑ u ∈ Finset.univ.filter (fun u : ZMod g => IsUnit u),
                  (χ₁ * χ₂⁻¹) u⁻¹ := by
              refine Finset.sum_bij (fun a _ => (a : ZMod g)) ?_ ?_ ?_ ?_
              · intro a ha
                simp only [reduced, mem_filter, mem_range] at ha
                simp only [mem_filter, Finset.mem_univ, true_and]
                exact (ZMod.isUnit_iff_coprime a g).2 ha.2
              · intro a₁ ha₁ a₂ ha₂ heq
                simp only [reduced, mem_filter, mem_range] at ha₁ ha₂
                have := congr_arg ZMod.val heq
                rwa [ZMod.val_natCast_of_lt ha₁.1, ZMod.val_natCast_of_lt ha₂.1] at this
              · intro u hu
                simp only [mem_filter, Finset.mem_univ, true_and] at hu
                refine ⟨u.val, ?_, ZMod.natCast_zmod_val u⟩
                simp only [reduced, mem_filter, mem_range]
                exact ⟨ZMod.val_lt u, (ZMod.isUnit_iff_coprime u.val g).1 (by simpa [ZMod.natCast_zmod_val] using hu)⟩
              · intro a _
                rw [star_dirichlet_eq_inv χ₂ _, MulChar.mul_apply]
            have h2 : ∑ u ∈ Finset.univ.filter (fun u : ZMod g => IsUnit u), (χ₁ * χ₂⁻¹) u⁻¹ =
                ∑ u ∈ Finset.univ.filter (fun u : ZMod g => IsUnit u), (χ₁ * χ₂⁻¹) u := by
              refine Finset.sum_bij (fun u _ => u⁻¹) ?_ ?_ ?_ ?_
              · intro u hu
                simp only [mem_filter, Finset.mem_univ, true_and] at hu ⊢
                obtain ⟨v, rfl⟩ := hu
                rw [zmod_unit_inv_eq v]
                exact v⁻¹.isUnit
              · intro u₁ hu₁ u₂ hu₂ heq
                simp only [mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
                obtain ⟨v₁, rfl⟩ := hu₁; obtain ⟨v₂, rfl⟩ := hu₂
                rw [zmod_unit_inv_eq v₁, zmod_unit_inv_eq v₂] at heq
                have hv : v₁⁻¹ = v₂⁻¹ := Units.ext heq
                rw [inv_inj.1 hv]
              · intro u hu
                simp only [mem_filter, Finset.mem_univ, true_and] at hu
                obtain ⟨v, rfl⟩ := hu
                refine ⟨((v⁻¹ : (ZMod g)ˣ) : ZMod g),
                  by simp only [mem_filter, Finset.mem_univ, true_and]; exact v⁻¹.isUnit, ?_⟩
                rw [zmod_unit_inv_eq v⁻¹, inv_inv]
              · intro u _; rfl
            rw [h1, h2]
            refine Finset.sum_subset (Finset.filter_subset _ _) fun u _ hnot => ?_
            simp only [mem_filter, Finset.mem_univ, true_and] at hnot
            exact MulChar.map_nonunit _ hnot
          rw [hbij]
          by_cases heq : χ₂ = χ₁
          · subst heq
            rw [ite_eq_left rfl, mul_inv_cancel]
            have h1 : ∑ u : ZMod g, (1 : DirichletCharacter ℂ g) u =
                ∑ a ∈ reduced g, (1 : ℂ) := by
              rw [← Finset.sum_subset (Finset.filter_subset (fun u : ZMod g => IsUnit u) Finset.univ)
                (fun u _ hnot => MulChar.map_nonunit _ (by simpa using hnot))]
              refine Finset.sum_bij (fun u _ => u.val) ?_ ?_ ?_ ?_
              · intro u hu
                simp only [mem_filter, Finset.mem_univ, true_and] at hu
                simp only [reduced, mem_filter, mem_range]
                exact ⟨ZMod.val_lt u, (ZMod.isUnit_iff_coprime u.val g).1 (by simpa [ZMod.natCast_zmod_val] using hu)⟩
              · intro u₁ _ u₂ _ heq; exact ZMod.val_injective g heq
              · intro a ha
                simp only [reduced, mem_filter, mem_range] at ha
                exact ⟨(a : ZMod g), by simpa using (ZMod.isUnit_iff_coprime a g).2 ha.2,
                  ZMod.val_natCast_of_lt ha.1⟩
              · intro u hu
                simp only [mem_filter, Finset.mem_univ, true_and] at hu
                exact MulChar.one_apply hu
            rw [h1, Finset.sum_const, card_reduced, nsmul_eq_mul, mul_one]
          · rw [ite_eq_right heq]
            have hne : χ₁ * χ₂⁻¹ ≠ 1 := fun h => heq (mul_inv_eq_one.1 h).symm
            exact MulChar.sum_eq_zero_of_ne_one hne
        rw [horth]
        by_cases heq : χ₂ = χ₁
        · subst heq
          simp only [ite_true, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_pow]
        · simp [heq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ χ₁, ite_eq_left hχ₁]
    rw [hswap, ← Finset.mul_sum]
    have hφne : (Nat.totient g : ℂ) ≠ 0 := by exact_mod_cast hφpos.ne'
    field_simp
  exact Complex.ofReal_injective hC

/-! ### Part 6: Conductor lifting and unweighted variance sum (`medium.md` eq. (1)) -/

private lemma charSum_eq_primitive (s : Finset ℕ) (α : ℕ → ℝ) (m : ℕ) {g : ℕ} [NeZero g]
    (χ : DirichletCharacter ℂ g) :
    charSum s α m χ =
      charSum s α ((g / χ.conductor) * m) χ.primitiveCharacter := by
  set f := χ.conductor
  set k := g / f
  have hfdvd : f ∣ g := χ.conductor_dvd_level
  have hfk : f * k = g := Nat.mul_div_cancel' hfdvd
  have : NeZero f := ⟨χ.conductor_ne_zero⟩
  unfold charSum
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hng : n.Coprime g
  · have hnk : n.Coprime k := hng.coprime_dvd_right (by rw [← hfk]; exact dvd_mul_left k f)
    have hcop_iff : n.Coprime (k * m) ↔ n.Coprime m := by
      rw [Nat.coprime_mul_iff_right]
      exact ⟨fun h => h.2, fun hm => ⟨hnk, hm⟩⟩
    have hu : IsUnit (n : ZMod g) := (ZMod.isUnit_iff_coprime n g).2 hng
    obtain ⟨u, hu_eq⟩ := hu
    have hχeq : χ (n : ZMod g) = χ.primitiveCharacter (n : ZMod f) := by
      have h1 := congr_arg (fun ψ : DirichletCharacter ℂ g => ψ (n : ZMod g))
        (DirichletCharacter.changeLevel_primitiveCharacter χ)
      rw [← h1, ← hu_eq, DirichletCharacter.changeLevel_eq_cast_of_dvd]
      congr 1
      rw [hu_eq, ZMod.cast_natCast hfdvd]
    rw [hχeq, if_congr hcop_iff rfl rfl]
  · have hnu : ¬ IsUnit (n : ZMod g) := fun h => hng ((ZMod.isUnit_iff_coprime n g).1 h)
    rw [MulChar.map_nonunit _ hnu, mul_zero]
    by_cases hnf : n.Coprime f
    · have hnk : ¬ n.Coprime k := fun h => hng (by rw [← hfk]; exact hnf.mul_right h)
      have hnkm : ¬ n.Coprime (k * m) := fun h => hnk (Nat.coprime_mul_iff_right.1 h).1
      rw [ite_eq_right hnkm]; simp
    · have hnuf : ¬ IsUnit (n : ZMod f) := fun h => hnf ((ZMod.isUnit_iff_coprime n f).1 h)
      rw [MulChar.map_nonunit _ hnuf, mul_zero]

private lemma charSum_eq_sum_reduced_apDisc (s : Finset ℕ) (α : ℕ → ℝ) (k : ℕ) {f : ℕ}
    [NeZero f] {χ : DirichletCharacter ℂ f} (hχ : χ ≠ 1) :
    charSum s α k χ = ∑ a ∈ reduced f, χ (a : ZMod f) * ((apDisc s α f a k : ℝ) : ℂ) := by
  have hf : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
  have hzero : ∑ a ∈ reduced f, χ (a : ZMod f) = 0 := by
    have h1 : ∑ a ∈ reduced f, χ (a : ZMod f) = ∑ u : ZMod f, χ u := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun u : ZMod f => IsUnit u) Finset.univ)
        (fun u _ hnot => MulChar.map_nonunit _ (by simpa using hnot))]
      refine Finset.sum_bij (fun a _ => (a : ZMod f)) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [reduced, mem_filter, mem_range] at ha
        exact by simpa using (ZMod.isUnit_iff_coprime a f).2 ha.2
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [reduced, mem_filter, mem_range] at ha₁ ha₂
        have := congr_arg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt ha₁.1, ZMod.val_natCast_of_lt ha₂.1] at this
      · intro u hu
        simp only [mem_filter, Finset.mem_univ, true_and] at hu
        refine ⟨u.val, ?_, ZMod.natCast_zmod_val u⟩
        simp only [reduced, mem_filter, mem_range]
        exact ⟨ZMod.val_lt u, (ZMod.isUnit_iff_coprime u.val f).1
          (by simpa [ZMod.natCast_zmod_val] using hu)⟩
      · intro _ _; rfl
    rw [h1]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  have hsum : ∑ a ∈ reduced f, χ (a : ZMod f) * ((apSum s α f a k : ℝ) : ℂ) =
      charSum s α k χ := by
    unfold apSum charSum
    simp_rw [Finset.sum_filter, Complex.ofReal_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hterm : ∀ a ∈ reduced f,
        χ (a : ZMod f) * ((if n ≡ a [MOD f] ∧ n.Coprime k then α n else 0 : ℝ) : ℂ) =
        if n % f = a then (if n.Coprime k then (α n : ℂ) * χ (a : ZMod f) else 0) else 0 := by
      intro a ha
      have halt : a < f := mem_range.1 (mem_filter.1 ha).1
      have hmod : n ≡ a [MOD f] ↔ n % f = a := by unfold Nat.ModEq; rw [Nat.mod_eq_of_lt halt]
      by_cases h1 : n % f = a <;> by_cases h2 : n.Coprime k
      · rw [ite_eq_left ⟨hmod.2 h1, h2⟩, ite_eq_left h1, ite_eq_left h2, mul_comm]
      · rw [ite_eq_right (fun h => h2 h.2), ite_eq_left h1, ite_eq_right h2, Complex.ofReal_zero, mul_zero]
      · rw [ite_eq_right (fun h => h1 (hmod.1 h.1)), ite_eq_right h1, Complex.ofReal_zero, mul_zero]
      · rw [ite_eq_right (fun h => h1 (hmod.1 h.1)), ite_eq_right h1, Complex.ofReal_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
    have hmem : n % f ∈ reduced f ↔ n.Coprime f := by
      simp only [reduced, mem_filter, mem_range, Nat.mod_lt _ hf, true_and]
      unfold Nat.Coprime; rw [← Nat.gcd_rec, Nat.gcd_comm]
    by_cases hnf : n.Coprime f
    · rw [ite_eq_left (hmem.2 hnf)]
      have hcast : ((n % f : ℕ) : ZMod f) = (n : ZMod f) := by
        rw [ZMod.natCast_eq_natCast_iff]; exact Nat.mod_modEq n f
      rw [hcast]
      split_ifs <;> simp
    · rw [ite_eq_right (fun h => hnf (hmem.1 h))]
      have hnu : ¬ IsUnit (n : ZMod f) := fun h => hnf ((ZMod.isUnit_iff_coprime n f).1 h)
      rw [MulChar.map_nonunit _ hnu, mul_zero]
  unfold apDisc
  simp_rw [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hzero,
    zero_mul, sub_zero]
  exact hsum.symm

open Classical in
private lemma dyadic_large_sieve_sum (U : ℝ) (c : ℕ → ℂ) (hU : 1 / 2 < U)
    (hc : ∀ n, ‖c n‖ ≤ 1) {F₀ : ℕ} (hF₀ : 1 ≤ F₀) (M : ℕ) :
    ∑ f ∈ Ioc F₀ M,
      (Nat.totient f : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ dyadic U, c n * χ (n : ZMod f)‖ ^ 2 ≤
      24 * (M : ℝ) * U + 48 * Real.pi * U ^ 2 / (F₀ : ℝ) := by
  set S : ℕ → ℝ := fun f => (Nat.totient f : ℝ)⁻¹ *
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
      ‖∑ n ∈ dyadic U, c n * χ (n : ZMod f)‖ ^ 2
  have hS0 : ∀ f, 0 ≤ S f := fun f =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hnorm_sum : ∑ n ∈ dyadic U, ‖c n‖ ^ 2 ≤ 3 * U := by
    calc ∑ n ∈ dyadic U, ‖c n‖ ^ 2
        ≤ ∑ _n ∈ dyadic U, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
          have := hc n; nlinarith [norm_nonneg (c n)]
      _ = ((dyadic U).card : ℝ) := by simp
      _ ≤ U + 1 := card_Ico_le_real (by linarith) (Nat.le_ceil U)
            (Nat.ceil_lt_add_one (by linarith)).le
      _ ≤ 3 * U := by linarith
  have hdyad_block : ∀ F : ℕ, 1 ≤ F →
      ∑ f ∈ Ioc F (2 * F), S f ≤ (4 * (F : ℝ) + 8 * Real.pi * U / (F : ℝ)) * (3 * U) := by
    intro F hF
    have hFpos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF
    have h1 : ∑ f ∈ Ioc F (2 * F), S f ≤
        (F : ℝ)⁻¹ * ∑ f ∈ Ioc F (2 * F),
          ((f : ℝ) / (Nat.totient f : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ n ∈ dyadic U, c n * χ (n : ZMod f)‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun f hf => ?_
      have hFf : (F : ℝ) ≤ (f : ℝ) := by exact_mod_cast (mem_Ioc.1 hf).1.le
      simp only [S]
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      rw [inv_eq_one_div, inv_eq_one_div, one_div_mul_eq_div, div_div,
        div_le_div_iff₀ (by
          have hfpos : 0 < f := by simp only [mem_Ioc] at hf; omega
          exact_mod_cast Nat.totient_pos.2 hfpos)
          (by
            have hfpos : 0 < f := by simp only [mem_Ioc] at hf; omega
            have : (0 : ℝ) < (Nat.totient f : ℝ) := by exact_mod_cast Nat.totient_pos.2 hfpos
            positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.totient f)]
    have h2 := multiplicative_large_sieve U c hF hU
    calc ∑ f ∈ Ioc F (2 * F), S f
        ≤ (F : ℝ)⁻¹ * ((4 * (F : ℝ) ^ 2 + 8 * Real.pi * U) * ∑ n ∈ dyadic U, ‖c n‖ ^ 2) :=
          le_trans h1 (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hFpos.le))
      _ ≤ (F : ℝ)⁻¹ * ((4 * (F : ℝ) ^ 2 + 8 * Real.pi * U) * (3 * U)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hnorm_sum (by positivity)) (inv_nonneg.2 hFpos.le)
      _ = (4 * (F : ℝ) + 8 * Real.pi * U / (F : ℝ)) * (3 * U) := by field_simp
  have htele : ∀ J : ℕ,
      ∑ f ∈ Ioc F₀ (F₀ * 2 ^ J), S f ≤
        (4 * ((F₀ * 2 ^ J : ℕ) : ℝ) - 4 * (F₀ : ℝ) +
          16 * Real.pi * U / (F₀ : ℝ) - 16 * Real.pi * U / ((F₀ * 2 ^ J : ℕ) : ℝ)) * (3 * U) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      set F := F₀ * 2 ^ J
      have hF : 1 ≤ F := Nat.mul_pos hF₀ (by positivity)
      have h2F : F₀ * 2 ^ (J + 1) = 2 * F := by simp only [F, pow_succ]; ring
      have hle : F₀ ≤ F := Nat.le_mul_of_pos_right F₀ (by positivity)
      have hdisj : Disjoint (Ioc F₀ F) (Ioc F (2 * F)) :=
        Finset.disjoint_left.2 fun x hx1 hx2 => by
          simp only [mem_Ioc] at hx1 hx2; omega
      have hunion : Ioc F₀ (2 * F) = Ioc F₀ F ∪ Ioc F (2 * F) := by
        ext x; simp only [mem_Ioc, mem_union]; omega
      rw [h2F, hunion, Finset.sum_union hdisj]
      have hblk := hdyad_block F hF
      have hFpos : (0 : ℝ) < (F : ℝ) := by exact_mod_cast hF
      have hcast : ((2 * F : ℕ) : ℝ) = 2 * (F : ℝ) := by push_cast; ring
      rw [hcast]
      have halg : (4 * (F : ℝ) - 4 * (F₀ : ℝ) + 16 * Real.pi * U / (F₀ : ℝ) -
            16 * Real.pi * U / (F : ℝ)) * (3 * U) +
          (4 * (F : ℝ) + 8 * Real.pi * U / (F : ℝ)) * (3 * U) =
          (4 * (2 * (F : ℝ)) - 4 * (F₀ : ℝ) + 16 * Real.pi * U / (F₀ : ℝ) -
            16 * Real.pi * U / (2 * (F : ℝ))) * (3 * U) := by
        field_simp; ring
      linarith
  by_cases hMF : M ≤ F₀
  · have hempty : Ioc F₀ M = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity
  · have hex : ∃ J : ℕ, M ≤ F₀ * 2 ^ J :=
      ⟨M, le_trans (Nat.lt_two_pow_self (n := M)).le (Nat.le_mul_of_pos_left _ hF₀)⟩
    set J := Nat.find hex
    have hJM : M ≤ F₀ * 2 ^ J := Nat.find_spec hex
    have hJpos : 1 ≤ J := by
      by_contra h0
      have hJ0 : J = 0 := by omega
      rw [hJ0, pow_zero, mul_one] at hJM
      omega
    have hprev : F₀ * 2 ^ (J - 1) < M := by
      have hnot := Nat.find_min hex (show J - 1 < J by omega)
      omega
    have hbound : F₀ * 2 ^ J ≤ 2 * M := by
      have : F₀ * 2 ^ J = 2 * (F₀ * 2 ^ (J - 1)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hJpos, pow_succ]
        ring
      omega
    have hsub : Ioc F₀ M ⊆ Ioc F₀ (F₀ * 2 ^ J) := Finset.Ioc_subset_Ioc_right hJM
    have hF0pos : (0 : ℝ) < (F₀ : ℝ) := by exact_mod_cast hF₀
    have h1 := le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ => hS0 f) (htele J)
    have h2 : ((F₀ * 2 ^ J : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hbound
    have h3 : 0 ≤ 16 * Real.pi * U / ((F₀ * 2 ^ J : ℕ) : ℝ) := by positivity
    have h4 : 0 ≤ 4 * (F₀ : ℝ) := by positivity
    have h5 : (4 * ((F₀ * 2 ^ J : ℕ) : ℝ) - 4 * (F₀ : ℝ) +
          16 * Real.pi * U / (F₀ : ℝ) - 16 * Real.pi * U / ((F₀ * 2 ^ J : ℕ) : ℝ)) * (3 * U) ≤
        (8 * (M : ℝ) + 16 * Real.pi * U / (F₀ : ℝ)) * (3 * U) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      linarith
    have h6 : (8 * (M : ℝ) + 16 * Real.pi * U / (F₀ : ℝ)) * (3 * U) =
        24 * (M : ℝ) * U + 48 * Real.pi * U ^ 2 / (F₀ : ℝ) := by ring
    linarith

private lemma changeLevel_eq_of_heq {g f₁ f₂ : ℕ} (h₁ : f₁ ∣ g) (h₂ : f₂ ∣ g)
    {ψ₁ : DirichletCharacter ℂ f₁} {ψ₂ : DirichletCharacter ℂ f₂}
    (hf : f₁ = f₂) (hψ : ψ₁ ≍ ψ₂) :
    DirichletCharacter.changeLevel h₁ ψ₁ = DirichletCharacter.changeLevel h₂ ψ₂ := by
  subst hf
  cases eq_of_heq hψ
  rfl

open Classical in
private lemma sum_apVar_le {U Esw : ℝ} {α : ℕ → ℝ} (hU : 1 / 2 < U) (hEsw : 0 ≤ Esw)
    (hα : ∀ n, |α n| ≤ 1)
    (hAuxU : ∀ j h k : ℕ, 0 < j → 0 < k → h.Coprime j →
      |apDisc (dyadic U) α j h k| ≤ 2 * U * tau k * Esw)
    {F₀ M m : ℕ} (hF₀ : 1 ≤ F₀) (hm : 0 < m) :
    ∑ g ∈ Icc 1 M, apVar U α g m ≤
      4 * U ^ 2 * tau m ^ 2 * (1 + Real.log (max 1 (M : ℝ))) ^ 8 * (F₀ : ℝ) ^ 3 * Esw ^ 2 +
      (24 * (M : ℝ) * U + 48 * Real.pi * U ^ 2 / (F₀ : ℝ)) *
        (1 + Real.log (max 1 (M : ℝ))) ^ 2 := by
  set HM : ℝ := 1 + Real.log (max 1 (M : ℝ))
  -- Step 1: lift every `(g, χ)` (`g ∈ Icc 1 M`, `χ ≠ 1`) to `(k, f, χ*)` with `f * k = g`, `2 ≤ f ≤ M`.
  have hlift : ∑ g ∈ Icc 1 M, apVar U α g m ≤
      ∑ k ∈ Icc 1 M, (Nat.totient k : ℝ)⁻¹ *
        ∑ f ∈ Icc 2 M, (Nat.totient f : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            ‖charSum (dyadic U) α (k * m) χ‖ ^ 2 := by
    have hlhs : ∑ g ∈ Icc 1 M, apVar U α g m =
        ∑ g ∈ Icc 1 M, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ g)).erase 1,
          (Nat.totient g : ℝ)⁻¹ * ‖charSum (dyadic U) α m χ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun g hg => ?_
      have hgpos : 0 < g := by simp only [mem_Icc] at hg; omega
      have : NeZero g := ⟨hgpos.ne'⟩
      rw [apVar_eq_sum_nonprincipal U α g m, Finset.mul_sum]
      exact Finset.sum_congr (by ext x; simp) fun _ _ => rfl
    rw [hlhs]
    set Dom := (Icc 1 M).sigma fun g =>
      (Finset.univ : Finset (DirichletCharacter ℂ g)).erase 1
    set Cod := (Icc 1 M).sigma fun k =>
      (Icc 2 M).sigma fun f =>
        (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive)
    set emb : (Σ g : ℕ, DirichletCharacter ℂ g) →
        (Σ _ : ℕ, Σ f : ℕ, DirichletCharacter ℂ f) :=
      fun p => ⟨p.1 / p.2.conductor, ⟨p.2.conductor, p.2.primitiveCharacter⟩⟩
    have hemb_mem : ∀ p ∈ Dom, emb p ∈ Cod := by
      intro ⟨g, χ⟩ hp
      simp only [Dom, Finset.mem_sigma, mem_Icc, Finset.mem_erase, Finset.mem_univ, and_true] at hp
      have hgpos : 0 < g := by omega
      have : NeZero g := ⟨hgpos.ne'⟩
      have hfne0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
      have hfne1 : χ.conductor ≠ 1 := fun h => hp.2 (χ.eq_one_iff_conductor_eq_one.2 h)
      have hfdvd : χ.conductor ∣ g := χ.conductor_dvd_level
      have hfle : χ.conductor ≤ g := Nat.le_of_dvd hgpos hfdvd
      have hkpos : 0 < g / χ.conductor := Nat.div_pos hfle (Nat.pos_of_ne_zero hfne0)
      have hkle : g / χ.conductor ≤ M := le_trans (Nat.div_le_self g _) hp.1.2
      simp only [Cod, emb, Finset.mem_sigma, mem_Icc, mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hkpos, hkle⟩, ⟨by omega, le_trans hfle hp.1.2⟩, χ.primitiveCharacter_isPrimitive⟩
    have hemb_inj : Set.InjOn emb (Dom : Set (Σ g : ℕ, DirichletCharacter ℂ g)) := by
      intro ⟨g₁, χ₁⟩ _ ⟨g₂, χ₂⟩ _ heq
      simp only [emb, Sigma.mk.inj_iff] at heq
      obtain ⟨hk_eq, hrest⟩ := heq
      have hrest' := eq_of_heq hrest
      simp only [Sigma.mk.inj_iff] at hrest'
      obtain ⟨hf_eq, hχ_heq⟩ := hrest'
      have hg_eq : g₁ = g₂ := by
        have e1 := Nat.mul_div_cancel' χ₁.conductor_dvd_level
        have e2 := Nat.mul_div_cancel' χ₂.conductor_dvd_level
        rw [← e1, ← e2, hk_eq, hf_eq]
      subst hg_eq
      congr 1
      rw [← DirichletCharacter.changeLevel_primitiveCharacter χ₁,
        ← DirichletCharacter.changeLevel_primitiveCharacter χ₂]
      exact changeLevel_eq_of_heq _ _ hf_eq hχ_heq
    have hsum_dom :
        ∑ g ∈ Icc 1 M, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ g)).erase 1,
          (Nat.totient g : ℝ)⁻¹ * ‖charSum (dyadic U) α m χ‖ ^ 2 =
        ∑ p ∈ Dom, (Nat.totient p.1 : ℝ)⁻¹ * ‖charSum (dyadic U) α m p.2‖ ^ 2 := by
      simp only [Dom, Finset.sum_sigma]
    have hsum_cod :
        ∑ k ∈ Icc 1 M, (Nat.totient k : ℝ)⁻¹ *
          ∑ f ∈ Icc 2 M, (Nat.totient f : ℝ)⁻¹ *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖charSum (dyadic U) α (k * m) χ‖ ^ 2 =
        ∑ q ∈ Cod, (Nat.totient q.1 : ℝ)⁻¹ *
          ((Nat.totient q.2.1 : ℝ)⁻¹ * ‖charSum (dyadic U) α (q.1 * m) q.2.2‖ ^ 2) := by
      simp only [Cod, Finset.sum_sigma, Finset.mul_sum]
    rw [hsum_dom, hsum_cod]
    calc ∑ p ∈ Dom, (Nat.totient p.1 : ℝ)⁻¹ * ‖charSum (dyadic U) α m p.2‖ ^ 2
        ≤ ∑ p ∈ Dom, (Nat.totient (emb p).1 : ℝ)⁻¹ *
            ((Nat.totient (emb p).2.1 : ℝ)⁻¹ *
              ‖charSum (dyadic U) α ((emb p).1 * m) (emb p).2.2‖ ^ 2) := by
          refine Finset.sum_le_sum fun ⟨g, χ⟩ hp => ?_
          simp only [Dom, Finset.mem_sigma, mem_Icc, Finset.mem_erase, Finset.mem_univ, and_true] at hp
          have hgpos : 0 < g := by omega
          have : NeZero g := ⟨hgpos.ne'⟩
          simp only [emb]
          rw [charSum_eq_primitive (dyadic U) α m χ, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hfk : χ.conductor * (g / χ.conductor) = g := Nat.mul_div_cancel' χ.conductor_dvd_level
          have hsup : Nat.totient χ.conductor * Nat.totient (g / χ.conductor) ≤ Nat.totient g := by
            have hsm := Nat.totient_super_multiplicative χ.conductor (g / χ.conductor)
            rwa [hfk] at hsm
          have hfpos : 0 < χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
          have hkpos : 0 < g / χ.conductor :=
            Nat.div_pos (Nat.le_of_dvd hgpos χ.conductor_dvd_level) hfpos
          have hφ1 : (0 : ℝ) < (Nat.totient χ.conductor : ℝ) := by exact_mod_cast Nat.totient_pos.2 hfpos
          have hφ2 : (0 : ℝ) < (Nat.totient (g / χ.conductor) : ℝ) := by exact_mod_cast Nat.totient_pos.2 hkpos
          rw [← mul_inv, mul_comm (Nat.totient (g / χ.conductor) : ℝ)]
          exact inv_anti₀ (mul_pos hφ1 hφ2) (by exact_mod_cast hsup)
      _ = ∑ q ∈ Dom.image emb, (Nat.totient q.1 : ℝ)⁻¹ *
            ((Nat.totient q.2.1 : ℝ)⁻¹ * ‖charSum (dyadic U) α (q.1 * m) q.2.2‖ ^ 2) :=
          (Finset.sum_image (f := fun q : Σ _ : ℕ, Σ f : ℕ, DirichletCharacter ℂ f =>
            (Nat.totient q.1 : ℝ)⁻¹ *
              ((Nat.totient q.2.1 : ℝ)⁻¹ * ‖charSum (dyadic U) α (q.1 * m) q.2.2‖ ^ 2))
            hemb_inj).symm
      _ ≤ ∑ q ∈ Cod, (Nat.totient q.1 : ℝ)⁻¹ *
            ((Nat.totient q.2.1 : ℝ)⁻¹ * ‖charSum (dyadic U) α (q.1 * m) q.2.2‖ ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.2 hemb_mem) fun _ _ _ => by positivity
  -- Step 2: split `Icc 2 M` at `F₀` for each `k ∈ Icc 1 M`.
  have hsplit_k : ∀ k ∈ Icc 1 M,
      ∑ f ∈ Icc 2 M, (Nat.totient f : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖charSum (dyadic U) α (k * m) χ‖ ^ 2 ≤
        4 * U ^ 2 * tau k ^ 2 * tau m ^ 2 * (F₀ : ℝ) ^ 3 * Esw ^ 2 +
        (24 * (M : ℝ) * U + 48 * Real.pi * U ^ 2 / (F₀ : ℝ)) := by
    intro k hk
    have hkpos : 0 < k := by simp only [mem_Icc] at hk; omega
    have hsub : Icc 2 M ⊆ Icc 2 (min F₀ M) ∪ Ioc F₀ M := by
      intro f hf; simp only [mem_Icc, mem_union, mem_Ioc] at hf ⊢; omega
    have hdisj : Disjoint (Icc 2 (min F₀ M)) (Ioc F₀ M) :=
      Finset.disjoint_left.2 fun f h1 h2 => by simp only [mem_Icc, mem_Ioc] at h1 h2; omega
    set g_k : ℕ → ℝ := fun f => (Nat.totient f : ℝ)⁻¹ *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
        ‖charSum (dyadic U) α (k * m) χ‖ ^ 2
    have h1 : ∑ f ∈ Icc 2 M, g_k f ≤ ∑ f ∈ Icc 2 (min F₀ M) ∪ Ioc F₀ M, g_k f :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ =>
        mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Finset.sum_union hdisj] at h1
    -- Small conductors `f ∈ Icc 2 (min F₀ M)`.
    have hsmall : ∑ f ∈ Icc 2 (min F₀ M), g_k f ≤
        4 * U ^ 2 * tau k ^ 2 * tau m ^ 2 * (F₀ : ℝ) ^ 3 * Esw ^ 2 := by
      have hterm : ∀ f ∈ Icc 2 (min F₀ M), g_k f ≤
          4 * U ^ 2 * tau k ^ 2 * tau m ^ 2 * (F₀ : ℝ) ^ 2 * Esw ^ 2 := by
        intro f hf
        have hf2 : 2 ≤ f := (mem_Icc.1 hf).1
        have hfF0 : f ≤ F₀ := le_trans (mem_Icc.1 hf).2 (min_le_left _ _)
        have hfpos : 0 < f := by omega
        have : NeZero f := ⟨hfpos.ne'⟩
        have hφle : (Nat.totient f : ℝ) ≤ (F₀ : ℝ) := by
          exact_mod_cast le_trans (Nat.totient_le f) hfF0
        have hφpos : (0 : ℝ) < (Nat.totient f : ℝ) := by exact_mod_cast Nat.totient_pos.2 hfpos
        have hcard : (((Finset.univ : Finset (DirichletCharacter ℂ f)).filter
            (fun χ => χ.IsPrimitive)).card : ℝ) ≤ (Nat.totient f : ℝ) := by
          have hle := Finset.card_le_card (Finset.filter_subset (fun χ : DirichletCharacter ℂ f => χ.IsPrimitive) Finset.univ)
          rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
            DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f] at hle
          exact_mod_cast hle
        have hχ_bound : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter
            (fun χ => χ.IsPrimitive),
            ‖charSum (dyadic U) α (k * m) χ‖ ≤ (F₀ : ℝ) * (2 * U * tau k * tau m * Esw) := by
          intro χ hχ
          have hprim : χ.IsPrimitive := (mem_filter.1 hχ).2
          have hne1 : χ ≠ 1 := fun h => by
            have hc : χ.conductor = 1 := χ.eq_one_iff_conductor_eq_one.1 h
            have : f = 1 := by rw [← hprim]; exact hc
            omega
          rw [charSum_eq_sum_reduced_apDisc (dyadic U) α (k * m) hne1]
          calc ‖∑ a ∈ reduced f, χ (a : ZMod f) * ((apDisc (dyadic U) α f a (k * m) : ℝ) : ℂ)‖
              ≤ ∑ a ∈ reduced f, ‖χ (a : ZMod f) * ((apDisc (dyadic U) α f a (k * m) : ℝ) : ℂ)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _a ∈ reduced f, (2 * U * tau k * tau m * Esw) := by
                refine Finset.sum_le_sum fun a ha => ?_
                have hac : a.Coprime f := (mem_filter.1 ha).2
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
                have h1 := DirichletCharacter.norm_le_one χ (a : ZMod f)
                have h2 := hAuxU f a (k * m) hfpos (Nat.mul_pos hkpos hm) hac
                have h3 : 2 * U * tau (k * m) * Esw ≤ 2 * U * tau k * tau m * Esw := by
                  have hτ := tau_mul_le k m
                  have hnn : 0 ≤ 2 * U * Esw := by linarith [mul_nonneg (show 0 ≤ 2 * U by linarith) hEsw]
                  nlinarith [tau_nonneg k, tau_nonneg m]
                calc ‖χ (a : ZMod f)‖ * |apDisc (dyadic U) α f a (k * m)|
                    ≤ 1 * (2 * U * tau k * tau m * Esw) :=
                      mul_le_mul h1 (le_trans h2 h3) (abs_nonneg _) zero_le_one
                  _ = 2 * U * tau k * tau m * Esw := one_mul _
            _ = (Nat.totient f : ℝ) * (2 * U * tau k * tau m * Esw) := by
                rw [Finset.sum_const, card_reduced, nsmul_eq_mul]
            _ ≤ (F₀ : ℝ) * (2 * U * tau k * tau m * Esw) :=
                mul_le_mul_of_nonneg_right hφle
                  (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (tau_nonneg k)) (tau_nonneg m)) hEsw)
        simp only [g_k]
        calc (Nat.totient f : ℝ)⁻¹ *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖charSum (dyadic U) α (k * m) χ‖ ^ 2
            ≤ (Nat.totient f : ℝ)⁻¹ *
                (((Finset.univ : Finset (DirichletCharacter ℂ f)).filter
                    (fun χ => χ.IsPrimitive)).card *
                  ((F₀ : ℝ) * (2 * U * tau k * tau m * Esw)) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hφpos.le)
              calc ∑ χ ∈ _, _
                  ≤ ∑ _χ ∈ _, ((F₀ : ℝ) * (2 * U * tau k * tau m * Esw)) ^ 2 :=
                    Finset.sum_le_sum fun χ hχ =>
                      pow_le_pow_left₀ (norm_nonneg _) (hχ_bound χ hχ) 2
                _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Nat.totient f : ℝ)⁻¹ *
                ((Nat.totient f : ℝ) * ((F₀ : ℝ) * (2 * U * tau k * tau m * Esw)) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)) (inv_nonneg.2 hφpos.le)
          _ = 4 * U ^ 2 * tau k ^ 2 * tau m ^ 2 * (F₀ : ℝ) ^ 2 * Esw ^ 2 := by
              rw [← mul_assoc, inv_mul_cancel₀ hφpos.ne', one_mul]; ring
      have hcard_f : ((Icc 2 (min F₀ M)).card : ℝ) ≤ (F₀ : ℝ) := by
        rw [Nat.card_Icc]
        exact_mod_cast (show min F₀ M + 1 - 2 ≤ F₀ by omega)
      calc ∑ f ∈ Icc 2 (min F₀ M), g_k f
          ≤ ∑ _f ∈ Icc 2 (min F₀ M),
              (4 * U ^ 2 * tau k ^ 2 * tau m ^ 2 * (F₀ : ℝ) ^ 2 * Esw ^ 2) :=
            Finset.sum_le_sum hterm
        _ = ((Icc 2 (min F₀ M)).card : ℝ) *
              (4 * U ^ 2 * tau k ^ 2 * tau m ^ 2 * (F₀ : ℝ) ^ 2 * Esw ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (F₀ : ℝ) * (4 * U ^ 2 * tau k ^ 2 * tau m ^ 2 * (F₀ : ℝ) ^ 2 * Esw ^ 2) :=
            mul_le_mul_of_nonneg_right hcard_f
              (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
                (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _))
        _ = 4 * U ^ 2 * tau k ^ 2 * tau m ^ 2 * (F₀ : ℝ) ^ 3 * Esw ^ 2 := by ring
    -- Large conductors `f ∈ Ioc F₀ M` via `dyadic_large_sieve_sum`.
    have hlarge : ∑ f ∈ Ioc F₀ M, g_k f ≤
        24 * (M : ℝ) * U + 48 * Real.pi * U ^ 2 / (F₀ : ℝ) := by
      set c : ℕ → ℂ := fun n => ((if n.Coprime (k * m) then α n else 0 : ℝ) : ℂ)
      have hc : ∀ n, ‖c n‖ ≤ 1 := fun n => by
        simp only [c, Complex.norm_real, Real.norm_eq_abs]
        split_ifs
        · exact hα n
        · norm_num
      simpa [g_k, charSum, c] using dyadic_large_sieve_sum U c hU hc hF₀ M
    exact le_trans h1 (add_le_add hsmall hlarge)
  -- Step 3: sum over `k ∈ Icc 1 M` using `(φ k)⁻¹ ≤ tau k / k` and `sum_tau_pow_div_le`.
  have hk_sum1 : ∑ k ∈ Icc 1 M, (Nat.totient k : ℝ)⁻¹ * tau k ^ 2 ≤ HM ^ 8 := by
    calc ∑ k ∈ Icc 1 M, (Nat.totient k : ℝ)⁻¹ * tau k ^ 2
        ≤ ∑ k ∈ Icc 1 M, tau k ^ 3 / (k : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkpos : 0 < k := by simp only [mem_Icc] at hk; omega
          have h1 := inv_totient_le_tau_div' hkpos
          calc (Nat.totient k : ℝ)⁻¹ * tau k ^ 2
              ≤ (tau k / (k : ℝ)) * tau k ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
            _ = tau k ^ 3 / (k : ℝ) := by ring
      _ ≤ HM ^ 8 := by
          have h := sum_tau_pow_div_le 3 M
          norm_num at h
          exact h
  have hk_sum2 : ∑ k ∈ Icc 1 M, (Nat.totient k : ℝ)⁻¹ ≤ HM ^ 2 := by
    calc ∑ k ∈ Icc 1 M, (Nat.totient k : ℝ)⁻¹
        ≤ ∑ k ∈ Icc 1 M, tau k ^ 1 / (k : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkpos : 0 < k := by simp only [mem_Icc] at hk; omega
          simpa using inv_totient_le_tau_div' hkpos
      _ ≤ HM ^ 2 := by
          have h := sum_tau_pow_div_le 1 M
          simpa only [HM, pow_one, one_add_one_eq_two] using h
  calc ∑ g ∈ Icc 1 M, apVar U α g m
      ≤ ∑ k ∈ Icc 1 M, (Nat.totient k : ℝ)⁻¹ *
          (4 * U ^ 2 * tau k ^ 2 * tau m ^ 2 * (F₀ : ℝ) ^ 3 * Esw ^ 2 +
            (24 * (M : ℝ) * U + 48 * Real.pi * U ^ 2 / (F₀ : ℝ))) :=
        le_trans hlift (Finset.sum_le_sum fun k hk =>
          mul_le_mul_of_nonneg_left (hsplit_k k hk) (inv_nonneg.2 (Nat.cast_nonneg _)))
    _ = (4 * U ^ 2 * tau m ^ 2 * (F₀ : ℝ) ^ 3 * Esw ^ 2) *
          (∑ k ∈ Icc 1 M, (Nat.totient k : ℝ)⁻¹ * tau k ^ 2) +
        (24 * (M : ℝ) * U + 48 * Real.pi * U ^ 2 / (F₀ : ℝ)) *
          (∑ k ∈ Icc 1 M, (Nat.totient k : ℝ)⁻¹) := by
        have hrew : ∀ k : ℕ,
            (Nat.totient k : ℝ)⁻¹ *
              (4 * U ^ 2 * tau k ^ 2 * tau m ^ 2 * (F₀ : ℝ) ^ 3 * Esw ^ 2 +
                (24 * (M : ℝ) * U + 48 * Real.pi * U ^ 2 / (F₀ : ℝ))) =
            (4 * U ^ 2 * tau m ^ 2 * (F₀ : ℝ) ^ 3 * Esw ^ 2) * ((Nat.totient k : ℝ)⁻¹ * tau k ^ 2) +
              (24 * (M : ℝ) * U + 48 * Real.pi * U ^ 2 / (F₀ : ℝ)) * (Nat.totient k : ℝ)⁻¹ :=
          fun k => by ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (4 * U ^ 2 * tau m ^ 2 * (F₀ : ℝ) ^ 3 * Esw ^ 2) * HM ^ 8 +
        (24 * (M : ℝ) * U + 48 * Real.pi * U ^ 2 / (F₀ : ℝ)) * HM ^ 2 :=
        add_le_add
          (mul_le_mul_of_nonneg_left hk_sum1 (by
            exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
              (pow_nonneg (Nat.cast_nonneg _) _)) (sq_nonneg _)))
          (mul_le_mul_of_nonneg_left hk_sum2 (by positivity))
    _ = _ := by ring

/-! ### Part 7: Assembly of `VarianceMainPremise ψ` -/

private lemma psiMass_bounds {ψ : ℝ → ℝ} (hψ : Bump ψ) :
    0 ≤ psiMass ψ ∧ psiMass ψ ≤ 2 := by
  have h1 : psiMass ψ = ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ), ψ t := by
    unfold psiMass
    rw [intervalIntegral.integral_of_le (by norm_num), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    by_contra hne
    exact ht (hψ.supp t hne)
  rw [h1]
  refine ⟨intervalIntegral.integral_nonneg (by norm_num) fun t _ => hψ.nonneg t, ?_⟩
  calc ∫ t in (1 / 2 : ℝ)..(5 / 2 : ℝ), ψ t
      ≤ ∫ _t in (1 / 2 : ℝ)..(5 / 2 : ℝ), (1 : ℝ) :=
        intervalIntegral.integral_mono_on (by norm_num)
          (hψ.smooth.continuous.intervalIntegrable _ _) intervalIntegrable_const
          fun t _ => hψ.le_one t
    _ = 2 := by rw [intervalIntegral.integral_const]; norm_num

private lemma half_lt_of_dyadic_nonempty' {Y : ℝ} (h : (dyadic Y).Nonempty) : 1 / 2 < Y := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨h0, h1, h2⟩ := mem_dyadic_bounds hm
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le h0 h1
    exact_mod_cast this
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  linarith

private lemma card_dyadic_le' {Y : ℝ} (hY : 1 / 2 < Y) : ((dyadic Y).card : ℝ) ≤ 3 * Y := by
  unfold dyadic
  have h1 := card_Ico_le_real (A := ⌈Y⌉₊) (B := ⌈2 * Y⌉₊) (U := Y) (by linarith)
    (Nat.le_ceil Y) (Nat.ceil_lt_add_one (by linarith)).le
  linarith

private lemma ranges_bounds' {σ κ c₀ N x U V Q S R : ℝ}
    (hR : DistRanges σ κ c₀ N x U V Q S R) (hσ : 0 < σ) (hx : 1 < x)
    (hU : 1 / 2 < U) (hS : 1 / 2 < S) (hR' : 1 / 2 < R) :
    U < 3 * x ^ (1 / 2 : ℝ) ∧ Q < 3 * x ^ (1 / 2 : ℝ) ∧ S < 16 * x ∧
      R < 3 * x ^ (1 / 2 : ℝ) ∧ V < 2 * x := by
  have hx0 : 0 < x := by linarith
  have hxpow : x ^ (1 - 8 * σ) < x := by
    calc x ^ (1 - 8 * σ) < x ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hx (by linarith)
      _ = x := Real.rpow_one x
  have ha2 : U ^ 2 * S * R ^ 2 < x := lt_trans hR.a2 hxpow
  have hSR2 : (1 / 8 : ℝ) < S * R ^ 2 := by nlinarith
  have hU2 : U ^ 2 < 8 * x := by nlinarith
  have hU_lt : U < 3 * x ^ (1 / 2 : ℝ) := by
    have hsq : U ^ 2 < (3 * x ^ (1 / 2 : ℝ)) ^ 2 := by
      have hx12 : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      calc U ^ 2 < 8 * x := hU2
        _ < 9 * x := by linarith
        _ = (3 * x ^ (1 / 2 : ℝ)) ^ 2 := by rw [mul_pow, hx12]; norm_num
    nlinarith [Real.rpow_pos_of_pos hx0 (1 / 2 : ℝ)]
  have hQ_lt : Q < 3 * x ^ (1 / 2 : ℝ) := by
    have hxneg : x ^ (-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)
    have : Q < U := lt_of_lt_of_le hR.a1 (mul_le_of_le_one_right (by linarith) hxneg)
    linarith
  have hU2R2 : (1 / 16 : ℝ) < U ^ 2 * R ^ 2 := by
    have h1 : (1 / 4 : ℝ) < U ^ 2 := by nlinarith
    have h2 : (1 / 4 : ℝ) < R ^ 2 := by nlinarith
    nlinarith
  have hS_lt : S < 16 * x := by nlinarith
  have hU2S : (1 / 8 : ℝ) < U ^ 2 * S := by nlinarith
  have hR2 : R ^ 2 < 8 * x := by nlinarith
  have hR_lt : R < 3 * x ^ (1 / 2 : ℝ) := by
    have hsq : R ^ 2 < (3 * x ^ (1 / 2 : ℝ)) ^ 2 := by
      have hx12 : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
      calc R ^ 2 < 8 * x := hR2
        _ < 9 * x := by linarith
        _ = (3 * x ^ (1 / 2 : ℝ)) ^ 2 := by rw [mul_pow, hx12]; norm_num
    nlinarith [Real.rpow_pos_of_pos hx0 (1 / 2 : ℝ)]
  have hV_lt : V < 2 * x := by
    have hxUV : x = U * V := hR.hx
    nlinarith
  exact ⟨hU_lt, hQ_lt, hS_lt, hR_lt, hV_lt⟩

private lemma card_innerPairs_mul_eq_le (S R : ℝ) {m : ℕ} (hm : 0 < m) :
    (((innerPairs S R).filter (fun k => k.1 * k.2 = m)).card : ℝ) ≤ tau m := by
  unfold tau
  have hinj : Set.InjOn (fun k : ℕ × ℕ => k.1)
      (((innerPairs S R).filter (fun k => k.1 * k.2 = m)) : Set (ℕ × ℕ)) := by
    intro k₁ h₁ k₂ h₂ heq
    simp only [Finset.mem_coe, mem_filter] at h₁ h₂
    have hk1pos : 0 < k₁.1 := by
      by_contra h0; have : k₁.1 = 0 := by omega
      rw [this, zero_mul] at h₁; omega
    have h2eq : k₁.2 = k₂.2 := by
      simp only at heq
      exact Nat.eq_of_mul_eq_mul_left hk1pos (by rw [← heq] at h₂; omega)
    exact Prod.ext heq h2eq
  have hsub : ((innerPairs S R).filter (fun k => k.1 * k.2 = m)).image (fun k => k.1) ⊆
      m.divisors := by
    intro d hd
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hd
    simp only [mem_filter] at hk
    exact Nat.mem_divisors.2 ⟨⟨k.2, hk.2.symm⟩, hm.ne'⟩
  have hcard : ((innerPairs S R).filter (fun k => k.1 * k.2 = m)).card ≤ m.divisors.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  exact_mod_cast hcard

private lemma S3zero_sub_Mgram_split_bound {ψ : ℝ → ℝ} (hψ : Bump ψ) {N : ℕ} {U V Q S R : ℝ}
    {α γ₂ γ₃ : ℕ → ℝ} (hU : 1 / 2 < U) (hV : 1 / 2 < V) (hQ : 1 / 2 < Q)
    (hS : 1 / 2 < S) (hR : 1 / 2 < R)
    (hα : ∀ n, |α n| ≤ 1) (hγ₂ : ∀ n, |γ₂ n| ≤ 1) (hγ₃ : ∀ n, |γ₃ n| ≤ 1)
    {Kcut : ℕ} (hKcut : 1 ≤ Kcut) :
    let Nsr := ⌊4 * S * R⌋₊
    let Hsr := 1 + Real.log (max 1 (Nsr : ℝ))
    let M := ⌊5 * Q / 2⌋₊ * Kcut
    |S3zero ψ N U V Q S R α γ₂ γ₃ - Mgram ψ N U V Q S R α γ₂ γ₃| ≤
      120 * V * U ^ 2 / Q * WP57.divD 2 (1 / 2) * (Kcut : ℝ) ^ (-(1 / 2 : ℝ)) * Hsr ^ 4 +
      30 * V * U * Hsr ^ 8 +
      (4 * V / Q) * Hsr * ∑ m ∈ Icc 1 Nsr, (tau m ^ 3 / (m : ℝ)) *
        ∑ g ∈ Icc 1 M, apVar U α g m := by
  intro Nsr Hsr M
  have hQ0 : 0 < Q := by linarith
  have hV0 : 0 < V := by linarith
  have hS0 : 0 < S := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨hψM0, hψM2⟩ := psiMass_bounds hψ
  -- Step 1: exact algebraic rewrite of `S3zero - Mgram` and Cauchy–Schwarz in `a`.
  set Qsupp : Finset ℕ := (Icc 1 ⌊5 * Q / 2⌋₊).filter (fun q => Q / 2 ≤ (q : ℝ))
  have hQsupp_le : (Qsupp.card : ℝ) ≤ 5 * Q / 2 := by
    calc (Qsupp.card : ℝ) ≤ ((Icc 1 ⌊5 * Q / 2⌋₊).card : ℝ) := by
          exact_mod_cast Finset.card_filter_le (Icc 1 ⌊5 * Q / 2⌋₊) (fun q => Q / 2 ≤ (q : ℝ))
      _ = (⌊5 * Q / 2⌋₊ : ℝ) := by
          rw [Nat.card_Icc, Nat.add_sub_cancel]
      _ ≤ 5 * Q / 2 := Nat.floor_le (by linarith)
  have hmem_Nsr : ∀ k ∈ innerPairs S R, k.1 * k.2 ∈ Icc 1 Nsr := by
    intro k hk
    have hk' := Finset.mem_product.1 hk
    have hs := mem_dyadic_bounds hk'.1
    have hr := mem_dyadic_bounds hk'.2
    have hs_pos : 0 < k.1 := by exact_mod_cast lt_of_lt_of_le hs.1 hs.2.1
    have hr_pos : 0 < k.2 := by exact_mod_cast lt_of_lt_of_le hr.1 hr.2.1
    refine mem_Icc.2 ⟨Nat.mul_pos hs_pos hr_pos, Nat.le_floor ?_⟩
    push_cast
    have : (k.1 : ℝ) * (k.2 : ℝ) < (2 * S) * (2 * R) :=
      mul_lt_mul'' hs.2.2 hr.2.2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    linarith
  have hstep1 : |S3zero ψ N U V Q S R α γ₂ γ₃ - Mgram ψ N U V Q S R α γ₂ γ₃| ≤
      2 * V * ∑ q ∈ Qsupp, ∑ m₁ ∈ Icc 1 Nsr, ∑ m₂ ∈ Icc 1 Nsr,
        tau m₁ * tau m₂ *
          ((1 / (Nat.lcm (q * m₁) (q * m₂) : ℝ)) *
            (Real.sqrt (apVar U α (q * Nat.gcd m₁ m₂) m₁) *
              Real.sqrt (apVar U α (q * Nat.gcd m₁ m₂) m₂))) := by
    unfold S3zero Mgram
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => abs_nonneg _)) ?_
    calc ∑ q ∈ Icc 1 ⌊5 * Q / 2⌋₊, _
        ≤ ∑ q ∈ Qsupp,
            2 * V * ∑ m₁ ∈ Icc 1 Nsr, ∑ m₂ ∈ Icc 1 Nsr,
              tau m₁ * tau m₂ *
                ((1 / (Nat.lcm (q * m₁) (q * m₂) : ℝ)) *
                  (Real.sqrt (apVar U α (q * Nat.gcd m₁ m₂) m₁) *
                    Real.sqrt (apVar U α (q * Nat.gcd m₁ m₂) m₂))) := by
          have hq_eq : ∑ q ∈ Icc 1 ⌊5 * Q / 2⌋₊,
              |ψ (↑q / Q) *
                  ∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R, ∑ n₁ ∈ dyadic U, ∑ n₂ ∈ dyadic U,
                    (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
                      (if n₁.Coprime (q * k₁.1 * k₁.2) ∧ n₂.Coprime (q * k₂.1 * k₂.2) ∧
                          n₁ ≡ n₂ [MOD Nat.gcd (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)]
                        then psiMass ψ * V / (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2) : ℝ) else 0) -
                ψ (↑q / Q) *
                  ∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R, ∑ n₁ ∈ dyadic U, ∑ n₂ ∈ dyadic U,
                    (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
                      (mainInd n₁ (q * k₁.1 * k₁.2) * mainInd n₂ (q * k₂.1 * k₂.2) *
                        (psiMass ψ * V * (Nat.totient (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)) : ℝ) /
                          (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2) : ℝ)))| =
              ∑ q ∈ Qsupp,
                |ψ (↑q / Q) *
                  ∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R, ∑ n₁ ∈ dyadic U, ∑ n₂ ∈ dyadic U,
                    (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
                      (if n₁.Coprime (q * k₁.1 * k₁.2) ∧ n₂.Coprime (q * k₂.1 * k₂.2) ∧
                          n₁ ≡ n₂ [MOD Nat.gcd (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)]
                        then psiMass ψ * V / (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2) : ℝ) else 0) -
                ψ (↑q / Q) *
                  ∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R, ∑ n₁ ∈ dyadic U, ∑ n₂ ∈ dyadic U,
                    (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
                      (mainInd n₁ (q * k₁.1 * k₁.2) * mainInd n₂ (q * k₂.1 * k₂.2) *
                        (psiMass ψ * V * (Nat.totient (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)) : ℝ) /
                          (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2) : ℝ)))| := by
            symm
            refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot => ?_
            have hq_lt : (q : ℝ) < Q / 2 := by
              simp only [Qsupp, mem_filter, hq, true_and, not_le] at hnot; exact hnot
            have hψ0 : ψ (q / Q) = 0 := by
              by_contra hne
              have h1 := (hψ.supp (q / Q) hne).1
              rw [le_div_iff₀ hQ0] at h1; linarith
            rw [hψ0, zero_mul, zero_mul, sub_self, abs_zero]
          rw [hq_eq]
          refine Finset.sum_le_sum fun q hq => ?_
          have hq_mem : q ∈ Icc 1 ⌊5 * Q / 2⌋₊ := (mem_filter.1 hq).1
          have hq_pos : 0 < q := by simp only [mem_Icc] at hq_mem; omega
          rw [← mul_sub, abs_mul, abs_of_nonneg (hψ.nonneg _)]
          refine le_trans (mul_le_of_le_one_left (abs_nonneg _) (hψ.le_one _)) ?_
          rw [← Finset.sum_sub_distrib]
          have hinner_eq : ∀ k₁ ∈ innerPairs S R,
              (∑ k₂ ∈ innerPairs S R, ∑ n₁ ∈ dyadic U, ∑ n₂ ∈ dyadic U,
                (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
                  (if n₁.Coprime (q * k₁.1 * k₁.2) ∧ n₂.Coprime (q * k₂.1 * k₂.2) ∧
                      n₁ ≡ n₂ [MOD Nat.gcd (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)]
                    then psiMass ψ * V / (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2) : ℝ) else 0)) -
              (∑ k₂ ∈ innerPairs S R, ∑ n₁ ∈ dyadic U, ∑ n₂ ∈ dyadic U,
                (γ₂ k₁.1 * γ₃ k₁.2 * α n₁) * (γ₂ k₂.1 * γ₃ k₂.2 * α n₂) *
                  (mainInd n₁ (q * k₁.1 * k₁.2) * mainInd n₂ (q * k₂.1 * k₂.2) *
                    (psiMass ψ * V * (Nat.totient (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2)) : ℝ) /
                      (Nat.lcm (q * k₁.1 * k₁.2) (q * k₂.1 * k₂.2) : ℝ)))) =
              ∑ k₂ ∈ innerPairs S R, (γ₂ k₁.1 * γ₃ k₁.2) * (γ₂ k₂.1 * γ₃ k₂.2) *
                ((psiMass ψ * V / (Nat.lcm (q * (k₁.1 * k₁.2)) (q * (k₂.1 * k₂.2)) : ℝ)) *
                  ∑ a ∈ reduced (q * Nat.gcd (k₁.1 * k₁.2) (k₂.1 * k₂.2)),
                    apDisc (dyadic U) α (q * Nat.gcd (k₁.1 * k₁.2) (k₂.1 * k₂.2)) a (k₁.1 * k₁.2) *
                    apDisc (dyadic U) α (q * Nat.gcd (k₁.1 * k₁.2) (k₂.1 * k₂.2)) a (k₂.1 * k₂.2)) := by
            intro k₁ hk₁
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
            have hm1p : 0 < k₁.1 * k₁.2 := (mem_Icc.1 (hmem_Nsr k₁ hk₁)).1
            have hm2p : 0 < k₂.1 * k₂.2 := (mem_Icc.1 (hmem_Nsr k₂ hk₂)).1
            rw [← inner_S3zero_sub_Mgram_eq (dyadic U) α (psiMass ψ * V) hq_pos hm1p hm2p,
              ← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n₁ _ => ?_
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n₂ _ => ?_
            have ha1 : q * k₁.1 * k₁.2 = q * (k₁.1 * k₁.2) := by ring
            have ha2 : q * k₂.1 * k₂.2 = q * (k₂.1 * k₂.2) := by ring
            rw [ha1, ha2]; ring
          rw [Finset.sum_congr rfl hinner_eq]
          have hpair : |∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R,
                (γ₂ k₁.1 * γ₃ k₁.2) * (γ₂ k₂.1 * γ₃ k₂.2) *
                  ((psiMass ψ * V / (Nat.lcm (q * (k₁.1 * k₁.2)) (q * (k₂.1 * k₂.2)) : ℝ)) *
                    ∑ a ∈ reduced (q * Nat.gcd (k₁.1 * k₁.2) (k₂.1 * k₂.2)),
                      apDisc (dyadic U) α (q * Nat.gcd (k₁.1 * k₁.2) (k₂.1 * k₂.2)) a (k₁.1 * k₁.2) *
                      apDisc (dyadic U) α (q * Nat.gcd (k₁.1 * k₁.2) (k₂.1 * k₂.2)) a (k₂.1 * k₂.2))| ≤
              ∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R,
                2 * V * ((1 / (Nat.lcm (q * (k₁.1 * k₁.2)) (q * (k₂.1 * k₂.2)) : ℝ)) *
                  (Real.sqrt (apVar U α (q * Nat.gcd (k₁.1 * k₁.2) (k₂.1 * k₂.2)) (k₁.1 * k₁.2)) *
                    Real.sqrt (apVar U α (q * Nat.gcd (k₁.1 * k₁.2) (k₂.1 * k₂.2)) (k₂.1 * k₂.2)))) := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k₁ _ => ?_)
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k₂ _ => ?_)
            set m₁ := k₁.1 * k₁.2
            set m₂ := k₂.1 * k₂.2
            set g := q * Nat.gcd m₁ m₂
            have hcs : |∑ a ∈ reduced g, apDisc (dyadic U) α g a m₁ * apDisc (dyadic U) α g a m₂| ≤
                Real.sqrt (apVar U α g m₁) * Real.sqrt (apVar U α g m₂) := by
              have hsq := Finset.sum_mul_sq_le_sq_mul_sq (reduced g)
                (fun a => apDisc (dyadic U) α g a m₁) (fun a => apDisc (dyadic U) α g a m₂)
              calc |∑ a ∈ reduced g, _| ≤ Real.sqrt (apVar U α g m₁ * apVar U α g m₂) :=
                    Real.abs_le_sqrt hsq
                _ = Real.sqrt (apVar U α g m₁) * Real.sqrt (apVar U α g m₂) :=
                    Real.sqrt_mul (apVar_nonneg U α g m₁) _
            have hγ : |(γ₂ k₁.1 * γ₃ k₁.2) * (γ₂ k₂.1 * γ₃ k₂.2)| ≤ 1 := by
              rw [abs_mul, abs_mul, abs_mul]
              have c1 : |γ₂ k₁.1| * |γ₃ k₁.2| ≤ 1 := by
                calc |γ₂ k₁.1| * |γ₃ k₁.2| ≤ 1 * 1 :=
                      mul_le_mul (hγ₂ _) (hγ₃ _) (abs_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
              have c2 : |γ₂ k₂.1| * |γ₃ k₂.2| ≤ 1 := by
                calc |γ₂ k₂.1| * |γ₃ k₂.2| ≤ 1 * 1 :=
                      mul_le_mul (hγ₂ _) (hγ₃ _) (abs_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
              calc _ ≤ 1 * 1 := mul_le_mul c1 c2 (by positivity) zero_le_one
                _ = 1 := one_mul 1
            have habs_frac : |psiMass ψ * V / (Nat.lcm (q * m₁) (q * m₂) : ℝ)| =
                psiMass ψ * V / (Nat.lcm (q * m₁) (q * m₂) : ℝ) :=
              abs_of_nonneg (div_nonneg (mul_nonneg hψM0 hV0.le) (Nat.cast_nonneg _))
            rw [abs_mul, abs_mul (psiMass ψ * V / (Nat.lcm (q * m₁) (q * m₂) : ℝ)), habs_frac]
            have hfrac : psiMass ψ * V / (Nat.lcm (q * m₁) (q * m₂) : ℝ) ≤
                2 * V * (1 / (Nat.lcm (q * m₁) (q * m₂) : ℝ)) := by
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)
            calc |(γ₂ k₁.1 * γ₃ k₁.2) * (γ₂ k₂.1 * γ₃ k₂.2)| *
                  (psiMass ψ * V / (Nat.lcm (q * m₁) (q * m₂) : ℝ) *
                    |∑ a ∈ reduced g, apDisc (dyadic U) α g a m₁ * apDisc (dyadic U) α g a m₂|)
                ≤ 1 * ((2 * V * (1 / (Nat.lcm (q * m₁) (q * m₂) : ℝ))) *
                    (Real.sqrt (apVar U α g m₁) * Real.sqrt (apVar U α g m₂))) :=
                  mul_le_mul hγ
                    (mul_le_mul hfrac hcs (abs_nonneg _) (by positivity))
                    (by positivity) zero_le_one
              _ = _ := by ring
          -- Group `(k₁, k₂)` by `(m₁, m₂) ∈ Icc 1 Nsr × Icc 1 Nsr`.
          refine le_trans hpair ?_
          rw [Finset.mul_sum]
          have hfiber : ∀ F : ℕ → ℕ → ℝ, (∀ m₁ m₂, 0 ≤ F m₁ m₂) →
              ∑ k₁ ∈ innerPairs S R, ∑ k₂ ∈ innerPairs S R, F (k₁.1 * k₁.2) (k₂.1 * k₂.2) ≤
              ∑ m₁ ∈ Icc 1 Nsr, ∑ m₂ ∈ Icc 1 Nsr, tau m₁ * tau m₂ * F m₁ m₂ := by
            intro F hF0
            have h1 := Finset.sum_fiberwise_of_maps_to (s := innerPairs S R) (t := Icc 1 Nsr)
              (g := fun k => k.1 * k.2) (fun k hk => hmem_Nsr k hk)
              (f := fun k₁ => ∑ k₂ ∈ innerPairs S R, F (k₁.1 * k₁.2) (k₂.1 * k₂.2))
            rw [← h1]
            refine Finset.sum_le_sum fun m₁ hm₁ => ?_
            have hm1p : 0 < m₁ := (mem_Icc.1 hm₁).1
            have h2 : ∀ k₁ ∈ (innerPairs S R).filter (fun k => k.1 * k.2 = m₁),
                ∑ k₂ ∈ innerPairs S R, F (k₁.1 * k₁.2) (k₂.1 * k₂.2) ≤
                ∑ m₂ ∈ Icc 1 Nsr, tau m₂ * F m₁ m₂ := by
              intro k₁ hk₁
              have heq1 : k₁.1 * k₁.2 = m₁ := (mem_filter.1 hk₁).2
              simp_rw [heq1]
              rw [← Finset.sum_fiberwise_of_maps_to (s := innerPairs S R) (t := Icc 1 Nsr)
                (g := fun k => k.1 * k.2) (fun k hk => hmem_Nsr k hk)
                (f := fun k₂ => F m₁ (k₂.1 * k₂.2))]
              refine Finset.sum_le_sum fun m₂ hm₂ => ?_
              have hm2p : 0 < m₂ := (mem_Icc.1 hm₂).1
              have hconst : ∑ k₂ ∈ (innerPairs S R).filter (fun k => k.1 * k.2 = m₂),
                  F m₁ (k₂.1 * k₂.2) =
                  (((innerPairs S R).filter (fun k => k.1 * k.2 = m₂)).card : ℝ) * F m₁ m₂ := by
                rw [Finset.sum_congr rfl fun k₂ hk₂ => by rw [(mem_filter.1 hk₂).2],
                  Finset.sum_const, nsmul_eq_mul]
              rw [hconst]
              exact mul_le_mul_of_nonneg_right (card_innerPairs_mul_eq_le S R hm2p) (hF0 m₁ m₂)
            calc ∑ k₁ ∈ (innerPairs S R).filter (fun k => k.1 * k.2 = m₁), _
                ≤ ∑ _k₁ ∈ (innerPairs S R).filter (fun k => k.1 * k.2 = m₁),
                    ∑ m₂ ∈ Icc 1 Nsr, tau m₂ * F m₁ m₂ := Finset.sum_le_sum h2
              _ = (((innerPairs S R).filter (fun k => k.1 * k.2 = m₁)).card : ℝ) *
                    ∑ m₂ ∈ Icc 1 Nsr, tau m₂ * F m₁ m₂ := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ tau m₁ * ∑ m₂ ∈ Icc 1 Nsr, tau m₂ * F m₁ m₂ :=
                  mul_le_mul_of_nonneg_right (card_innerPairs_mul_eq_le S R hm1p)
                    (Finset.sum_nonneg fun m₂ _ => mul_nonneg (tau_nonneg m₂) (hF0 m₁ m₂))
              _ = ∑ m₂ ∈ Icc 1 Nsr, tau m₁ * tau m₂ * F m₁ m₂ := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m₂ _ => by ring
          have hfib := hfiber (fun m₁ m₂ => 2 * V * ((1 / (Nat.lcm (q * m₁) (q * m₂) : ℝ)) *
            (Real.sqrt (apVar U α (q * Nat.gcd m₁ m₂) m₁) *
              Real.sqrt (apVar U α (q * Nat.gcd m₁ m₂) m₂))))
            (fun m₁ m₂ => by positivity)
          refine le_trans hfib (le_of_eq ?_)
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m₂ _ => by ring
      _ = 2 * V * ∑ q ∈ Qsupp, _ := by rw [Finset.mul_sum]
  -- Step 2: split `(m₁, m₂)` by `g₀ = Nat.gcd m₁ m₂ > Kcut` vs `≤ Kcut`.
  set Ttail : ℝ := 2 * V * ∑ q ∈ Qsupp, ∑ g₀ ∈ Icc (Kcut + 1) Nsr,
    ∑ a₁ ∈ Icc 1 (Nsr / g₀), ∑ a₂ ∈ Icc 1 (Nsr / g₀),
      tau (g₀ * a₁) * tau (g₀ * a₂) *
        ((1 / ((q * g₀ * a₁ * a₂ : ℕ) : ℝ)) *
          (Real.sqrt (apVar U α (q * g₀) (g₀ * a₁)) *
            Real.sqrt (apVar U α (q * g₀) (g₀ * a₂))))
  set Tclean : ℝ := 2 * V * ∑ q ∈ Qsupp, ∑ g₀ ∈ Icc 1 Kcut,
    ∑ a₁ ∈ Icc 1 (Nsr / g₀), ∑ a₂ ∈ Icc 1 (Nsr / g₀),
      tau (g₀ * a₁) * tau (g₀ * a₂) *
        ((1 / ((q * g₀ * a₁ * a₂ : ℕ) : ℝ)) *
          (Real.sqrt (apVar U α (q * g₀) (g₀ * a₁)) *
            Real.sqrt (apVar U α (q * g₀) (g₀ * a₂))))
  have hsplit_g0 :
      2 * V * ∑ q ∈ Qsupp, ∑ m₁ ∈ Icc 1 Nsr, ∑ m₂ ∈ Icc 1 Nsr,
        tau m₁ * tau m₂ *
          ((1 / (Nat.lcm (q * m₁) (q * m₂) : ℝ)) *
            (Real.sqrt (apVar U α (q * Nat.gcd m₁ m₂) m₁) *
              Real.sqrt (apVar U α (q * Nat.gcd m₁ m₂) m₂))) ≤ Ttail + Tclean := by
    simp only [Ttail, Tclean, ← mul_add, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) (by positivity)
    -- Map `(m₁, m₂) ∈ Icc 1 Nsr × Icc 1 Nsr` injectively to `(g₀, a₁, a₂)` with `g₀ = gcd m₁ m₂`.
    set Fq : ℕ → ℕ → ℕ → ℝ := fun g₀ a₁ a₂ =>
      tau (g₀ * a₁) * tau (g₀ * a₂) *
        ((1 / ((q * g₀ * a₁ * a₂ : ℕ) : ℝ)) *
          (Real.sqrt (apVar U α (q * g₀) (g₀ * a₁)) *
            Real.sqrt (apVar U α (q * g₀) (g₀ * a₂))))
    have hFq0 : ∀ g₀ a₁ a₂, 0 ≤ Fq g₀ a₁ a₂ := fun g₀ a₁ a₂ =>
      mul_nonneg (mul_nonneg (tau_nonneg _) (tau_nonneg _)) (by positivity)
    set Pairs := Icc 1 Nsr ×ˢ Icc 1 Nsr
    set Good := (Icc 1 (max Kcut Nsr)).sigma fun g₀ => Icc 1 (Nsr / g₀) ×ˢ Icc 1 (Nsr / g₀)
    set emb : ℕ × ℕ → (Σ _ : ℕ, ℕ × ℕ) :=
      fun p => ⟨Nat.gcd p.1 p.2, (p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)⟩
    have hemb_inj : Set.InjOn emb (Pairs : Set (ℕ × ℕ)) := by
      intro p₁ _ p₂ _ heq
      simp only [emb, Sigma.mk.inj_iff] at heq
      obtain ⟨hg_eq, hrest⟩ := heq
      have hpr := eq_of_heq hrest
      simp only [Prod.mk.injEq] at hpr
      have e1 : Nat.gcd p₁.1 p₁.2 * (p₁.1 / Nat.gcd p₁.1 p₁.2) = p₁.1 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left p₁.1 p₁.2)
      have e2 : Nat.gcd p₂.1 p₂.2 * (p₂.1 / Nat.gcd p₂.1 p₂.2) = p₂.1 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_left p₂.1 p₂.2)
      have e3 : Nat.gcd p₁.1 p₁.2 * (p₁.2 / Nat.gcd p₁.1 p₁.2) = p₁.2 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_right p₁.1 p₁.2)
      have e4 : Nat.gcd p₂.1 p₂.2 * (p₂.2 / Nat.gcd p₂.1 p₂.2) = p₂.2 :=
        Nat.mul_div_cancel' (Nat.gcd_dvd_right p₂.1 p₂.2)
      exact Prod.ext (by rw [← e1, ← e2, hpr.1, hg_eq]) (by rw [← e3, ← e4, hpr.2, hg_eq])
    have hemb_mem : ∀ p ∈ Pairs, emb p ∈ Good := by
      intro p hp
      simp only [Pairs, Finset.mem_product, mem_Icc] at hp
      have hgpos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 (by omega)
      have hgle : Nat.gcd p.1 p.2 ≤ p.1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p.1 p.2)
      have hgle2 : Nat.gcd p.1 p.2 ≤ p.2 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right p.1 p.2)
      simp only [Good, emb, Finset.mem_sigma, mem_Icc, Finset.mem_product]
      exact ⟨⟨hgpos, le_trans hgle (le_trans hp.1.2 (le_max_right _ _))⟩,
        ⟨Nat.div_pos hgle hgpos, Nat.div_le_div_right hp.1.2⟩,
        ⟨Nat.div_pos hgle2 hgpos, Nat.div_le_div_right hp.2.2⟩⟩
    have hlcm_eq : ∀ p ∈ Pairs,
        Nat.lcm (q * p.1) (q * p.2) =
          q * Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2) := by
      intro p hp
      simp only [Pairs, Finset.mem_product, mem_Icc] at hp
      have hgpos : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 (by omega)
      rw [Nat.lcm_mul_left]
      have hgl := Nat.gcd_mul_lcm p.1 p.2
      have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2)
      have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)
      have hmul : Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2 =
          Nat.gcd p.1 p.2 * (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2)) := by
        calc Nat.gcd p.1 p.2 * Nat.lcm p.1 p.2 = p.1 * p.2 := hgl
          _ = (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2)) *
                (Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2)) := by rw [h1, h2]
          _ = _ := by ring
      have hlcm : Nat.lcm p.1 p.2 =
          Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2) :=
        Nat.eq_of_mul_eq_mul_left hgpos hmul
      rw [hlcm]; ring
    have hsum1 : ∑ m₁ ∈ Icc 1 Nsr, ∑ m₂ ∈ Icc 1 Nsr,
        tau m₁ * tau m₂ *
          ((1 / (Nat.lcm (q * m₁) (q * m₂) : ℝ)) *
            (Real.sqrt (apVar U α (q * Nat.gcd m₁ m₂) m₁) *
              Real.sqrt (apVar U α (q * Nat.gcd m₁ m₂) m₂))) =
        ∑ p ∈ Pairs, Fq (emb p).1 (emb p).2.1 (emb p).2.2 := by
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun p hp => ?_
      simp only [Fq, emb]
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2),
        Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2), hlcm_eq p hp]
    have hsplit_Icc : Icc 1 (max Kcut Nsr) = Icc 1 Kcut ∪ Icc (Kcut + 1) Nsr := by
      ext g₀; simp only [mem_Icc, mem_union]; omega
    have hdisj_Icc : Disjoint (Icc 1 Kcut) (Icc (Kcut + 1) Nsr) :=
      Finset.disjoint_left.2 fun g₀ h1 h2 => by simp only [mem_Icc] at h1 h2; omega
    calc ∑ m₁ ∈ Icc 1 Nsr, ∑ m₂ ∈ Icc 1 Nsr, _
        = ∑ p ∈ Pairs, Fq (emb p).1 (emb p).2.1 (emb p).2.2 := hsum1
      _ = ∑ z ∈ Pairs.image emb, Fq z.1 z.2.1 z.2.2 :=
          (Finset.sum_image (f := fun z : Σ _ : ℕ, ℕ × ℕ => Fq z.1 z.2.1 z.2.2) hemb_inj).symm
      _ ≤ ∑ z ∈ Good, Fq z.1 z.2.1 z.2.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hemb_mem)
            fun z _ _ => hFq0 z.1 z.2.1 z.2.2
      _ = ∑ g₀ ∈ Icc 1 (max Kcut Nsr), ∑ a₁ ∈ Icc 1 (Nsr / g₀), ∑ a₂ ∈ Icc 1 (Nsr / g₀),
            Fq g₀ a₁ a₂ := by
          simp only [Good, Finset.sum_sigma, Finset.sum_product]
      _ = (∑ g₀ ∈ Icc (Kcut + 1) Nsr, ∑ a₁ ∈ Icc 1 (Nsr / g₀), ∑ a₂ ∈ Icc 1 (Nsr / g₀),
            Fq g₀ a₁ a₂) +
          (∑ g₀ ∈ Icc 1 Kcut, ∑ a₁ ∈ Icc 1 (Nsr / g₀), ∑ a₂ ∈ Icc 1 (Nsr / g₀),
            Fq g₀ a₁ a₂) := by
          rw [hsplit_Icc, Finset.sum_union hdisj_Icc, add_comm]
  -- Step 3: bound `Ttail` using `apVar_le_trivial`.
  have hTtail : Ttail ≤
      120 * V * U ^ 2 / Q * WP57.divD 2 (1 / 2) * (Kcut : ℝ) ^ (-(1 / 2 : ℝ)) * Hsr ^ 4 +
      30 * V * U * Hsr ^ 8 := by
    have hq_inv2 : ∑ q ∈ Qsupp, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 10 / Q := by
      calc ∑ q ∈ Qsupp, (1 : ℝ) / ((q : ℝ) ^ 2)
          ≤ ∑ _q ∈ Qsupp, (4 / Q ^ 2) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqlo : Q / 2 ≤ (q : ℝ) := (mem_filter.1 hq).2
            have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
        _ = (Qsupp.card : ℝ) * (4 / Q ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (5 * Q / 2) * (4 / Q ^ 2) := mul_le_mul_of_nonneg_right hQsupp_le (by positivity)
        _ = 10 / Q := by field_simp; ring
    have hq_inv1 : ∑ q ∈ Qsupp, (1 : ℝ) / (q : ℝ) ≤ 5 := by
      calc ∑ q ∈ Qsupp, (1 : ℝ) / (q : ℝ)
          ≤ ∑ _q ∈ Qsupp, (2 / Q) := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqlo : Q / 2 ≤ (q : ℝ) := (mem_filter.1 hq).2
            have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
            rw [div_le_div_iff₀ hqpos hQ0]; linarith
        _ = (Qsupp.card : ℝ) * (2 / Q) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (5 * Q / 2) * (2 / Q) := mul_le_mul_of_nonneg_right hQsupp_le (by positivity)
        _ = 5 := by field_simp
    have ha_sum : ∑ a ∈ Icc 1 Nsr, tau a / (a : ℝ) ≤ Hsr ^ 2 := by
      simpa only [pow_one, Hsr] using sum_tau_pow_div_le 1 Nsr
    have hg0_tail : ∑ g₀ ∈ Icc (Kcut + 1) Nsr, tau g₀ ^ 2 / ((g₀ : ℝ) ^ 2) ≤
        2 * WP57.divD 2 (1 / 2) * (Kcut : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hD0 : 0 ≤ WP57.divD 2 (1 / 2) := by
        unfold WP57.divD
        have hx1 : (2 : ℝ) ^ (-(1 / 2 : ℝ) / 2) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
        exact (Real.rpow_pos_of_pos (by linarith) _).le
      calc ∑ g₀ ∈ Icc (Kcut + 1) Nsr, tau g₀ ^ 2 / ((g₀ : ℝ) ^ 2)
          ≤ ∑ g₀ ∈ Icc (Kcut + 1) Nsr,
              WP57.divD 2 (1 / 2) * ((g₀ : ℝ) ^ (-(3 / 2 : ℝ))) := by
            refine Finset.sum_le_sum fun g₀ hg₀ => ?_
            have hg0p : 0 < g₀ := by simp only [mem_Icc] at hg₀; omega
            have hg0R : (0 : ℝ) < (g₀ : ℝ) := by exact_mod_cast hg0p
            have h1 := WP57.tau_rpow_le (c := 2) (e := 1 / 2) (by norm_num) (by norm_num) hg0p.ne'
            rw [Real.rpow_two] at h1
            have hpow : (g₀ : ℝ) ^ (1 / 2 : ℝ) / (g₀ : ℝ) ^ 2 = (g₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
              rw [← Real.rpow_two (g₀ : ℝ), ← Real.rpow_sub hg0R]; congr 1; norm_num
            calc tau g₀ ^ 2 / (g₀ : ℝ) ^ 2
                ≤ (WP57.divD 2 (1 / 2) * (g₀ : ℝ) ^ (1 / 2 : ℝ)) / (g₀ : ℝ) ^ 2 :=
                  div_le_div_of_nonneg_right h1 (sq_nonneg _)
              _ = WP57.divD 2 (1 / 2) * ((g₀ : ℝ) ^ (1 / 2 : ℝ) / (g₀ : ℝ) ^ 2) := by ring
              _ = WP57.divD 2 (1 / 2) * (g₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hpow]
        _ = WP57.divD 2 (1 / 2) * ∑ g₀ ∈ Icc (Kcut + 1) Nsr, (g₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ WP57.divD 2 (1 / 2) * (2 * (Kcut : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_inv_pow_three_halves_tail Kcut Nsr hKcut) hD0
        _ = 2 * WP57.divD 2 (1 / 2) * (Kcut : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    have hg0_all : ∑ g₀ ∈ Icc (Kcut + 1) Nsr, tau g₀ ^ 2 / (g₀ : ℝ) ≤ Hsr ^ 4 := by
      have hsub : Icc (Kcut + 1) Nsr ⊆ Icc 1 Nsr := Finset.Icc_subset_Icc_left (by omega)
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) ?_
      have h := sum_tau_pow_div_le 2 Nsr
      norm_num at h
      exact h
    have hpt_tail : ∀ q ∈ Qsupp, ∀ g₀ ∈ Icc (Kcut + 1) Nsr,
        ∀ a₁ ∈ Icc 1 (Nsr / g₀), ∀ a₂ ∈ Icc 1 (Nsr / g₀),
        tau (g₀ * a₁) * tau (g₀ * a₂) *
          ((1 / ((q * g₀ * a₁ * a₂ : ℕ) : ℝ)) *
            (Real.sqrt (apVar U α (q * g₀) (g₀ * a₁)) *
              Real.sqrt (apVar U α (q * g₀) (g₀ * a₂)))) ≤
          3 * U ^ 2 * ((1 / (q : ℝ) ^ 2) * (tau g₀ ^ 2 / (g₀ : ℝ) ^ 2) *
              (tau a₁ / (a₁ : ℝ)) * (tau a₂ / (a₂ : ℝ))) +
          3 * U * ((1 / (q : ℝ)) * (tau g₀ ^ 2 / (g₀ : ℝ)) *
              (tau a₁ / (a₁ : ℝ)) * (tau a₂ / (a₂ : ℝ))) := by
      intro q hq g₀ hg₀ a₁ ha₁ a₂ ha₂
      have hqm : q ∈ Icc 1 ⌊5 * Q / 2⌋₊ := (mem_filter.1 hq).1
      have hqp : 0 < q := by simp only [mem_Icc] at hqm; omega
      have hg0p : 0 < g₀ := by simp only [mem_Icc] at hg₀; omega
      have ha1p : 0 < a₁ := by simp only [mem_Icc] at ha₁; omega
      have ha2p : 0 < a₂ := by simp only [mem_Icc] at ha₂; omega
      have hqg : 0 < q * g₀ := Nat.mul_pos hqp hg0p
      have hv1 := apVar_le_trivial hU hα hqg (g₀ * a₁)
      have hv2 := apVar_le_trivial hU hα hqg (g₀ * a₂)
      have hprod_sqrt : Real.sqrt (apVar U α (q * g₀) (g₀ * a₁)) *
          Real.sqrt (apVar U α (q * g₀) (g₀ * a₂)) ≤
          3 * U ^ 2 / ((q * g₀ : ℕ) : ℝ) + 3 * U := by
        calc _ ≤ Real.sqrt (3 * U ^ 2 / ((q * g₀ : ℕ) : ℝ) + 3 * U) *
              Real.sqrt (3 * U ^ 2 / ((q * g₀ : ℕ) : ℝ) + 3 * U) :=
              mul_le_mul (Real.sqrt_le_sqrt hv1) (Real.sqrt_le_sqrt hv2)
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          _ = 3 * U ^ 2 / ((q * g₀ : ℕ) : ℝ) + 3 * U := Real.mul_self_sqrt (by positivity)
      have hτ : tau (g₀ * a₁) * tau (g₀ * a₂) ≤ tau g₀ ^ 2 * tau a₁ * tau a₂ := by
        calc tau (g₀ * a₁) * tau (g₀ * a₂)
            ≤ (tau g₀ * tau a₁) * (tau g₀ * tau a₂) :=
              mul_le_mul (tau_mul_le g₀ a₁) (tau_mul_le g₀ a₂) (tau_nonneg _)
                (mul_nonneg (tau_nonneg _) (tau_nonneg _))
          _ = tau g₀ ^ 2 * tau a₁ * tau a₂ := by ring
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp
      have hg0R : (0 : ℝ) < (g₀ : ℝ) := by exact_mod_cast hg0p
      have ha1R : (0 : ℝ) < (a₁ : ℝ) := by exact_mod_cast ha1p
      have ha2R : (0 : ℝ) < (a₂ : ℝ) := by exact_mod_cast ha2p
      calc tau (g₀ * a₁) * tau (g₀ * a₂) *
            ((1 / ((q * g₀ * a₁ * a₂ : ℕ) : ℝ)) *
              (Real.sqrt (apVar U α (q * g₀) (g₀ * a₁)) *
                Real.sqrt (apVar U α (q * g₀) (g₀ * a₂))))
          ≤ (tau g₀ ^ 2 * tau a₁ * tau a₂) *
              ((1 / ((q * g₀ * a₁ * a₂ : ℕ) : ℝ)) *
                (3 * U ^ 2 / ((q * g₀ : ℕ) : ℝ) + 3 * U)) :=
            mul_le_mul hτ (mul_le_mul_of_nonneg_left hprod_sqrt (by positivity))
              (by positivity)
              (mul_nonneg (mul_nonneg (sq_nonneg _) (tau_nonneg _)) (tau_nonneg _))
        _ = _ := by push_cast; field_simp
    have hHsr0 : 0 ≤ Hsr := by
      have := Real.log_nonneg (le_max_left (1 : ℝ) (Nsr : ℝ)); linarith
    have hD0 : 0 ≤ WP57.divD 2 (1 / 2) := by
      unfold WP57.divD
      have hx1 : (2 : ℝ) ^ (-(1 / 2 : ℝ) / 2) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
      exact (Real.rpow_pos_of_pos (by linarith) _).le
    calc Ttail ≤ 2 * V * ∑ q ∈ Qsupp, ∑ g₀ ∈ Icc (Kcut + 1) Nsr,
            ∑ a₁ ∈ Icc 1 (Nsr / g₀), ∑ a₂ ∈ Icc 1 (Nsr / g₀),
              (3 * U ^ 2 * ((1 / (q : ℝ) ^ 2) * (tau g₀ ^ 2 / (g₀ : ℝ) ^ 2) *
                  (tau a₁ / (a₁ : ℝ)) * (tau a₂ / (a₂ : ℝ))) +
              3 * U * ((1 / (q : ℝ)) * (tau g₀ ^ 2 / (g₀ : ℝ)) *
                  (tau a₁ / (a₁ : ℝ)) * (tau a₂ / (a₂ : ℝ)))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q hq =>
            Finset.sum_le_sum fun g₀ hg₀ => Finset.sum_le_sum fun a₁ ha₁ =>
              Finset.sum_le_sum fun a₂ ha₂ => hpt_tail q hq g₀ hg₀ a₁ ha₁ a₂ ha₂) (by positivity)
      _ ≤ 2 * V * (3 * U ^ 2 * (∑ q ∈ Qsupp, 1 / (q : ℝ) ^ 2) *
            (∑ g₀ ∈ Icc (Kcut + 1) Nsr, tau g₀ ^ 2 / (g₀ : ℝ) ^ 2) *
            (∑ a ∈ Icc 1 Nsr, tau a / (a : ℝ)) ^ 2 +
          3 * U * (∑ q ∈ Qsupp, 1 / (q : ℝ)) *
            (∑ g₀ ∈ Icc (Kcut + 1) Nsr, tau g₀ ^ 2 / (g₀ : ℝ)) *
            (∑ a ∈ Icc 1 Nsr, tau a / (a : ℝ)) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub_a : ∀ g₀, Icc 1 (Nsr / g₀) ⊆ Icc 1 Nsr := fun g₀ =>
            Finset.Icc_subset_Icc_right (Nat.div_le_self Nsr g₀)
          simp_rw [Finset.sum_add_distrib]
          refine add_le_add ?_ ?_
          · calc ∑ q ∈ Qsupp, ∑ g₀ ∈ Icc (Kcut + 1) Nsr,
                  ∑ a₁ ∈ Icc 1 (Nsr / g₀), ∑ a₂ ∈ Icc 1 (Nsr / g₀),
                    3 * U ^ 2 * ((1 / (q : ℝ) ^ 2) * (tau g₀ ^ 2 / (g₀ : ℝ) ^ 2) *
                      (tau a₁ / (a₁ : ℝ)) * (tau a₂ / (a₂ : ℝ)))
                ≤ ∑ q ∈ Qsupp, ∑ g₀ ∈ Icc (Kcut + 1) Nsr,
                    ∑ a₁ ∈ Icc 1 Nsr, ∑ a₂ ∈ Icc 1 Nsr,
                      3 * U ^ 2 * ((1 / (q : ℝ) ^ 2) * (tau g₀ ^ 2 / (g₀ : ℝ) ^ 2) *
                        (tau a₁ / (a₁ : ℝ)) * (tau a₂ / (a₂ : ℝ))) :=
                  Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun g₀ _ =>
                    le_trans (Finset.sum_le_sum fun a₁ _ =>
                      Finset.sum_le_sum_of_subset_of_nonneg (hsub_a g₀) fun a₂ _ _ =>
                        mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
                          (div_nonneg (sq_nonneg _) (sq_nonneg _)))
                          (div_nonneg (tau_nonneg _) (Nat.cast_nonneg _)))
                          (div_nonneg (tau_nonneg _) (Nat.cast_nonneg _))))
                      (Finset.sum_le_sum_of_subset_of_nonneg (hsub_a g₀) fun a₁ _ _ =>
                        Finset.sum_nonneg fun a₂ _ =>
                          mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
                            (div_nonneg (sq_nonneg _) (sq_nonneg _)))
                            (div_nonneg (tau_nonneg _) (Nat.cast_nonneg _)))
                            (div_nonneg (tau_nonneg _) (Nat.cast_nonneg _))))
              _ = 3 * U ^ 2 * (∑ q ∈ Qsupp, 1 / (q : ℝ) ^ 2) *
                    (∑ g₀ ∈ Icc (Kcut + 1) Nsr, tau g₀ ^ 2 / (g₀ : ℝ) ^ 2) *
                    (∑ a ∈ Icc 1 Nsr, tau a / (a : ℝ)) ^ 2 := by
                  set Sa := ∑ a ∈ Icc 1 Nsr, tau a / (a : ℝ)
                  set Sg := ∑ g₀ ∈ Icc (Kcut + 1) Nsr, tau g₀ ^ 2 / (g₀ : ℝ) ^ 2
                  set Sq := ∑ q ∈ Qsupp, 1 / (q : ℝ) ^ 2
                  have h1 : ∀ q g₀ a₁, ∑ a₂ ∈ Icc 1 Nsr,
                      3 * U ^ 2 * ((1 / (q : ℝ) ^ 2) * (tau g₀ ^ 2 / (g₀ : ℝ) ^ 2) *
                        (tau a₁ / (a₁ : ℝ)) * (tau a₂ / (a₂ : ℝ))) =
                      (3 * U ^ 2 * (1 / (q : ℝ) ^ 2) * (tau g₀ ^ 2 / (g₀ : ℝ) ^ 2) * Sa) *
                        (tau a₁ / (a₁ : ℝ)) := fun q g₀ a₁ => by
                    rw [show (3 * U ^ 2 * (1 / (q : ℝ) ^ 2) * (tau g₀ ^ 2 / (g₀ : ℝ) ^ 2) * Sa) *
                        (tau a₁ / (a₁ : ℝ)) =
                      (3 * U ^ 2 * (1 / (q : ℝ) ^ 2) * (tau g₀ ^ 2 / (g₀ : ℝ) ^ 2) *
                        (tau a₁ / (a₁ : ℝ))) * Sa by ring]
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a₂ _ => by ring
                  have h2 : ∀ q g₀, ∑ a₁ ∈ Icc 1 Nsr,
                      (3 * U ^ 2 * (1 / (q : ℝ) ^ 2) * (tau g₀ ^ 2 / (g₀ : ℝ) ^ 2) * Sa) *
                        (tau a₁ / (a₁ : ℝ)) =
                      (3 * U ^ 2 * (1 / (q : ℝ) ^ 2) * Sa ^ 2) * (tau g₀ ^ 2 / (g₀ : ℝ) ^ 2) := fun q g₀ => by
                    rw [← Finset.mul_sum]; ring
                  have h3 : ∀ q, ∑ g₀ ∈ Icc (Kcut + 1) Nsr,
                      (3 * U ^ 2 * (1 / (q : ℝ) ^ 2) * Sa ^ 2) * (tau g₀ ^ 2 / (g₀ : ℝ) ^ 2) =
                      (3 * U ^ 2 * Sg * Sa ^ 2) * (1 / (q : ℝ) ^ 2) := fun q => by
                    rw [← Finset.mul_sum]; ring
                  simp_rw [h1, h2, h3, ← Finset.mul_sum]
                  ring
          · calc ∑ q ∈ Qsupp, ∑ g₀ ∈ Icc (Kcut + 1) Nsr,
                  ∑ a₁ ∈ Icc 1 (Nsr / g₀), ∑ a₂ ∈ Icc 1 (Nsr / g₀),
                    3 * U * ((1 / (q : ℝ)) * (tau g₀ ^ 2 / (g₀ : ℝ)) *
                      (tau a₁ / (a₁ : ℝ)) * (tau a₂ / (a₂ : ℝ)))
                ≤ ∑ q ∈ Qsupp, ∑ g₀ ∈ Icc (Kcut + 1) Nsr,
                    ∑ a₁ ∈ Icc 1 Nsr, ∑ a₂ ∈ Icc 1 Nsr,
                      3 * U * ((1 / (q : ℝ)) * (tau g₀ ^ 2 / (g₀ : ℝ)) *
                        (tau a₁ / (a₁ : ℝ)) * (tau a₂ / (a₂ : ℝ))) :=
                  Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun g₀ _ =>
                    le_trans (Finset.sum_le_sum fun a₁ _ =>
                      Finset.sum_le_sum_of_subset_of_nonneg (hsub_a g₀) fun a₂ _ _ =>
                        mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
                          (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
                          (div_nonneg (tau_nonneg _) (Nat.cast_nonneg _)))
                          (div_nonneg (tau_nonneg _) (Nat.cast_nonneg _))))
                      (Finset.sum_le_sum_of_subset_of_nonneg (hsub_a g₀) fun a₁ _ _ =>
                        Finset.sum_nonneg fun a₂ _ =>
                          mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
                            (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
                            (div_nonneg (tau_nonneg _) (Nat.cast_nonneg _)))
                            (div_nonneg (tau_nonneg _) (Nat.cast_nonneg _))))
              _ = 3 * U * (∑ q ∈ Qsupp, 1 / (q : ℝ)) *
                    (∑ g₀ ∈ Icc (Kcut + 1) Nsr, tau g₀ ^ 2 / (g₀ : ℝ)) *
                    (∑ a ∈ Icc 1 Nsr, tau a / (a : ℝ)) ^ 2 := by
                  set Sa := ∑ a ∈ Icc 1 Nsr, tau a / (a : ℝ)
                  set Sg := ∑ g₀ ∈ Icc (Kcut + 1) Nsr, tau g₀ ^ 2 / (g₀ : ℝ)
                  set Sq := ∑ q ∈ Qsupp, 1 / (q : ℝ)
                  have h1 : ∀ q g₀ a₁, ∑ a₂ ∈ Icc 1 Nsr,
                      3 * U * ((1 / (q : ℝ)) * (tau g₀ ^ 2 / (g₀ : ℝ)) *
                        (tau a₁ / (a₁ : ℝ)) * (tau a₂ / (a₂ : ℝ))) =
                      (3 * U * (1 / (q : ℝ)) * (tau g₀ ^ 2 / (g₀ : ℝ)) * Sa) *
                        (tau a₁ / (a₁ : ℝ)) := fun q g₀ a₁ => by
                    rw [show (3 * U * (1 / (q : ℝ)) * (tau g₀ ^ 2 / (g₀ : ℝ)) * Sa) *
                        (tau a₁ / (a₁ : ℝ)) =
                      (3 * U * (1 / (q : ℝ)) * (tau g₀ ^ 2 / (g₀ : ℝ)) *
                        (tau a₁ / (a₁ : ℝ))) * Sa by ring]
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a₂ _ => by ring
                  have h2 : ∀ q g₀, ∑ a₁ ∈ Icc 1 Nsr,
                      (3 * U * (1 / (q : ℝ)) * (tau g₀ ^ 2 / (g₀ : ℝ)) * Sa) *
                        (tau a₁ / (a₁ : ℝ)) =
                      (3 * U * (1 / (q : ℝ)) * Sa ^ 2) * (tau g₀ ^ 2 / (g₀ : ℝ)) := fun q g₀ => by
                    rw [← Finset.mul_sum]; ring
                  have h3 : ∀ q, ∑ g₀ ∈ Icc (Kcut + 1) Nsr,
                      (3 * U * (1 / (q : ℝ)) * Sa ^ 2) * (tau g₀ ^ 2 / (g₀ : ℝ)) =
                      (3 * U * Sg * Sa ^ 2) * (1 / (q : ℝ)) := fun q => by
                    rw [← Finset.mul_sum]; ring
                  simp_rw [h1, h2, h3, ← Finset.mul_sum]
                  ring
      _ ≤ 2 * V * (3 * U ^ 2 * (10 / Q) *
            (2 * WP57.divD 2 (1 / 2) * (Kcut : ℝ) ^ (-(1 / 2 : ℝ))) * (Hsr ^ 2) ^ 2 +
          3 * U * 5 * Hsr ^ 4 * (Hsr ^ 2) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact mul_le_mul
              (mul_le_mul
                (mul_le_mul_of_nonneg_left hq_inv2 (by positivity))
                hg0_tail (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (sq_nonneg _))
                (by positivity))
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => div_nonneg (tau_nonneg _) (Nat.cast_nonneg _))
                ha_sum 2)
              (sq_nonneg _) (by positivity)
          · exact mul_le_mul
              (mul_le_mul
                (mul_le_mul_of_nonneg_left hq_inv1 (by positivity))
                hg0_all (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
                (by positivity))
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => div_nonneg (tau_nonneg _) (Nat.cast_nonneg _))
                ha_sum 2)
              (sq_nonneg _) (by positivity)
      _ = 120 * V * U ^ 2 / Q * WP57.divD 2 (1 / 2) * (Kcut : ℝ) ^ (-(1 / 2 : ℝ)) * Hsr ^ 4 +
          30 * V * U * Hsr ^ 8 := by ring
  -- Step 4: bound `Tclean` via Cauchy–Schwarz in `a` and reindexing `(q, g₀, a) ↦ (m, g, g₀)`.
  have hTclean : Tclean ≤ (4 * V / Q) * Hsr *
      ∑ m ∈ Icc 1 Nsr, (tau m ^ 3 / (m : ℝ)) * ∑ g ∈ Icc 1 M, apVar U α g m := by
    have hcs_clean : ∑ q ∈ Qsupp, ∑ g₀ ∈ Icc 1 Kcut,
        ∑ a₁ ∈ Icc 1 (Nsr / g₀), ∑ a₂ ∈ Icc 1 (Nsr / g₀),
          tau (g₀ * a₁) * tau (g₀ * a₂) *
            ((1 / ((q * g₀ * a₁ * a₂ : ℕ) : ℝ)) *
              (Real.sqrt (apVar U α (q * g₀) (g₀ * a₁)) *
                Real.sqrt (apVar U α (q * g₀) (g₀ * a₂)))) ≤
        Hsr * ∑ q ∈ Qsupp, ∑ g₀ ∈ Icc 1 Kcut, ∑ a ∈ Icc 1 (Nsr / g₀),
          (tau (g₀ * a) ^ 2 / ((q * g₀ * a : ℕ) : ℝ)) * apVar U α (q * g₀) (g₀ * a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun g₀ hg₀ => ?_
      have hqm : q ∈ Icc 1 ⌊5 * Q / 2⌋₊ := (mem_filter.1 hq).1
      have hqp : 0 < q := by simp only [mem_Icc] at hqm; omega
      have hg0p : 0 < g₀ := by simp only [mem_Icc] at hg₀; omega
      have hfac : ∑ a₁ ∈ Icc 1 (Nsr / g₀), ∑ a₂ ∈ Icc 1 (Nsr / g₀),
          tau (g₀ * a₁) * tau (g₀ * a₂) *
            ((1 / ((q * g₀ * a₁ * a₂ : ℕ) : ℝ)) *
              (Real.sqrt (apVar U α (q * g₀) (g₀ * a₁)) *
                Real.sqrt (apVar U α (q * g₀) (g₀ * a₂)))) =
          (1 / ((q * g₀ : ℕ) : ℝ)) *
            (∑ a ∈ Icc 1 (Nsr / g₀),
              (1 / Real.sqrt (a : ℝ)) *
                (tau (g₀ * a) / Real.sqrt (a : ℝ) * Real.sqrt (apVar U α (q * g₀) (g₀ * a)))) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ ha₂ => ?_
        have ha1R : (0 : ℝ) < (a₁ : ℝ) := by exact_mod_cast (mem_Icc.1 ha₁).1
        have ha2R : (0 : ℝ) < (a₂ : ℝ) := by exact_mod_cast (mem_Icc.1 ha₂).1
        have hs1 : (a₁ : ℝ) = Real.sqrt (a₁ : ℝ) ^ 2 := (Real.sq_sqrt ha1R.le).symm
        have hs2 : (a₂ : ℝ) = Real.sqrt (a₂ : ℝ) ^ 2 := (Real.sq_sqrt ha2R.le).symm
        push_cast
        have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp
        have hg0R : (0 : ℝ) < (g₀ : ℝ) := by exact_mod_cast hg0p
        have hsr1 : Real.sqrt (a₁ : ℝ) ≠ 0 := (Real.sqrt_pos.2 ha1R).ne'
        have hsr2 : Real.sqrt (a₂ : ℝ) ≠ 0 := (Real.sqrt_pos.2 ha2R).ne'
        conv_lhs => rw [hs1, hs2]
        field_simp
      rw [hfac]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Icc 1 (Nsr / g₀))
        (fun a => 1 / Real.sqrt (a : ℝ))
        (fun a => tau (g₀ * a) / Real.sqrt (a : ℝ) * Real.sqrt (apVar U α (q * g₀) (g₀ * a)))
      have hharm : ∑ a ∈ Icc 1 (Nsr / g₀), (1 / Real.sqrt (a : ℝ)) ^ 2 ≤ Hsr := by
        have h1 : ∑ a ∈ Icc 1 (Nsr / g₀), (1 / Real.sqrt (a : ℝ)) ^ 2 =
            ∑ a ∈ Icc 1 (Nsr / g₀), (1 : ℝ) / (a : ℝ) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg a)]
        rw [h1]
        have hsub : Icc 1 (Nsr / g₀) ⊆ Icc 1 Nsr :=
          Finset.Icc_subset_Icc_right (Nat.div_le_self Nsr g₀)
        exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
          (harmonic_le_one_add_log Nsr)
      have hsq2 : ∑ a ∈ Icc 1 (Nsr / g₀),
          (tau (g₀ * a) / Real.sqrt (a : ℝ) * Real.sqrt (apVar U α (q * g₀) (g₀ * a))) ^ 2 =
          ∑ a ∈ Icc 1 (Nsr / g₀),
            (tau (g₀ * a) ^ 2 / (a : ℝ)) * apVar U α (q * g₀) (g₀ * a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg a),
          Real.sq_sqrt (apVar_nonneg U α (q * g₀) (g₀ * a))]
      calc (1 / ((q * g₀ : ℕ) : ℝ)) * _
          ≤ (1 / ((q * g₀ : ℕ) : ℝ)) *
              ((∑ a ∈ Icc 1 (Nsr / g₀), (1 / Real.sqrt (a : ℝ)) ^ 2) *
                (∑ a ∈ Icc 1 (Nsr / g₀),
                  (tau (g₀ * a) / Real.sqrt (a : ℝ) *
                    Real.sqrt (apVar U α (q * g₀) (g₀ * a))) ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ ≤ (1 / ((q * g₀ : ℕ) : ℝ)) *
              (Hsr * ∑ a ∈ Icc 1 (Nsr / g₀),
                (tau (g₀ * a) ^ 2 / (a : ℝ)) * apVar U α (q * g₀) (g₀ * a)) := by
            rw [hsq2]
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hharm
                (Finset.sum_nonneg fun a _ =>
                  mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
                    (apVar_nonneg U α (q * g₀) (g₀ * a)))) (by positivity)
        _ = Hsr * ∑ a ∈ Icc 1 (Nsr / g₀),
              (tau (g₀ * a) ^ 2 / ((q * g₀ * a : ℕ) : ℝ)) * apVar U α (q * g₀) (g₀ * a) := by
            rw [mul_left_comm]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            push_cast; ring
    -- Reindex `(q, g₀, a) ↦ (m = g₀ * a, g = q * g₀, g₀)`.
    have hreindex :
        ∑ q ∈ Qsupp, ∑ g₀ ∈ Icc 1 Kcut, ∑ a ∈ Icc 1 (Nsr / g₀),
          (tau (g₀ * a) ^ 2 / ((q * g₀ * a : ℕ) : ℝ)) * apVar U α (q * g₀) (g₀ * a) ≤
        (2 / Q) * ∑ m ∈ Icc 1 Nsr, (tau m ^ 3 / (m : ℝ)) *
          ∑ g ∈ Icc 1 M, apVar U α g m := by
      set Dom := Qsupp.sigma fun _ => (Icc 1 Kcut).sigma fun g₀ => Icc 1 (Nsr / g₀)
      set Cod := (Icc 1 Nsr).sigma fun m => (Icc 1 M) ×ˢ m.divisors
      set emb : (Σ _ : ℕ, Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ × ℕ) :=
        fun t => ⟨t.2.1 * t.2.2, (t.1 * t.2.1, t.2.1)⟩
      have hemb_inj : Set.InjOn emb (Dom : Set (Σ _ : ℕ, Σ _ : ℕ, ℕ)) := by
        intro t₁ h₁ t₂ h₂ heq
        simp only [Finset.mem_coe, Dom, Finset.mem_sigma, mem_Icc] at h₁ h₂
        simp only [emb, Sigma.mk.inj_iff] at heq
        obtain ⟨hm_eq, hrest⟩ := heq
        have hpr := eq_of_heq hrest
        simp only [Prod.mk.injEq] at hpr
        have hg0p : 0 < t₁.2.1 := by omega
        have hg0_eq : t₁.2.1 = t₂.2.1 := hpr.2
        have hq_eq : t₁.1 = t₂.1 :=
          Nat.eq_of_mul_eq_mul_right hg0p (by rw [← hg0_eq] at hpr; exact hpr.1)
        have ha_eq : t₁.2.2 = t₂.2.2 :=
          Nat.eq_of_mul_eq_mul_left hg0p (by rw [← hg0_eq] at hm_eq; exact hm_eq)
        rcases t₁ with ⟨q₁, ⟨g₁, a₁⟩⟩; rcases t₂ with ⟨q₂, ⟨g₂, a₂⟩⟩
        simp only at hq_eq hg0_eq ha_eq
        subst hq_eq; subst hg0_eq; subst ha_eq; rfl
      have hemb_mem : ∀ t ∈ Dom, emb t ∈ Cod := by
        intro ⟨q, ⟨g₀, a⟩⟩ ht
        simp only [Dom, Qsupp, Finset.mem_sigma, mem_filter, mem_Icc] at ht
        have hqp : 0 < q := by omega
        have hg0p : 0 < g₀ := by omega
        have hap : 0 < a := by omega
        have hm_pos : 0 < g₀ * a := Nat.mul_pos hg0p hap
        have hm_le : g₀ * a ≤ Nsr := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le hg0p).1 ht.2.2.2
        have hg_pos : 0 < q * g₀ := Nat.mul_pos hqp hg0p
        have hg_le : q * g₀ ≤ M := Nat.mul_le_mul ht.1.1.2 ht.2.1.2
        simp only [Cod, emb, Finset.mem_sigma, mem_Icc, Finset.mem_product, Nat.mem_divisors]
        exact ⟨⟨hm_pos, hm_le⟩, ⟨hg_pos, hg_le⟩, dvd_mul_right g₀ a, hm_pos.ne'⟩
      have hlhs : ∑ q ∈ Qsupp, ∑ g₀ ∈ Icc 1 Kcut, ∑ a ∈ Icc 1 (Nsr / g₀),
          (tau (g₀ * a) ^ 2 / ((q * g₀ * a : ℕ) : ℝ)) * apVar U α (q * g₀) (g₀ * a) =
          ∑ t ∈ Dom, (tau (t.2.1 * t.2.2) ^ 2 / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)) *
            apVar U α (t.1 * t.2.1) (t.2.1 * t.2.2) := by
        simp only [Dom, Finset.sum_sigma]
      have hrhs : (2 / Q) * ∑ m ∈ Icc 1 Nsr, (tau m ^ 3 / (m : ℝ)) *
            ∑ g ∈ Icc 1 M, apVar U α g m =
          ∑ z ∈ Cod, (2 / Q) * ((tau z.1 ^ 2 / (z.1 : ℝ)) * apVar U α z.2.1 z.1) := by
        simp only [Cod, Finset.sum_sigma, Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        unfold tau; ring
      rw [hlhs, hrhs]
      calc ∑ t ∈ Dom, (tau (t.2.1 * t.2.2) ^ 2 / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ)) *
            apVar U α (t.1 * t.2.1) (t.2.1 * t.2.2)
          ≤ ∑ t ∈ Dom, (2 / Q) *
              ((tau (emb t).1 ^ 2 / ((emb t).1 : ℝ)) * apVar U α (emb t).2.1 (emb t).1) := by
            refine Finset.sum_le_sum fun ⟨q, ⟨g₀, a⟩⟩ ht => ?_
            simp only [Dom, Qsupp, Finset.mem_sigma, mem_filter, mem_Icc] at ht
            have hqlo : Q / 2 ≤ (q : ℝ) := ht.1.2
            have hm_pos : (0 : ℝ) < ((g₀ * a : ℕ) : ℝ) := by
              exact_mod_cast Nat.mul_pos (show 0 < g₀ by omega) (show 0 < a by omega)
            simp only [emb]
            have hinv : 1 / ((q * g₀ * a : ℕ) : ℝ) ≤ (2 / Q) * (1 / ((g₀ * a : ℕ) : ℝ)) := by
              have hcast : ((q * g₀ * a : ℕ) : ℝ) = (q : ℝ) * ((g₀ * a : ℕ) : ℝ) := by
                push_cast; ring
              rw [hcast, show (2 / Q) * (1 / ((g₀ * a : ℕ) : ℝ)) =
                1 / ((Q / 2) * ((g₀ * a : ℕ) : ℝ)) by field_simp]
              exact div_le_div_of_nonneg_left zero_le_one (by positivity)
                (mul_le_mul_of_nonneg_right hqlo hm_pos.le)
            calc (tau (g₀ * a) ^ 2 / ((q * g₀ * a : ℕ) : ℝ)) * apVar U α (q * g₀) (g₀ * a)
                = tau (g₀ * a) ^ 2 * (1 / ((q * g₀ * a : ℕ) : ℝ)) * apVar U α (q * g₀) (g₀ * a) := by
                  ring
              _ ≤ tau (g₀ * a) ^ 2 * ((2 / Q) * (1 / ((g₀ * a : ℕ) : ℝ))) *
                    apVar U α (q * g₀) (g₀ * a) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hinv (sq_nonneg _))
                    (apVar_nonneg U α (q * g₀) (g₀ * a))
              _ = (2 / Q) * ((tau (g₀ * a) ^ 2 / ((g₀ * a : ℕ) : ℝ)) *
                    apVar U α (q * g₀) (g₀ * a)) := by ring
        _ = ∑ z ∈ Dom.image emb, (2 / Q) * ((tau z.1 ^ 2 / (z.1 : ℝ)) * apVar U α z.2.1 z.1) :=
            (Finset.sum_image (f := fun z : Σ _ : ℕ, ℕ × ℕ =>
              (2 / Q) * ((tau z.1 ^ 2 / (z.1 : ℝ)) * apVar U α z.2.1 z.1)) hemb_inj).symm
        _ ≤ ∑ z ∈ Cod, (2 / Q) * ((tau z.1 ^ 2 / (z.1 : ℝ)) * apVar U α z.2.1 z.1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hemb_mem)
              fun z _ _ => mul_nonneg (by positivity)
                (mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (apVar_nonneg _ _ _ _))
    have hHsr0 : 0 ≤ Hsr := by
      have := Real.log_nonneg (le_max_left (1 : ℝ) (Nsr : ℝ)); linarith
    calc Tclean ≤ 2 * V * (Hsr * ((2 / Q) * ∑ m ∈ Icc 1 Nsr,
            (tau m ^ 3 / (m : ℝ)) * ∑ g ∈ Icc 1 M, apVar U α g m)) :=
          mul_le_mul_of_nonneg_left (le_trans hcs_clean (mul_le_mul_of_nonneg_left hreindex hHsr0))
            (by positivity)
      _ = (4 * V / Q) * Hsr * ∑ m ∈ Icc 1 Nsr,
            (tau m ^ 3 / (m : ℝ)) * ∑ g ∈ Icc 1 M, apVar U α g m := by ring
  linarith

private lemma two_pow_ceil_two_B_le_p (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let jβ := A + 20 + (2 : ℝ) ^ (5 * (2 * B + 4)) + 2 ^ (30 : ℝ) + (2 : ℝ) ^ (B + 2)
    let p := 4 * (A + B * jβ + 25) + 40
    140 ≤ p ∧ 2 * A ≤ p ∧ ((2 ^ ⌈2 * B⌉₊ : ℕ) : ℝ) ≤ p := by
  intro jβ p
  have hjβ_pos : 0 ≤ jβ := by positivity
  have hp140 : 140 ≤ p := by
    have : 0 ≤ B * jβ := mul_nonneg hB hjβ_pos
    simp only [p]; linarith
  have hp2A : 2 * A ≤ p := by
    have : 0 ≤ B * jβ := mul_nonneg hB hjβ_pos
    simp only [p]; linarith
  have hpow : ((2 ^ ⌈2 * B⌉₊ : ℕ) : ℝ) ≤ p := by
    by_cases hB1 : B < 1
    · have hc : ⌈2 * B⌉₊ ≤ 2 := Nat.ceil_le.2 (by norm_num; linarith)
      have h2 : (2 ^ ⌈2 * B⌉₊ : ℕ) ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hc
      have hR : ((2 ^ ⌈2 * B⌉₊ : ℕ) : ℝ) ≤ 4 := by exact_mod_cast h2
      linarith
    · push Not at hB1
      have hceil : (⌈2 * B⌉₊ : ℝ) ≤ 2 * B + 1 := (Nat.ceil_lt_add_one (by linarith)).le
      have h1 : ((2 ^ ⌈2 * B⌉₊ : ℕ) : ℝ) = (2 : ℝ) ^ (⌈2 * B⌉₊ : ℝ) := by
        rw [Real.rpow_natCast]; push_cast; rfl
      have h2 : (2 : ℝ) ^ (⌈2 * B⌉₊ : ℝ) ≤ (2 : ℝ) ^ (5 * (2 * B + 4)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h3 : (2 : ℝ) ^ (5 * (2 * B + 4)) ≤ jβ := by
        simp only [jβ]; linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (30 : ℝ),
          Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (B + 2)]
      have h4 : jβ ≤ B * jβ := le_mul_of_one_le_left hjβ_pos hB1
      simp only [p] at *
      linarith
  exact ⟨hp140, hp2A, hpow⟩

private lemma variance_threshold_aux {σ b x U Q : ℝ} (hσ : 0 < σ) (_hb : 0 < b) (hx : 1 < x)
    (hQ : 1 / 2 < Q) (ha1 : Q < U * x ^ (-σ))
    (ht : max 10 (max (4 / σ) (2 * (b + 2) / σ)) ≤ Real.log (Real.log x)) :
    50 ≤ Real.log x ∧ 1 + Real.log (16 * x ^ 2) ≤ 3 * Real.log x ∧
      2 ≤ x ^ (σ / 2) ∧ 2 * Real.log x ^ b ≤ U := by
  set t := Real.log (Real.log x)
  set Lx := Real.log x
  have hx0 : 0 < x := by linarith
  have hlogpos : 0 < Lx := Real.log_pos hx
  have hexpt : Real.exp t = Lx := Real.exp_log hlogpos
  have ht10 : 10 ≤ t := le_trans (le_max_left _ _) ht
  have ht_sig : 4 / σ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht
  have ht_b : 2 * (b + 2) / σ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht
  have hlog_ge : 50 ≤ Lx := by
    have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ t by linarith)
    rw [hexpt] at hq; nlinarith
  have hH_ge : 1 + Real.log (16 * x ^ 2) ≤ 3 * Lx := by
    have h1 : Real.log (16 * x ^ 2) = Real.log 16 + 2 * Lx := by
      rw [Real.log_mul (by norm_num) (sq_pos_of_pos hx0).ne', Real.log_pow]; push_cast; ring
    have h16 : Real.log 16 ≤ 4 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h2e 4
    linarith
  have hYcut_ge : 2 ≤ x ^ (σ / 2) := by
    rw [Real.rpow_def_of_pos hx0]
    have hst : 4 ≤ σ * t := by
      have := (div_le_iff₀ hσ).1 ht_sig; linarith
    have ht_le_e : t ≤ Lx := by
      rw [← hexpt]; linarith [Real.add_one_le_exp t]
    have h1 : 2 ≤ Lx * (σ / 2) := by nlinarith
    have h2 : (2 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ); linarith
    exact le_trans h2 (Real.exp_le_exp.2 h1)
  have hU_ge_sw : 2 * Lx ^ b ≤ U := by
    have hU_gt : (1 / 2) * x ^ σ < U := by
      have h2 : Q * x ^ σ < U := by
        have := mul_lt_mul_of_pos_right ha1 (Real.rpow_pos_of_pos hx0 σ)
        rwa [mul_assoc, ← Real.rpow_add hx0, neg_add_cancel, Real.rpow_zero, mul_one] at this
      have h3 : (1 / 2) * x ^ σ < Q * x ^ σ :=
        mul_lt_mul_of_pos_right hQ (Real.rpow_pos_of_pos hx0 σ)
      linarith
    have hlog4 : Real.log 4 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h1 := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
      linarith
    have hkey : Real.log 4 + b * t ≤ σ * Lx := by
      have hquad : t ^ 2 / 2 ≤ Lx := by
        have := Real.quadratic_le_exp_of_nonneg (show 0 ≤ t by linarith)
        rw [hexpt] at this; linarith
      have hbt : 2 * (b + 2) ≤ σ * t := by
        have := (div_le_iff₀ hσ).1 ht_b; linarith
      have h1 : (b + 2) * t ≤ σ * (t ^ 2 / 2) := by nlinarith
      have h2 : σ * (t ^ 2 / 2) ≤ σ * Lx := mul_le_mul_of_nonneg_left hquad hσ.le
      linarith
    have hexp_le : 4 * Lx ^ b ≤ x ^ σ := by
      have hL : 4 * Lx ^ b = Real.exp (Real.log 4 + b * t) := by
        rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hlogpos]
        congr 2; rw [show Real.log Lx = t from rfl]; ring
      have hR : x ^ σ = Real.exp (σ * Lx) := by
        rw [Real.rpow_def_of_pos hx0]; congr 1; ring
      rw [hL, hR]
      exact Real.exp_le_exp.2 hkey
    linarith
  exact ⟨hlog_ge, hH_ge, hYcut_ge, hU_ge_sw⟩

private lemma variance_rhs_eq {A p σ Clen Clog x : ℝ} (hx : 1 < x) :
    let t := Real.log (Real.log x)
    let Lx := Real.log x
    let τlen : MonoTerm := ⟨Clen, 2 * p + 12, 0, 0, σ / 4, 0, 0⟩
    let τlog : MonoTerm := ⟨Clog, -9, 0, 0, 0, 0, 0⟩
    (x * Real.log x ^ (-A)) ^ 2 * ([τlen, τlog].map (fun τ => τ.eval t)).sum =
      x ^ 2 * (Clen * Lx ^ (2 * p + 12 - 2 * A) * x ^ (-(σ / 4)) +
        Clog * Lx ^ (-9 - 2 * A)) := by
  intro t Lx τlen τlog
  have hx0 : 0 < x := by linarith
  have hlogpos : 0 < Lx := Real.log_pos hx
  have hexpt : Real.exp t = Lx := Real.exp_log hlogpos
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    τlen, τlog, MonoTerm.eval, monomial]
  have hlogA : (Lx ^ (-A)) ^ 2 = Real.exp (-2 * A * t) := by
    rw [Real.rpow_def_of_pos hlogpos, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hLx_pow : ∀ r : ℝ, Lx ^ r = Real.exp (r * t) := fun r => by
    rw [Real.rpow_def_of_pos hlogpos]; congr 1; ring
  have hx_pow : x ^ (-(σ / 4)) = Real.exp (-(σ / 4) * Lx) := by
    rw [Real.rpow_def_of_pos hx0]; congr 1; ring
  rw [mul_pow, show Real.log x = Lx from rfl, hlogA, hLx_pow, hLx_pow, hx_pow, hexpt]
  calc x ^ 2 * Real.exp (-2 * A * t) *
        (Clen * Real.exp ((2 * p + 12) * t + 0 * t ^ 3 + 0 * Lx / t - σ / 4 * Lx -
            0 * Lx / t ^ 3 - 0 * t ^ 2) +
          Clog * Real.exp (-9 * t + 0 * t ^ 3 + 0 * Lx / t - 0 * Lx -
            0 * Lx / t ^ 3 - 0 * t ^ 2))
      = x ^ 2 * (Clen * (Real.exp (-2 * A * t) * Real.exp ((2 * p + 12) * t - σ / 4 * Lx)) +
          Clog * (Real.exp (-2 * A * t) * Real.exp (-9 * t))) := by ring_nf
    _ = x ^ 2 * (Clen * (Real.exp ((2 * p + 12 - 2 * A) * t) * Real.exp (-(σ / 4) * Lx)) +
          Clog * Real.exp ((-9 - 2 * A) * t)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 2
        · congr 2; ring
        · congr 2; ring
    _ = _ := by ring

private lemma variance_combine_five {A p b P₀ σ D2 K3 Clen Clog x U V Q H Lx : ℝ} {rB : ℕ}
    (hx : 1 < x) (hσ : 0 < σ) (hU0 : 0 < U) (hV0 : 0 < V) (hQ0 : 0 < Q)
    (hD2 : 0 < D2) (hK3 : 0 < K3) (hLx1 : 1 ≤ Lx) (hH : H = 3 * Lx)
    (hUV : U * V = x) (hQ_div_U : Q / U ≤ x ^ (-σ))
    (hp140 : 140 ≤ p) (hp2A : 2 * A ≤ p) (hp2rB : ((2 ^ rB : ℕ) : ℝ) ≤ p)
    (hP0 : P₀ = 2 * p + 20) (hb : b = 17 * p + 8840)
    (hK3_def : K3 = (3 : ℝ) ^ (2 ^ rB + 41))
    (hClen : Clen = (2160 * D2 + 270 + 2592) * K3)
    (hClog : Clog = (144 + 3456 * Real.pi) * K3) :
    (9 * Q * V * H ^ (2 ^ rB)) *
      (240 * V * U ^ 2 / Q * D2 * x ^ (-(σ / 4)) * H ^ 4 +
       30 * V * U * H ^ 8 +
       16 * V * U ^ 2 / Q * H ^ 41 * Lx ^ (3 * P₀ - 2 * b) +
       288 * V * U ^ 2 / Q * H ^ 11 * x ^ (-(σ / 2)) +
       384 * Real.pi * V * U ^ 2 / Q * H ^ 11 * Lx ^ (-P₀)) ≤
      x ^ 2 * (Clen * Lx ^ (2 * p + 12 - 2 * A) * x ^ (-(σ / 4)) +
        Clog * Lx ^ (-9 - 2 * A)) := by
  have hlogpos : 0 < Lx := by linarith
  have hx_dec1 : x ^ (-σ) ≤ x ^ (-(σ / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hx_dec2 : x ^ (-(σ / 2)) ≤ x ^ (-(σ / 4)) :=
    Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hH_pow_le : ∀ k : ℕ, k ≤ 41 →
      H ^ (2 ^ rB) * H ^ k ≤ K3 * Lx ^ ((2 ^ rB : ℝ) + (k : ℝ)) := by
    intro k hk
    have h1 : H ^ (2 ^ rB) * H ^ k = (3 : ℝ) ^ (2 ^ rB + k) * Lx ^ (2 ^ rB + k) := by
      rw [← pow_add, hH, mul_pow]
    rw [h1, ← Real.rpow_natCast Lx (2 ^ rB + k), hK3_def]
    push_cast
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_left hk _)) (by positivity)
  have hQne0 : Q ≠ 0 := hQ0.ne'
  have hUne0 : U ≠ 0 := hU0.ne'
  have h2rB_R : (2 : ℝ) ^ rB ≤ p := by exact_mod_cast hp2rB
  have ht1 : (9 * Q * V * H ^ (2 ^ rB)) * (240 * V * U ^ 2 / Q * D2 * x ^ (-(σ / 4)) * H ^ 4) ≤
      x ^ 2 * (2160 * D2 * K3 * Lx ^ (2 * p + 12 - 2 * A) * x ^ (-(σ / 4))) := by
    have heq : (9 * Q * V * H ^ (2 ^ rB)) * (240 * V * U ^ 2 / Q * D2 * x ^ (-(σ / 4)) * H ^ 4) =
        x ^ 2 * (2160 * D2 * (H ^ (2 ^ rB) * H ^ 4) * x ^ (-(σ / 4))) := by
      rw [← hUV]; field_simp; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg x)
    have hH4 := hH_pow_le 4 (by norm_num)
    have hpow : Lx ^ ((2 ^ rB : ℝ) + (4 : ℝ)) ≤ Lx ^ (2 * p + 12 - 2 * A) :=
      Real.rpow_le_rpow_of_exponent_le hLx1 (by linarith)
    calc 2160 * D2 * (H ^ (2 ^ rB) * H ^ 4) * x ^ (-(σ / 4))
        ≤ 2160 * D2 * (K3 * Lx ^ ((2 ^ rB : ℝ) + (4 : ℝ))) * x ^ (-(σ / 4)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH4 (by positivity)) (by positivity)
      _ ≤ 2160 * D2 * (K3 * Lx ^ (2 * p + 12 - 2 * A)) * x ^ (-(σ / 4)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hK3.le) (by positivity))
            (by positivity)
      _ = _ := by ring
  have ht2 : (9 * Q * V * H ^ (2 ^ rB)) * (30 * V * U * H ^ 8) ≤
      x ^ 2 * (270 * K3 * Lx ^ (2 * p + 12 - 2 * A) * x ^ (-(σ / 4))) := by
    have heq : (9 * Q * V * H ^ (2 ^ rB)) * (30 * V * U * H ^ 8) =
        x ^ 2 * (270 * (H ^ (2 ^ rB) * H ^ 8) * (Q / U)) := by
      rw [← hUV]; field_simp; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg x)
    have hH8 := hH_pow_le 8 (by norm_num)
    have hpow : Lx ^ ((2 ^ rB : ℝ) + (8 : ℝ)) ≤ Lx ^ (2 * p + 12 - 2 * A) :=
      Real.rpow_le_rpow_of_exponent_le hLx1 (by linarith)
    calc 270 * (H ^ (2 ^ rB) * H ^ 8) * (Q / U)
        ≤ 270 * (K3 * Lx ^ (2 * p + 12 - 2 * A)) * x ^ (-(σ / 4)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (le_trans hH8 (mul_le_mul_of_nonneg_left hpow hK3.le))
              (by norm_num))
            (le_trans hQ_div_U hx_dec1) (by positivity) (by positivity)
      _ = _ := by ring
  have ht3 : (9 * Q * V * H ^ (2 ^ rB)) * (16 * V * U ^ 2 / Q * H ^ 41 * Lx ^ (3 * P₀ - 2 * b)) ≤
      x ^ 2 * (144 * K3 * Lx ^ (-9 - 2 * A)) := by
    have heq : (9 * Q * V * H ^ (2 ^ rB)) * (16 * V * U ^ 2 / Q * H ^ 41 * Lx ^ (3 * P₀ - 2 * b)) =
        x ^ 2 * (144 * (H ^ (2 ^ rB) * H ^ 41) * Lx ^ (3 * P₀ - 2 * b)) := by
      rw [← hUV]; field_simp; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg x)
    have hH41 := hH_pow_le 41 le_rfl
    have hpow : Lx ^ ((2 ^ rB : ℝ) + (41 : ℝ)) * Lx ^ (3 * P₀ - 2 * b) ≤ Lx ^ (-9 - 2 * A) := by
      rw [← Real.rpow_add hlogpos]
      exact Real.rpow_le_rpow_of_exponent_le hLx1 (by linarith)
    calc 144 * (H ^ (2 ^ rB) * H ^ 41) * Lx ^ (3 * P₀ - 2 * b)
        ≤ 144 * (K3 * Lx ^ ((2 ^ rB : ℝ) + (41 : ℝ))) * Lx ^ (3 * P₀ - 2 * b) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH41 (by norm_num)) (by positivity)
      _ = 144 * K3 * (Lx ^ ((2 ^ rB : ℝ) + (41 : ℝ)) * Lx ^ (3 * P₀ - 2 * b)) := by ring
      _ ≤ 144 * K3 * Lx ^ (-9 - 2 * A) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have ht4 : (9 * Q * V * H ^ (2 ^ rB)) * (288 * V * U ^ 2 / Q * H ^ 11 * x ^ (-(σ / 2))) ≤
      x ^ 2 * (2592 * K3 * Lx ^ (2 * p + 12 - 2 * A) * x ^ (-(σ / 4))) := by
    have heq : (9 * Q * V * H ^ (2 ^ rB)) * (288 * V * U ^ 2 / Q * H ^ 11 * x ^ (-(σ / 2))) =
        x ^ 2 * (2592 * (H ^ (2 ^ rB) * H ^ 11) * x ^ (-(σ / 2))) := by
      rw [← hUV]; field_simp; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg x)
    have hH11 := hH_pow_le 11 (by norm_num)
    have hpow : Lx ^ ((2 ^ rB : ℝ) + (11 : ℝ)) ≤ Lx ^ (2 * p + 12 - 2 * A) :=
      Real.rpow_le_rpow_of_exponent_le hLx1 (by linarith)
    calc 2592 * (H ^ (2 ^ rB) * H ^ 11) * x ^ (-(σ / 2))
        ≤ 2592 * (K3 * Lx ^ (2 * p + 12 - 2 * A)) * x ^ (-(σ / 4)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (le_trans hH11 (mul_le_mul_of_nonneg_left hpow hK3.le))
              (by norm_num))
            hx_dec2 (by positivity) (by positivity)
      _ = _ := by ring
  have ht5 : (9 * Q * V * H ^ (2 ^ rB)) * (384 * Real.pi * V * U ^ 2 / Q * H ^ 11 * Lx ^ (-P₀)) ≤
      x ^ 2 * (3456 * Real.pi * K3 * Lx ^ (-9 - 2 * A)) := by
    have heq : (9 * Q * V * H ^ (2 ^ rB)) * (384 * Real.pi * V * U ^ 2 / Q * H ^ 11 * Lx ^ (-P₀)) =
        x ^ 2 * (3456 * Real.pi * (H ^ (2 ^ rB) * H ^ 11) * Lx ^ (-P₀)) := by
      rw [← hUV]; field_simp; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg x)
    have hH11 := hH_pow_le 11 (by norm_num)
    have hpow : Lx ^ ((2 ^ rB : ℝ) + (11 : ℝ)) * Lx ^ (-P₀) ≤ Lx ^ (-9 - 2 * A) := by
      rw [← Real.rpow_add hlogpos]
      exact Real.rpow_le_rpow_of_exponent_le hLx1 (by linarith)
    calc 3456 * Real.pi * (H ^ (2 ^ rB) * H ^ 11) * Lx ^ (-P₀)
        ≤ 3456 * Real.pi * (K3 * Lx ^ ((2 ^ rB : ℝ) + (11 : ℝ))) * Lx ^ (-P₀) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH11 (by positivity)) (by positivity)
      _ = 3456 * Real.pi * K3 * (Lx ^ ((2 ^ rB : ℝ) + (11 : ℝ)) * Lx ^ (-P₀)) := by ring
      _ ≤ 3456 * Real.pi * K3 * Lx ^ (-9 - 2 * A) := mul_le_mul_of_nonneg_left hpow (by positivity)
  rw [hClen, hClog]
  linarith

/-- **Step (3c), proved:** `VarianceMainPremise ψ` holds for every bump function `ψ`. -/
theorem varianceMain_of_bump {ψ : ℝ → ℝ} (hψ : Bump ψ) : VarianceMainPremise ψ := by
  intro σ κ c₀ A B hP
  obtain ⟨hσ, _, _, _, _, _, hA, hB⟩ := hP
  set jβ : ℝ := A + 20 + (2 : ℝ) ^ (5 * (2 * B + 4)) + 2 ^ (30 : ℝ) + (2 : ℝ) ^ (B + 2)
  set p : ℝ := 4 * (A + B * jβ + 25) + 40
  set b : ℝ := auxPrecision A B
  have hb_eq : b = 17 * p + 8840 := rfl
  obtain ⟨hp140, hp2A, hp2rB⟩ := two_pow_ceil_two_B_le_p A B hA hB
  set rB : ℕ := ⌈2 * B⌉₊
  set P₀ : ℝ := 2 * p + 20
  have hb_pos : 0 < b := by linarith
  have hP0_ge : 300 ≤ P₀ := by linarith
  set D2 : ℝ := WP57.divD 2 (1 / 2)
  have hD2 : 0 < D2 := by
    unfold D2 WP57.divD
    have hx1 : (2 : ℝ) ^ (-(1 / 2 : ℝ) / 2) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    exact Real.rpow_pos_of_pos (by linarith) _
  set K3 : ℝ := (3 : ℝ) ^ (2 ^ rB + 41)
  have hK3 : 0 < K3 := by positivity
  set Clen : ℝ := (2160 * D2 + 270 + 2592) * K3
  set Clog : ℝ := (144 + 3456 * Real.pi) * K3
  have hClen : 0 < Clen := by positivity
  have hClog : 0 < Clog := by positivity
  set τlen : MonoTerm := ⟨Clen, 2 * p + 12, 0, 0, σ / 4, 0, 0⟩
  set τlog : MonoTerm := ⟨Clog, -9, 0, 0, 0, 0, 0⟩
  have hτlen_v : τlen.Valid := by
    refine ⟨hClen, le_rfl, le_rfl, ?_, le_rfl, le_rfl, Or.inl ?_⟩ <;> simp only [τlen] <;> linarith
  have hτlog_v : τlog.Valid :=
    ⟨hClog, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, Or.inr (Or.inr (Or.inr ⟨by norm_num, rfl, rfl⟩))⟩
  set tb : ℝ := max 10 (max (4 / σ) (2 * (b + 2) / σ))
  refine ⟨[τlen, τlog], tb, fun τ hτ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · exact hτlen_v
    · exact hτlog_v, ?_⟩
  intro N x U V Q S R α β γ₁ γ₂ γ₃ hRng ht hx hSeq
  set t := Real.log (Real.log x)
  have hRHS_nonneg : 0 ≤ (x * Real.log x ^ (-A)) ^ 2 * (τlen.eval t + τlog.eval t) :=
    mul_nonneg (sq_nonneg _)
      (add_nonneg (mul_pos hClen (Real.exp_pos _)).le (mul_pos hClog (Real.exp_pos _)).le)
  -- Degenerate empty-box or zero-`α` cases.
  by_cases hQne : (dyadic Q).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hQne
    simpa [outerMoment, hQne] using hRHS_nonneg
  by_cases hVne : (dyadic V).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hVne
    simpa [outerMoment, betaMoment, hVne] using hRHS_nonneg
  by_cases hUne : (dyadic U).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hUne
    simpa [S3zero, Mgram, hUne] using hRHS_nonneg
  by_cases hSne : (dyadic S).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    simpa [S3zero, Mgram, innerPairs, hSne] using hRHS_nonneg
  by_cases hRne : (dyadic R).Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hRne
    simpa [S3zero, Mgram, innerPairs, hRne] using hRHS_nonneg
  by_cases hαne : ∃ n ∈ dyadic U, α n ≠ 0
  swap
  · push Not at hαne
    have hS3z : S3zero ψ N U V Q S R α γ₂ γ₃ = 0 := by
      unfold S3zero
      refine Finset.sum_eq_zero fun q _ => mul_eq_zero_of_right _ ?_
      refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ =>
        Finset.sum_eq_zero fun n₁ hn₁ => Finset.sum_eq_zero fun n₂ _ => ?_
      rw [hαne n₁ hn₁]; ring
    have hMgz : Mgram ψ N U V Q S R α γ₂ γ₃ = 0 := by
      unfold Mgram
      refine Finset.sum_eq_zero fun q _ => mul_eq_zero_of_right _ ?_
      refine Finset.sum_eq_zero fun k₁ _ => Finset.sum_eq_zero fun k₂ _ =>
        Finset.sum_eq_zero fun n₁ hn₁ => Finset.sum_eq_zero fun n₂ _ => ?_
      rw [hαne n₁ hn₁]; ring
    simpa [hS3z, hMgz] using hRHS_nonneg
  -- Non-degenerate case: all boxes nonempty and `α` has a nonzero entry (giving `AuxBound`).
  have hQ : 1 / 2 < Q := half_lt_of_dyadic_nonempty' hQne
  have hV : 1 / 2 < V := half_lt_of_dyadic_nonempty' hVne
  have hU : 1 / 2 < U := half_lt_of_dyadic_nonempty' hUne
  have hS : 1 / 2 < S := half_lt_of_dyadic_nonempty' hSne
  have hR' : 1 / 2 < R := half_lt_of_dyadic_nonempty' hRne
  obtain ⟨hU_lt, _, _, _, hV_lt⟩ := ranges_bounds' hRng hσ hx hU hS hR'
  have hx0 : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos hx
  obtain ⟨hlog_ge, hH_ge, hYcut_ge, hU_ge_sw⟩ :=
    variance_threshold_aux hσ hb_pos hx hQ hRng.a1 ht
  set Lx := Real.log x
  set H := 3 * Lx
  have hLx1 : 1 ≤ Lx := by linarith
  have hAuxU : ∀ j h k : ℕ, 0 < j → 0 < k → h.Coprime j →
      |apDisc (dyadic U) α j h k| ≤ 2 * U * tau k * Lx ^ (-b) := by
    obtain ⟨A₀, B₀, hA₀, hB₀, hsupp⟩ := hSeq.α_interval
    obtain ⟨n₀, _, hn₀⟩ := hαne
    have hAux := (hsupp n₀ hn₀).2.2
    intro j h k hj hk hcop
    have h1 := hAux j h k hj hk hcop trivial
    have h2 := abs_apDisc_dyadic_sub_Ico hSeq.α_bound hA₀ hB₀
      (fun n hn => ⟨(hsupp n hn).1, (hsupp n hn).2.1⟩) (h := h) (k := k) hj
    have h3 : (2 : ℝ) ≤ U * tau k * Lx ^ (-b) := by
      have hτ1 : 1 ≤ tau k := one_le_tau hk
      have hneg : Lx ^ (-b) = (Lx ^ b)⁻¹ := Real.rpow_neg hlogpos.le b
      have hLb : 0 < Lx ^ b := Real.rpow_pos_of_pos hlogpos b
      have h2U : 2 ≤ U * Lx ^ (-b) := by
        rw [hneg, ← div_eq_mul_inv, le_div_iff₀ hLb]; linarith
      calc (2 : ℝ) ≤ U * Lx ^ (-b) := h2U
        _ = U * Lx ^ (-b) * 1 := (mul_one _).symm
        _ ≤ U * Lx ^ (-b) * tau k := mul_le_mul_of_nonneg_left hτ1 (by positivity)
        _ = U * tau k * Lx ^ (-b) := by ring
    have htri : |apDisc (dyadic U) α j h k| ≤
        |apDisc (Ico A₀ B₀) α j h k| +
        |apDisc (dyadic U) α j h k - apDisc (Ico A₀ B₀) α j h k| := by
      have := abs_add_le (apDisc (Ico A₀ B₀) α j h k)
        (apDisc (dyadic U) α j h k - apDisc (Ico A₀ B₀) α j h k)
      simpa using this
    linarith
  set Kcut : ℕ := ⌊x ^ (σ / 2)⌋₊
  have hKcut_ge2 : 2 ≤ Kcut := Nat.le_floor hYcut_ge
  have hKcut1 : 1 ≤ Kcut := by omega
  have hKcut_lo : x ^ (σ / 2) / 2 ≤ (Kcut : ℝ) := by
    have h1 : x ^ (σ / 2) < (Kcut : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ (Kcut : ℝ) := by exact_mod_cast hKcut_ge2
    linarith
  have hKcut_hi : (Kcut : ℝ) ≤ x ^ (σ / 2) := Nat.floor_le (by positivity)
  set F₀ : ℕ := ⌊Lx ^ P₀⌋₊
  have hLP0_ge2 : 2 ≤ Lx ^ P₀ := by
    calc (2 : ℝ) ≤ Lx ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
      _ ≤ Lx ^ P₀ := Real.rpow_le_rpow_of_exponent_le hLx1 (by linarith)
  have hF0_ge2 : 2 ≤ F₀ := Nat.le_floor hLP0_ge2
  have hF0_1 : 1 ≤ F₀ := by omega
  have hF0_lo : Lx ^ P₀ / 2 ≤ (F₀ : ℝ) := by
    have h1 : Lx ^ P₀ < (F₀ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (2 : ℝ) ≤ (F₀ : ℝ) := by exact_mod_cast hF0_ge2
    linarith
  have hF0_hi : (F₀ : ℝ) ≤ Lx ^ P₀ := Nat.floor_le (by positivity)
  set Nsr : ℕ := ⌊4 * S * R⌋₊
  set M : ℕ := ⌊5 * Q / 2⌋₊ * Kcut
  have hx2 : 2 ≤ x := by
    have := Real.add_one_le_exp (Real.log x)
    rw [Real.exp_log hx0] at this; linarith
  have hNsr_le : (Nsr : ℝ) ≤ 16 * x ^ 2 := by
    have h1 : (Nsr : ℝ) ≤ 4 * S * R := Nat.floor_le (by positivity)
    have ha2 : U ^ 2 * S * R ^ 2 < x := lt_trans hRng.a2
      (lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt hx (show 1 - 8 * σ < (1 : ℝ) by linarith))
        (by rw [Real.rpow_one]))
    have hU2R : (1 / 8 : ℝ) < U ^ 2 * R := by
      have : (1 / 4 : ℝ) < U ^ 2 := by nlinarith
      nlinarith
    have hSR_lt : S * R < 8 * x := by nlinarith
    nlinarith
  have hM_le_U : (M : ℝ) ≤ 3 * U * x ^ (-(σ / 2)) := by
    have hq_fl : (⌊5 * Q / 2⌋₊ : ℝ) ≤ 5 * Q / 2 := Nat.floor_le (by linarith)
    have h1 : (M : ℝ) ≤ (5 * Q / 2) * x ^ (σ / 2) := by
      push_cast [M]
      exact mul_le_mul hq_fl hKcut_hi (Nat.cast_nonneg _) (by linarith)
    have hexp : x ^ (-σ) * x ^ (σ / 2) = x ^ (-(σ / 2)) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    calc (M : ℝ) ≤ (5 * Q / 2) * x ^ (σ / 2) := h1
      _ ≤ (5 / 2) * (U * x ^ (-σ)) * x ^ (σ / 2) := by
          have : 0 ≤ x ^ (σ / 2) := by positivity
          nlinarith [hRng.a1]
      _ = (5 / 2) * U * (x ^ (-σ) * x ^ (σ / 2)) := by ring
      _ = (5 / 2) * U * x ^ (-(σ / 2)) := by rw [hexp]
      _ ≤ 3 * U * x ^ (-(σ / 2)) := by
          have : 0 ≤ U * x ^ (-(σ / 2)) := by positivity
          nlinarith
  have hM_le_16x2 : (M : ℝ) ≤ 16 * x ^ 2 := by
    have hneg : x ^ (-(σ / 2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)
    have hx12 : x ^ (1 / 2 : ℝ) ≤ x := by
      calc x ^ (1 / 2 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num)
        _ = x := Real.rpow_one x
    calc (M : ℝ) ≤ 3 * U * x ^ (-(σ / 2)) := hM_le_U
      _ ≤ 3 * U * 1 := mul_le_mul_of_nonneg_left hneg (by linarith)
      _ ≤ 3 * (3 * x ^ (1 / 2 : ℝ)) := by linarith
      _ ≤ 9 * x := by linarith
      _ ≤ 16 * x ^ 2 := by nlinarith
  have hHsr_le : 1 + Real.log (max 1 (Nsr : ℝ)) ≤ H := by
    have hmax : max (1 : ℝ) (Nsr : ℝ) ≤ 16 * x ^ 2 := max_le (by nlinarith) hNsr_le
    linarith [Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax]
  have hHM_le : 1 + Real.log (max 1 (M : ℝ)) ≤ H := by
    have hmax : max (1 : ℝ) (M : ℝ) ≤ 16 * x ^ 2 := max_le (by nlinarith) hM_le_16x2
    linarith [Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax]
  have houter : outerMoment Q V B ≤ 9 * Q * V * H ^ (2 ^ rB) := by
    unfold outerMoment betaMoment
    set NV : ℕ := ⌈2 * V⌉₊
    have hV1 : 1 ≤ V := by
      have hx9 : 9 ≤ x := by
        have := Real.add_one_le_exp (Real.log x)
        rw [Real.exp_log hx0] at this; linarith
      have hU_le_x : U ≤ x := by
        have hsq : (3 * x ^ (1 / 2 : ℝ)) ^ 2 = 9 * x := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hx0.le]
          norm_num
        have h3 : 3 * x ^ (1 / 2 : ℝ) ≤ x := by nlinarith
        linarith
      nlinarith [hRng.hx]
    have hNV_le : (NV : ℝ) ≤ 3 * V := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 2 * V by linarith)).le; linarith
    have hNV_16x2 : (NV : ℝ) ≤ 16 * x ^ 2 := by nlinarith
    have hHNV : 1 + Real.log (max 1 (NV : ℝ)) ≤ H := by
      have hmax : max (1 : ℝ) (NV : ℝ) ≤ 16 * x ^ 2 := max_le (by nlinarith) hNV_16x2
      linarith [Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax]
    have hbeta : ∑ m ∈ dyadic V, tau m ^ (2 * B) ≤ 3 * V * H ^ (2 ^ rB) := by
      have hsub : dyadic V ⊆ Icc 1 NV := by
        intro m hm
        have hmb := mem_dyadic_bounds hm
        exact mem_Icc.2 ⟨by exact_mod_cast lt_of_lt_of_le hmb.1 hmb.2.1, (mem_Ico.1 hm).2.le⟩
      calc ∑ m ∈ dyadic V, tau m ^ (2 * B)
          ≤ ∑ m ∈ dyadic V, tau m ^ rB := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hmb := mem_dyadic_bounds hm
            have hmpos : 0 < m := by exact_mod_cast lt_of_lt_of_le hmb.1 hmb.2.1
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le (one_le_tau hmpos) (Nat.le_ceil _)
        _ ≤ ∑ m ∈ Icc 1 NV, tau m ^ rB :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => pow_nonneg (tau_nonneg _) _
        _ ≤ (NV : ℝ) * (1 + Real.log (max 1 (NV : ℝ))) ^ (2 ^ rB) := sum_tau_pow_le rB NV
        _ ≤ (3 * V) * H ^ (2 ^ rB) :=
            mul_le_mul hNV_le
              (pow_le_pow_left₀ (by
                have := Real.log_nonneg (le_max_left (1 : ℝ) (NV : ℝ)); linarith) hHNV _)
              (pow_nonneg (by
                have := Real.log_nonneg (le_max_left (1 : ℝ) (NV : ℝ)); linarith) _)
              (by linarith)
    calc ((dyadic Q).card : ℝ) * ∑ m ∈ dyadic V, tau m ^ (2 * B)
        ≤ (3 * Q) * (3 * V * H ^ (2 ^ rB)) :=
          mul_le_mul (card_dyadic_le' hQ) hbeta
            (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (tau_nonneg _) _) (by linarith)
      _ = 9 * Q * V * H ^ (2 ^ rB) := by ring
  have hclean_m :
      ∑ m ∈ Icc 1 Nsr, (tau m ^ 3 / (m : ℝ)) * ∑ g ∈ Icc 1 M, apVar U α g m ≤
        4 * U ^ 2 * H ^ 40 * Lx ^ (3 * P₀ - 2 * b) +
        (72 * U ^ 2 * x ^ (-(σ / 2)) + 96 * Real.pi * U ^ 2 * Lx ^ (-P₀)) * H ^ 10 := by
    have hEsw0 : 0 ≤ Lx ^ (-b) := Real.rpow_nonneg hlogpos.le _
    have hterm_m : ∀ m ∈ Icc 1 Nsr,
        ∑ g ∈ Icc 1 M, apVar U α g m ≤
          4 * U ^ 2 * tau m ^ 2 * H ^ 8 * Lx ^ (3 * P₀ - 2 * b) +
          (72 * U ^ 2 * x ^ (-(σ / 2)) + 96 * Real.pi * U ^ 2 * Lx ^ (-P₀)) * H ^ 2 := by
      intro m hm
      have hmpos : 0 < m := (mem_Icc.1 hm).1
      have h1 := sum_apVar_le (M := M) hU hEsw0 hSeq.α_bound hAuxU hF0_1 hmpos
      have hHM0 : 0 ≤ 1 + Real.log (max 1 (M : ℝ)) := by
        have := Real.log_nonneg (le_max_left (1 : ℝ) (M : ℝ)); linarith
      have hF3 : (F₀ : ℝ) ^ 3 * (Lx ^ (-b)) ^ 2 ≤ Lx ^ (3 * P₀ - 2 * b) := by
        have hF3' : (F₀ : ℝ) ^ 3 ≤ Lx ^ (3 * P₀) := by
          calc (F₀ : ℝ) ^ 3 ≤ (Lx ^ P₀) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hF0_hi 3
            _ = Lx ^ (3 * P₀) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hlogpos.le]; congr 1; ring
        have hE2 : (Lx ^ (-b)) ^ 2 = Lx ^ (-2 * b) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlogpos.le]; congr 1; ring
        rw [hE2]
        calc (F₀ : ℝ) ^ 3 * Lx ^ (-2 * b)
            ≤ Lx ^ (3 * P₀) * Lx ^ (-2 * b) :=
              mul_le_mul_of_nonneg_right hF3' (Real.rpow_nonneg hlogpos.le _)
          _ = Lx ^ (3 * P₀ - 2 * b) := by rw [← Real.rpow_add hlogpos]; congr 1; ring
      have hFinv : 48 * Real.pi * U ^ 2 / (F₀ : ℝ) ≤ 96 * Real.pi * U ^ 2 * Lx ^ (-P₀) := by
        have hF0pos : (0 : ℝ) < (F₀ : ℝ) := by exact_mod_cast hF0_1
        have hinv : (1 : ℝ) / (F₀ : ℝ) ≤ 2 * Lx ^ (-P₀) := by
          rw [Real.rpow_neg hlogpos.le, ← div_eq_mul_inv, div_le_div_iff₀ hF0pos
            (Real.rpow_pos_of_pos hlogpos P₀)]
          linarith
        calc 48 * Real.pi * U ^ 2 / (F₀ : ℝ)
            = 48 * Real.pi * U ^ 2 * (1 / (F₀ : ℝ)) := by ring
          _ ≤ 48 * Real.pi * U ^ 2 * (2 * Lx ^ (-P₀)) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = 96 * Real.pi * U ^ 2 * Lx ^ (-P₀) := by ring
      have hMU : 24 * (M : ℝ) * U ≤ 72 * U ^ 2 * x ^ (-(σ / 2)) := by
        calc 24 * (M : ℝ) * U ≤ 24 * (3 * U * x ^ (-(σ / 2))) * U :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM_le_U (by norm_num)) (by linarith)
          _ = 72 * U ^ 2 * x ^ (-(σ / 2)) := by ring
      refine le_trans h1 (add_le_add ?_ ?_)
      · calc 4 * U ^ 2 * tau m ^ 2 * (1 + Real.log (max 1 (M : ℝ))) ^ 8 * (F₀ : ℝ) ^ 3 *
              (Lx ^ (-b)) ^ 2
            = (4 * U ^ 2 * tau m ^ 2) * (1 + Real.log (max 1 (M : ℝ))) ^ 8 *
                ((F₀ : ℝ) ^ 3 * (Lx ^ (-b)) ^ 2) := by ring
          _ ≤ (4 * U ^ 2 * tau m ^ 2) * H ^ 8 * Lx ^ (3 * P₀ - 2 * b) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHM0 hHM_le 8)
                  (mul_nonneg (by positivity) (sq_nonneg _)))
                hF3 (by positivity) (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by positivity))
          _ = 4 * U ^ 2 * tau m ^ 2 * H ^ 8 * Lx ^ (3 * P₀ - 2 * b) := by ring
      · exact mul_le_mul (add_le_add hMU hFinv) (pow_le_pow_left₀ hHM0 hHM_le 2)
          (sq_nonneg _) (by positivity)
    have hHsr0 : 0 ≤ 1 + Real.log (max 1 (Nsr : ℝ)) := by
      have := Real.log_nonneg (le_max_left (1 : ℝ) (Nsr : ℝ)); linarith
    have hm5 : ∑ m ∈ Icc 1 Nsr, tau m ^ 5 / (m : ℝ) ≤ H ^ 32 := by
      have h1 := sum_tau_pow_div_le 5 Nsr; norm_num at h1
      exact le_trans h1 (pow_le_pow_left₀ hHsr0 hHsr_le 32)
    have hm3 : ∑ m ∈ Icc 1 Nsr, tau m ^ 3 / (m : ℝ) ≤ H ^ 8 := by
      have h1 := sum_tau_pow_div_le 3 Nsr; norm_num at h1
      exact le_trans h1 (pow_le_pow_left₀ hHsr0 hHsr_le 8)
    have hrew : ∀ m : ℕ,
        (tau m ^ 3 / (m : ℝ)) *
          (4 * U ^ 2 * tau m ^ 2 * H ^ 8 * Lx ^ (3 * P₀ - 2 * b) +
            (72 * U ^ 2 * x ^ (-(σ / 2)) + 96 * Real.pi * U ^ 2 * Lx ^ (-P₀)) * H ^ 2) =
        (4 * U ^ 2 * H ^ 8 * Lx ^ (3 * P₀ - 2 * b)) * (tau m ^ 5 / (m : ℝ)) +
          ((72 * U ^ 2 * x ^ (-(σ / 2)) + 96 * Real.pi * U ^ 2 * Lx ^ (-P₀)) * H ^ 2) *
            (tau m ^ 3 / (m : ℝ)) := fun m => by ring
    calc ∑ m ∈ Icc 1 Nsr, (tau m ^ 3 / (m : ℝ)) * ∑ g ∈ Icc 1 M, apVar U α g m
        ≤ ∑ m ∈ Icc 1 Nsr, (tau m ^ 3 / (m : ℝ)) *
            (4 * U ^ 2 * tau m ^ 2 * H ^ 8 * Lx ^ (3 * P₀ - 2 * b) +
              (72 * U ^ 2 * x ^ (-(σ / 2)) + 96 * Real.pi * U ^ 2 * Lx ^ (-P₀)) * H ^ 2) :=
          Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hterm_m m hm)
            (div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _))
      _ = (4 * U ^ 2 * H ^ 8 * Lx ^ (3 * P₀ - 2 * b)) * (∑ m ∈ Icc 1 Nsr, tau m ^ 5 / (m : ℝ)) +
          ((72 * U ^ 2 * x ^ (-(σ / 2)) + 96 * Real.pi * U ^ 2 * Lx ^ (-P₀)) * H ^ 2) *
            (∑ m ∈ Icc 1 Nsr, tau m ^ 3 / (m : ℝ)) := by
          simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (4 * U ^ 2 * H ^ 8 * Lx ^ (3 * P₀ - 2 * b)) * H ^ 32 +
          ((72 * U ^ 2 * x ^ (-(σ / 2)) + 96 * Real.pi * U ^ 2 * Lx ^ (-P₀)) * H ^ 2) * H ^ 8 :=
          add_le_add (mul_le_mul_of_nonneg_left hm5 (by positivity))
            (mul_le_mul_of_nonneg_left hm3 (by positivity))
      _ = 4 * U ^ 2 * H ^ 40 * Lx ^ (3 * P₀ - 2 * b) +
          (72 * U ^ 2 * x ^ (-(σ / 2)) + 96 * Real.pi * U ^ 2 * Lx ^ (-P₀)) * H ^ 10 := by ring
  have hS3_err := S3zero_sub_Mgram_split_bound hψ (N := N) hU hV hQ hS hR'
    hSeq.α_bound hSeq.γ₂_bound hSeq.γ₃_bound hKcut1
  have hKcut_inv : (Kcut : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * x ^ (-(σ / 4)) := by
    have h1 : (Kcut : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (x ^ (σ / 2) / 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hKcut_lo (by norm_num)
    have h2 : (x ^ (σ / 2) / 2) ^ (-(1 / 2 : ℝ)) =
        (2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(σ / 4)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hx0.le, Real.inv_rpow (by norm_num),
        Real.rpow_neg (by norm_num), inv_inv, mul_comm]
      congr 2; ring
    have h2le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    calc (Kcut : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * x ^ (-(σ / 4)) := by linarith
      _ ≤ 2 * x ^ (-(σ / 4)) := mul_le_mul_of_nonneg_right h2le (by positivity)
  have hHsr0 : 0 ≤ 1 + Real.log (max 1 (Nsr : ℝ)) := by
    have := Real.log_nonneg (le_max_left (1 : ℝ) (Nsr : ℝ)); linarith
  have htotal_err : |S3zero ψ N U V Q S R α γ₂ γ₃ - Mgram ψ N U V Q S R α γ₂ γ₃| ≤
      240 * V * U ^ 2 / Q * D2 * x ^ (-(σ / 4)) * H ^ 4 +
      30 * V * U * H ^ 8 +
      16 * V * U ^ 2 / Q * H ^ 41 * Lx ^ (3 * P₀ - 2 * b) +
      288 * V * U ^ 2 / Q * H ^ 11 * x ^ (-(σ / 2)) +
      384 * Real.pi * V * U ^ 2 / Q * H ^ 11 * Lx ^ (-P₀) := by
    have h1 : 120 * V * U ^ 2 / Q * D2 * (Kcut : ℝ) ^ (-(1 / 2 : ℝ)) *
          (1 + Real.log (max 1 (Nsr : ℝ))) ^ 4 ≤
        240 * V * U ^ 2 / Q * D2 * x ^ (-(σ / 4)) * H ^ 4 := by
      calc _ ≤ 120 * V * U ^ 2 / Q * D2 * (2 * x ^ (-(σ / 4))) * H ^ 4 :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hKcut_inv (by positivity))
              (pow_le_pow_left₀ hHsr0 hHsr_le 4) (pow_nonneg hHsr0 4) (by positivity)
        _ = _ := by ring
    have h2 : 30 * V * U * (1 + Real.log (max 1 (Nsr : ℝ))) ^ 8 ≤ 30 * V * U * H ^ 8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHsr0 hHsr_le 8) (by positivity)
    have h3 : (4 * V / Q) * (1 + Real.log (max 1 (Nsr : ℝ))) *
          (∑ m ∈ Icc 1 Nsr, (tau m ^ 3 / (m : ℝ)) * ∑ g ∈ Icc 1 M, apVar U α g m) ≤
        16 * V * U ^ 2 / Q * H ^ 41 * Lx ^ (3 * P₀ - 2 * b) +
        288 * V * U ^ 2 / Q * H ^ 11 * x ^ (-(σ / 2)) +
        384 * Real.pi * V * U ^ 2 / Q * H ^ 11 * Lx ^ (-P₀) := by
      calc _ ≤ (4 * V / Q) * H *
              (4 * U ^ 2 * H ^ 40 * Lx ^ (3 * P₀ - 2 * b) +
                (72 * U ^ 2 * x ^ (-(σ / 2)) + 96 * Real.pi * U ^ 2 * Lx ^ (-P₀)) * H ^ 10) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hHsr_le (by positivity)) hclean_m
              (Finset.sum_nonneg fun m _ => mul_nonneg (div_nonneg (pow_nonneg (tau_nonneg _) _)
                (Nat.cast_nonneg _)) (Finset.sum_nonneg fun g _ => apVar_nonneg _ _ _ _))
              (by positivity)
        _ = _ := by ring
    linarith
  have hQ_div_U : Q / U ≤ x ^ (-σ) := by
    rw [div_le_iff₀ (by linarith)]; linarith [hRng.a1]
  rw [variance_rhs_eq (A := A) (p := p) (σ := σ) (Clen := Clen) (Clog := Clog) hx]
  refine le_trans (mul_le_mul houter htotal_err (abs_nonneg _) (by positivity)) ?_
  exact variance_combine_five hx hσ (by linarith) (by linarith) (by linarith)
    hD2 hK3 hLx1 rfl hRng.hx.symm hQ_div_U hp140 hp2A hp2rB rfl hb_eq rfl rfl rfl

end GoldbachBelowTwo.Distribution.R2

