import GoldbachBelowTwo.Sieve.Linear.LinearSieveBJS.Theorem6
import GoldbachBelowTwo.Sieve.Linear.BuchstabSeries.AdjointEvaluation

/-!
# Main terms of the Rosser–Iwaniec linear sieve, bounded by `F` and `f`

For a finite set `P` of primes `< z`, a density `0 ≤ g ≤ 1` on `P` satisfying the all-levels
Mertens condition `V(w)/V(z₁) ≤ (1+ε) log z₁ / log w` (`AllLevelsMertensCond g P (1+ε)`,
`0 < ε ≤ 1/1000`) and `s = log D / log z`:

* `WPlus_le_main`:  `∑_{T ⊆ P, T ∈ D⁺(D)} (-1)^{|T|} g(T) ≤ V(P) (F(s) + 25000 ε)` (`z ≤ D`);
* `WMinus_ge_main`: `∑_{T ⊆ P, T ∈ D⁻(D)} (-1)^{|T|} g(T) ≥ V(P) (f(s) − 25000 ε)` (`z² ≤ D`).

These are the main-term halves of Bordignon–Johnston–Starichkova (arXiv:2207.09452v6)
Theorem 6, assembled from k2's ported `ri_main_term_upper_eq/lower_eq`,
`T_sum_le_fHat_add_E_bjs_of_lower_bound` (BJS Lemma 11), `E_bjs_le_tauBJS`, and the Buchstab
series identities `buchstabSeriesPremise_proved` (`F = 1 + ∑ f̂_{2k+1}`, `f = 1 − ∑ f̂_{2k+2}`).
The Lyapunov constants are bounded explicitly: `C₁(ε), C₂(ε) ≤ 25000` for `ε ≤ 1/1000`
(`C1_bjs_le`, `C2_bjs_le`), via `τ'_n ≤ 1000 (49/50)^n`.
-/

open Finset

namespace GoldbachBelowTwo.Sieve.Linear

open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.External

noncomputable section

/-- `h_bjs ≤ e^{-2}`. -/
theorem h_bjs_le_exp_neg_two (s : ℝ) : h_bjs s ≤ Real.exp (-2) := by
  rcases le_total s 2 with hs | hs
  · rw [h_bjs_of_le_two hs]
  · rw [← h_bjs_of_le_two (le_refl (2 : ℝ))]
    exact h_bjs_antitone hs

theorem exp_two_mul_h_bjs_le_one (s : ℝ) : Real.exp 2 * h_bjs s ≤ 1 := by
  have h := h_bjs_le_exp_neg_two s
  have h2 : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
  calc Real.exp 2 * h_bjs s ≤ Real.exp 2 * Real.exp (-2) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos 2).le
    _ = 1 := h2

/-- `τ'_n(ε) ≤ 1000 (49/50)^n` for `0 ≤ ε ≤ 1/1000`. -/
theorem tauPrimeBJS_le_geom {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 1000) :
    ∀ n : ℕ, tauPrimeBJS constDecaySeq ε n ≤ 1000 * (49 / 50 : ℝ) ^ n
  | 0 => by simp [tauPrimeBJS_zero]
  | 1 => by rw [tauPrimeBJS_one]; norm_num
  | n + 2 => by
    have ih := tauPrimeBJS_le_geom hε0 hε (n + 1)
    have hnn := tauPrimeBJS_nonneg hε0 (c_seq := constDecaySeq)
      (fun m _ => by unfold constDecaySeq; norm_num) (n + 1)
    rw [tauPrimeBJS]
    simp only [constDecaySeq]
    set X : ℝ := (49 / 50 : ℝ) ^ n with hX
    have hX0 : 0 ≤ X := by positivity
    have hc1 : (9607 / 10000 : ℝ) ^ n ≤ X :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have hc2 : (9607 / 10000 : ℝ) ^ (n + 1) ≤ X := by
      rw [pow_succ]
      have : (9607 / 10000 : ℝ) ^ n * (9607 / 10000) ≤ (9607 / 10000 : ℝ) ^ n :=
        mul_le_of_le_one_right (by positivity) (by norm_num)
      linarith
    have hg := gammaBJS_two
    have hg2 : gammaBJS 2 < 12214028 / 10000000 := by rw [hg]; exact exp_one_fifth_lt
    have hk : kappa2 = 9607 / 10000 := rfl
    have hr0 : 0 ≤ kappa2 + (gammaBJS 2 + kappa2) * ε := by
      rw [hk]; have := Real.exp_pos (1 / 5 : ℝ); rw [← hg] at this; positivity
    have hr1 : kappa2 + (gammaBJS 2 + kappa2) * ε ≤ 963 / 1000 := by
      rw [hk]; nlinarith
    have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hpow1 : (49 / 50 : ℝ) ^ (n + 1) = 49 / 50 * X := by rw [pow_succ]; ring
    have hpow2 : (49 / 50 : ℝ) ^ (n + 2) = (49 / 50) ^ 2 * X := by rw [pow_add]; ring
    rw [hpow1] at ih
    rw [hpow2]
    have h1 : tauPrimeBJS constDecaySeq ε (n + 1) * (kappa2 + (gammaBJS 2 + kappa2) * ε) ≤
        1000 * (49 / 50 * X) * (963 / 1000) :=
      mul_le_mul ih hr1 hr0 (by positivity)
    have h2 : 8 * Real.exp 1 / 3 * (9607 / 10000 : ℝ) ^ n ≤ 8 * 2.7182818286 / 3 * X := by
      have := Real.exp_pos 1
      have : 8 * Real.exp 1 / 3 ≤ 8 * 2.7182818286 / 3 := by linarith
      calc 8 * Real.exp 1 / 3 * (9607 / 10000 : ℝ) ^ n ≤ 8 * 2.7182818286 / 3 * (9607 / 10000 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right this (by positivity)
        _ ≤ 8 * 2.7182818286 / 3 * X := mul_le_mul_of_nonneg_left hc1 (by norm_num)
    have h3 : 2 * (2 + ε) * (9607 / 10000 : ℝ) ^ (n + 1) ≤ 2 * (2 + 1 / 1000) * X := by
      calc 2 * (2 + ε) * (9607 / 10000 : ℝ) ^ (n + 1) ≤ 2 * (2 + 1 / 1000) * (9607 / 10000 : ℝ) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 2 * (2 + 1 / 1000) * X := mul_le_mul_of_nonneg_left hc2 (by norm_num)
    nlinarith

theorem tauBJS_le_geom {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) (n : ℕ) :
    tauBJS constDecaySeq ε n ≤ 1000 * (49 / 50 : ℝ) ^ n :=
  (tauBJS_le_tauPrimeBJS hε0 (by linarith) (fun m _ => by unfold constDecaySeq; norm_num) n).trans
    (tauPrimeBJS_le_geom hε0.le hε n)

theorem C1_bjs_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) :
    C1_bjs constDecaySeq ε ≤ 25000 := by
  have hq : (0 : ℝ) ≤ (49 / 50) ^ 2 := by positivity
  have hq1 : ((49 : ℝ) / 50) ^ 2 < 1 := by norm_num
  have hgeom : Summable (fun k : ℕ => 1000 * (49 / 50 : ℝ) * ((49 / 50 : ℝ) ^ 2) ^ k) :=
    (summable_geometric_of_lt_one hq hq1).mul_left _
  have hle : ∀ k : ℕ, tauBJS constDecaySeq ε (2 * k + 1) ≤
      1000 * (49 / 50 : ℝ) * ((49 / 50 : ℝ) ^ 2) ^ k := fun k => by
    have := tauBJS_le_geom hε0 hε (2 * k + 1)
    rw [pow_succ, pow_mul] at this; linarith
  unfold C1_bjs
  calc ∑' k : ℕ, tauBJS constDecaySeq ε (2 * k + 1)
      ≤ ∑' k : ℕ, 1000 * (49 / 50 : ℝ) * ((49 / 50 : ℝ) ^ 2) ^ k :=
        (tauBJS_odd_summable hε0 (by linarith) validDecaySeq_const).tsum_le_tsum hle hgeom
    _ = 1000 * (49 / 50 : ℝ) * (1 - (49 / 50 : ℝ) ^ 2)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq1]
    _ ≤ 25000 := by norm_num

theorem C2_bjs_le {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) :
    C2_bjs constDecaySeq ε ≤ 25000 := by
  have hq : (0 : ℝ) ≤ (49 / 50) ^ 2 := by positivity
  have hq1 : ((49 : ℝ) / 50) ^ 2 < 1 := by norm_num
  have hgeom : Summable (fun k : ℕ => 1000 * (49 / 50 : ℝ) ^ 2 * ((49 / 50 : ℝ) ^ 2) ^ k) :=
    (summable_geometric_of_lt_one hq hq1).mul_left _
  have hle : ∀ k : ℕ, tauBJS constDecaySeq ε (2 * (k + 1)) ≤
      1000 * (49 / 50 : ℝ) ^ 2 * ((49 / 50 : ℝ) ^ 2) ^ k := fun k => by
    have h1 := tauBJS_le_geom hε0 hε (2 * (k + 1))
    have h2 : (49 / 50 : ℝ) ^ (2 * (k + 1)) = (49 / 50) ^ 2 * ((49 / 50) ^ 2) ^ k := by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [h2] at h1; linarith
  unfold C2_bjs
  calc ∑' k : ℕ, tauBJS constDecaySeq ε (2 * (k + 1))
      ≤ ∑' k : ℕ, 1000 * (49 / 50 : ℝ) ^ 2 * ((49 / 50 : ℝ) ^ 2) ^ k :=
        (tauBJS_even_summable hε0 (by linarith) validDecaySeq_const).tsum_le_tsum hle hgeom
    _ = 1000 * (49 / 50 : ℝ) ^ 2 * (1 - (49 / 50 : ℝ) ^ 2)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq hq1]
    _ ≤ 25000 := by norm_num

/-- **Upper main term of the β = 2 sieve.** -/
theorem WPlus_le_main (g : ℕ → ℝ) (P : Finset ℕ) {z D ε : ℝ}
    (hz : 1 < z) (hDz : z ≤ D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000)
    (hP : ∀ p ∈ P, 2 ≤ p ∧ (p : ℝ) < z) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1)
    (hCond : AllLevelsMertensCond g P (1 + ε)) :
    WPlus g D P ≤ sieveV g P *
      (buchstabF cBuchstab (Real.log D / Real.log z) + 25000 * ε) := by
  set s := Real.log D / Real.log z with hs
  have hP1 : ∀ p ∈ P, 1 ≤ p := fun p hp => by have := (hP p hp).1; omega
  have hs1 : 1 ≤ s :=
    (one_le_div (Real.log_pos hz)).mpr (Real.log_le_log (by linarith) hDz)
  have hε74 : ε ≤ 1 / 74 := by linarith
  rw [WPlus, ri_main_term_upper_eq g D P hP1]
  have hreindex : ∑ k ∈ Finset.Icc 1 P.card, T_sum g (2 * k - 1) D P =
      ∑ k ∈ Finset.range P.card, T_sum g (2 * k + 1) D P := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; omega
  rw [hreindex]
  have hT : ∀ k ∈ Finset.range P.card, T_sum g (2 * k + 1) D P ≤
      sieveV g P * (fHat (2 * k + 1) s + E_bjs (1 + ε) (2 * k + 1) s) := by
    intro k _
    have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
    have hDz' : if (2 * k + 1) % 2 = 0 then z ^ 2 ≤ D else z ≤ D := by
      simp only [hodd, ↓reduceIte]; exact hDz
    have hu : (1 : ℝ) ≤ u_bjs (2 * k + 1) D z := by
      simp only [u_bjs, show (2 * k + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]
      exact (Real.one_lt_rpow (lt_of_lt_of_le hz hDz) (by positivity)).le
    exact T_sum_le_fHat_add_E_bjs_of_lower_bound (by omega) hz hDz' hP hg (by linarith) le_rfl
      hu (hCond.to_from 1)
  have hsumT := Finset.sum_le_sum hT
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsumT
  have hF : ∑ k ∈ Finset.range P.card, fHat (2 * k + 1) s ≤ buchstabF cBuchstab s - 1 := by
    have := one_add_sum_fHat_le_buchstabF_of_hasSum (K_odd := P.card)
      (buchstabSeriesPremise_proved.hasSum_odd hs1)
    linarith
  have hE : ∑ k ∈ Finset.range P.card, E_bjs (1 + ε) (2 * k + 1) s ≤ 25000 * ε := by
    calc ∑ k ∈ Finset.range P.card, E_bjs (1 + ε) (2 * k + 1) s
        ≤ ∑ k ∈ Finset.range P.card, ε * tauBJS constDecaySeq ε (2 * k + 1) * Real.exp 2 * h_bjs s :=
          Finset.sum_le_sum fun k _ =>
            E_bjs_le_tauBJS hε0 hε74 validDecaySeq_const (2 * k + 1) s (by omega) hs1
      _ = ε * (∑ k ∈ Finset.range P.card, tauBJS constDecaySeq ε (2 * k + 1)) *
            (Real.exp 2 * h_bjs s) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ε * 25000 * 1 := by
          have hτ : ∑ k ∈ Finset.range P.card, tauBJS constDecaySeq ε (2 * k + 1) ≤ 25000 :=
            ((tauBJS_odd_summable hε0 hε74 validDecaySeq_const).sum_le_tsum _
              (fun k _ => tauBJS_nonneg hε0.le
                (fun m hm => (validDecaySeq_const.1 m hm).1.le) _)).trans (C1_bjs_le hε0 hε)
          have hτ0 : 0 ≤ ∑ k ∈ Finset.range P.card, tauBJS constDecaySeq ε (2 * k + 1) :=
            Finset.sum_nonneg fun k _ => tauBJS_nonneg hε0.le
              (fun m hm => (validDecaySeq_const.1 m hm).1.le) _
          have hh0 : 0 ≤ Real.exp 2 * h_bjs s := mul_nonneg (Real.exp_pos 2).le (h_bjs_nonneg s)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hτ hε0.le) (exp_two_mul_h_bjs_le_one s)
            hh0 (by positivity)
      _ = 25000 * ε := by ring
  have hV : 0 ≤ sieveV g P := sieveV_nonneg fun p hp => (hg p hp).2
  have := mul_le_mul_of_nonneg_left (add_le_add hF hE) hV
  nlinarith

/-- **Lower main term of the β = 2 sieve.** -/
theorem WMinus_ge_main (g : ℕ → ℝ) (P : Finset ℕ) {z D ε : ℝ}
    (hz : 1 < z) (hDz : z ^ 2 ≤ D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000)
    (hP : ∀ p ∈ P, 2 ≤ p ∧ (p : ℝ) < z) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1)
    (hCond : AllLevelsMertensCond g P (1 + ε)) :
    sieveV g P * (buchstabf cBuchstab (Real.log D / Real.log z) - 25000 * ε) ≤
      WMinus g D P := by
  set s := Real.log D / Real.log z with hs
  have hP1 : ∀ p ∈ P, 1 ≤ p := fun p hp => by have := (hP p hp).1; omega
  have hs2 : 2 ≤ s := by
    rw [hs, le_div_iff₀ (Real.log_pos hz)]
    have h1 := Real.log_le_log (by positivity) hDz
    rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hs1 : 1 ≤ s := by linarith
  have hε74 : ε ≤ 1 / 74 := by linarith
  rw [WMinus, ri_main_term_lower_eq g D P hP1]
  have hT : ∀ k ∈ Finset.Icc 1 P.card, T_sum g (2 * k) D P ≤
      sieveV g P * (fHat (2 * k) s + E_bjs (1 + ε) (2 * k) s) := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hev : (2 * k) % 2 = 0 := by omega
    have hDz' : if (2 * k) % 2 = 0 then z ^ 2 ≤ D else z ≤ D := by
      simp only [hev, ↓reduceIte]; exact hDz
    have hu : (1 : ℝ) ≤ u_bjs (2 * k) D z := by
      simp only [u_bjs, hev, ↓reduceIte]
      have hDz1 : 1 < D / z := (one_lt_div (by linarith)).mpr (by nlinarith)
      exact (Real.one_lt_rpow hDz1 (by positivity)).le
    exact T_sum_le_fHat_add_E_bjs_of_lower_bound (by omega) hz hDz' hP hg (by linarith) le_rfl
      hu (hCond.to_from 1)
  have hsumT := Finset.sum_le_sum hT
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsumT
  have hf : ∑ k ∈ Finset.Icc 1 P.card, fHat (2 * k) s ≤ 1 - buchstabf cBuchstab s := by
    have := buchstabf_le_one_sub_sum_fHat_of_hasSum (K_even := P.card)
      (buchstabSeriesPremise_proved.hasSum_even hs2)
    linarith
  have hreindex : ∀ φ : ℕ → ℝ,
      ∑ k ∈ Finset.Icc 1 P.card, φ (2 * k) = ∑ k ∈ Finset.range P.card, φ (2 * (k + 1)) := by
    intro φ
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; omega
  have hE : ∑ k ∈ Finset.Icc 1 P.card, E_bjs (1 + ε) (2 * k) s ≤ 25000 * ε := by
    rw [hreindex (fun m => E_bjs (1 + ε) m s)]
    calc ∑ k ∈ Finset.range P.card, E_bjs (1 + ε) (2 * (k + 1)) s
        ≤ ∑ k ∈ Finset.range P.card,
            ε * tauBJS constDecaySeq ε (2 * (k + 1)) * Real.exp 2 * h_bjs s :=
          Finset.sum_le_sum fun k _ =>
            E_bjs_le_tauBJS hε0 hε74 validDecaySeq_const (2 * (k + 1)) s (by omega) hs1
      _ = ε * (∑ k ∈ Finset.range P.card, tauBJS constDecaySeq ε (2 * (k + 1))) *
            (Real.exp 2 * h_bjs s) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ε * 25000 * 1 := by
          have hτ : ∑ k ∈ Finset.range P.card, tauBJS constDecaySeq ε (2 * (k + 1)) ≤ 25000 :=
            ((tauBJS_even_summable hε0 hε74 validDecaySeq_const).sum_le_tsum _
              (fun k _ => tauBJS_nonneg hε0.le
                (fun m hm => (validDecaySeq_const.1 m hm).1.le) _)).trans (C2_bjs_le hε0 hε)
          have hh0 : 0 ≤ Real.exp 2 * h_bjs s := mul_nonneg (Real.exp_pos 2).le (h_bjs_nonneg s)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hτ hε0.le) (exp_two_mul_h_bjs_le_one s)
            hh0 (by positivity)
      _ = 25000 * ε := by ring
  have hV : 0 ≤ sieveV g P := sieveV_nonneg fun p hp => (hg p hp).2
  have := mul_le_mul_of_nonneg_left (add_le_add hf hE) hV
  nlinarith

end

end GoldbachBelowTwo.Sieve.Linear
