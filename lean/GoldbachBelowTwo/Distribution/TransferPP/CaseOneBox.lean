import GoldbachBelowTwo.Distribution.TransferPP.AtomBounds
import GoldbachBelowTwo.Distribution.TransferPP.BilinearLS
import GoldbachBelowTwo.Distribution.TransferPP.BrunRough
import GoldbachBelowTwo.Distribution.RoughSWProof.Perron.Complete

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Shared analytic engines for `CaseOne` (and `CaseMulti` boundary tails)

Provides:
* Discrete Abel summation (`abs_sum_mul_antitone_Ico_le`, `abs_sum_mul_monotone_Ico_le`,
  `norm_charSum_mul_monotone_le`).
* Deep-column roughness parameters `wDeep N`, `hDeep N` and their explicit bounds
  (`wDeep_ge_exp4`, `wDeep_pow_le`, `bonf_gap_factor_le`, `roughSWHyp_deep`).
* Cauchy–Schwarz exceptional/boundary sum bounds (`sum_disc_bounded_subset_le`,
  `sum_disc_divK6_subset_le`).
* Type I singleton/box bound (`typeI_hb_singleton_bound`).
* Type II bilinear box bound (`typeII_bilinear_box_bound`) combining `BilinearLS` with a
  low-conductor character-sum hypothesis (discharged by `RoughSWLemma` in `CaseOne`).
-/

open Finset Real
open scoped BigOperators

namespace GoldbachBelowTwo.Distribution.TransferPP

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.RoughSWProof

/-! ### Discrepancy shorthand and discrete Abel summation -/

open Classical in
/-- Single-term progression discrepancy `1_{n ≡ N [MOD d]} - 1_{(n,d)=1} / φ(d)`. -/
noncomputable def apDiscTerm (N d n : ℕ) : ℝ :=
  (if n ≡ N [MOD d] then (1 : ℝ) else 0)
    - (if n.Coprime d then (1 : ℝ) else 0) / (Nat.totient d : ℝ)

/-- Discrete Abel summation for a nonnegative antitone weight on `Ico A B`. -/
theorem abs_sum_mul_antitone_Ico_le {A B : ℕ} {f a : ℕ → ℝ} {M : ℝ}
    (hf_nn : ∀ n ∈ Finset.Ico A B, 0 ≤ f n)
    (hf_anti : ∀ x y, A ≤ x → x ≤ y → y < B → f y ≤ f x)
    (hpart : ∀ t ∈ Finset.Icc A B, |∑ n ∈ Finset.Ico A t, a n| ≤ M) :
    |∑ n ∈ Finset.Ico A B, f n * a n| ≤ (if A < B then f A else 0) * M := by
  by_cases hAB : A < B
  · rw [ite_eq_left hAB]
    let S : ℕ → ℝ := fun t => ∑ n ∈ Finset.Ico A t, a n
    -- Direct Abel identity by induction on `k` with `B = A + k`
    have habel : ∀ k : ℕ, 1 ≤ k →
        ∑ n ∈ Finset.Ico A (A + k), f n * a n =
          f (A + k - 1) * S (A + k) +
          ∑ j ∈ Finset.Ico A (A + k - 1), (f j - f (j + 1)) * S (j + 1) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base =>
        have h1 : A + 1 - 1 = A := by omega
        rw [h1, Finset.Ico_self, Finset.sum_empty, add_zero]
        simp [S]
      | succ k hk ih =>
        have hlt : A ≤ A + k := by omega
        have hsub1 : A + k + 1 - 1 = A + k := by omega
        have hsub2 : A + k - 1 + 1 = A + k := by omega
        have hle2 : A ≤ A + k - 1 := by omega
        rw [show A + (k + 1) = (A + k) + 1 by omega, Finset.sum_Ico_succ_top hlt, ih]
        rw [hsub1, show Finset.Ico A (A + k) = Finset.Ico A ((A + k - 1) + 1) by rw [hsub2],
          Finset.sum_Ico_succ_top hle2, hsub2]
        have hSsucc : S (A + k + 1) = S (A + k) + a (A + k) := Finset.sum_Ico_succ_top hlt a
        rw [hSsucc]; ring
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hAB
    have hk1 : 1 ≤ k + 1 := by omega
    have hid := habel (k + 1) hk1
    rw [show A + (k + 1) = A + k + 1 by omega] at hid
    rw [show A + k + 1 - 1 = A + k by omega] at hid
    rw [hid]
    have hlast_nn : 0 ≤ f (A + k) := hf_nn (A + k) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    have hSlast : |S (A + k + 1)| ≤ M := hpart (A + k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hdiff : ∀ j ∈ Finset.Ico A (A + k), 0 ≤ f j - f (j + 1) := fun j hj => by
      obtain ⟨hAj, hjlt⟩ := Finset.mem_Ico.mp hj
      have := hf_anti j (j + 1) hAj (by omega) (by omega)
      linarith only [this]
    have htele : f (A + k) + ∑ j ∈ Finset.Ico A (A + k), (f j - f (j + 1)) = f A := by
      have ht : ∀ m : ℕ, f (A + m) + ∑ j ∈ Finset.Ico A (A + m), (f j - f (j + 1)) = f A := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [show A + (m + 1) = (A + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
          linarith only [ih]
      exact ht k
    calc |f (A + k) * S (A + k + 1) +
            ∑ j ∈ Finset.Ico A (A + k), (f j - f (j + 1)) * S (j + 1)|
        ≤ |f (A + k) * S (A + k + 1)| +
            |∑ j ∈ Finset.Ico A (A + k), (f j - f (j + 1)) * S (j + 1)| := abs_add_le _ _
      _ ≤ f (A + k) * M +
            ∑ j ∈ Finset.Ico A (A + k), (f j - f (j + 1)) * M := by
          have h1 : |f (A + k) * S (A + k + 1)| ≤ f (A + k) * M := by
            rw [abs_mul, abs_of_nonneg hlast_nn]
            exact mul_le_mul_of_nonneg_left hSlast hlast_nn
          have h2 : |∑ j ∈ Finset.Ico A (A + k), (f j - f (j + 1)) * S (j + 1)| ≤
              ∑ j ∈ Finset.Ico A (A + k), (f j - f (j + 1)) * M := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j hj => ?_)
            have hdj := hdiff j hj
            rw [abs_mul, abs_of_nonneg hdj]
            have hjI := Finset.mem_Ico.mp hj
            exact mul_le_mul_of_nonneg_left
              (hpart (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hdj
          linarith only [h1, h2]
      _ = (f (A + k) + ∑ j ∈ Finset.Ico A (A + k), (f j - f (j + 1))) * M := by
          rw [← Finset.sum_mul]; ring
      _ = f A * M := by rw [htele]
  · rw [ite_eq_right hAB, zero_mul, Finset.Ico_eq_empty hAB, Finset.sum_empty, abs_zero]

/-- Discrete Abel summation for a nonnegative monotone weight bounded by `K` on `Ico A B`. -/
theorem abs_sum_mul_monotone_Ico_le {A B : ℕ} {f a : ℕ → ℝ} {K M : ℝ}
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hf_bd : ∀ n ∈ Finset.Ico A B, 0 ≤ f n ∧ f n ≤ K)
    (hf_mono : ∀ x y, A ≤ x → x ≤ y → y < B → f x ≤ f y)
    (hpart : ∀ t ∈ Finset.Icc A B, |∑ n ∈ Finset.Ico A t, a n| ≤ M) :
    |∑ n ∈ Finset.Ico A B, f n * a n| ≤ 2 * K * M := by
  by_cases hAB : A < B
  · have hrew : ∑ n ∈ Finset.Ico A B, f n * a n =
        K * (∑ n ∈ Finset.Ico A B, a n) - ∑ n ∈ Finset.Ico A B, (K - f n) * a n := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hrew]
    have h1 : |K * ∑ n ∈ Finset.Ico A B, a n| ≤ K * M := by
      rw [abs_mul, abs_of_nonneg hK]
      exact mul_le_mul_of_nonneg_left (hpart B (Finset.mem_Icc.mpr ⟨hAB.le, le_rfl⟩)) hK
    have h2 : |∑ n ∈ Finset.Ico A B, (K - f n) * a n| ≤ K * M := by
      have ha := abs_sum_mul_antitone_Ico_le (A := A) (B := B) (f := fun n => K - f n) (a := a)
        (fun n hn => by linarith only [(hf_bd n hn).2])
        (fun x y hAx hxy hyB => by linarith only [hf_mono x y hAx hxy hyB])
        hpart
      rw [ite_eq_left hAB] at ha
      have hKA : K - f A ≤ K := by linarith only [(hf_bd A (Finset.mem_Ico.mpr ⟨le_rfl, hAB⟩)).1]
      exact le_trans ha (mul_le_mul_of_nonneg_right hKA hM)
    exact le_trans (abs_sub _ _) (by linarith only [h1, h2])
  · rw [Finset.Ico_eq_empty hAB, Finset.sum_empty, abs_zero]
    positivity

/-- Complex discrete Abel summation for `charSum` with a nonnegative monotone real weight `f ≤ K`. -/
theorem norm_charSum_mul_monotone_le {A B k r : ℕ} {ψ : DirichletCharacter ℂ r}
    {f a : ℕ → ℝ} {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hf_bd : ∀ n ∈ Finset.Ico A B, 0 ≤ f n ∧ f n ≤ K)
    (hf_mono : ∀ x y, A ≤ x → x ≤ y → y < B → f x ≤ f y)
    (hpart : ∀ t ∈ Finset.Icc A B, ‖charSum (Finset.Ico A t) a k ψ‖ ≤ M) :
    ‖charSum (Finset.Ico A B) (fun n => f n * a n) k ψ‖ ≤ 2 * K * M := by
  by_cases hAB : A < B
  · let g : ℕ → ℂ := fun n => ((if n.Coprime k then a n else 0 : ℝ) : ℂ) * ψ n
    have hchar_g : ∀ t, charSum (Finset.Ico A t) a k ψ = ∑ n ∈ Finset.Ico A t, g n := fun _ => rfl
    have hchar_fg : charSum (Finset.Ico A B) (fun n => f n * a n) k ψ =
        ∑ n ∈ Finset.Ico A B, ((f n : ℂ) * g n) := by
      unfold charSum
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [g]
      split_ifs <;> simp [mul_assoc]
    rw [hchar_fg]
    let S : ℕ → ℂ := fun t => ∑ n ∈ Finset.Ico A t, g n
    have habel : ∀ m : ℕ, 1 ≤ m →
        ∑ n ∈ Finset.Ico A (A + m), ((K - f n : ℝ) : ℂ) * g n =
          ((K - f (A + m - 1) : ℝ) : ℂ) * S (A + m) +
          ∑ j ∈ Finset.Ico A (A + m - 1), (((f (j + 1) - f j : ℝ) : ℂ) * S (j + 1)) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        have h1 : A + 1 - 1 = A := by omega
        rw [h1, Finset.Ico_self, Finset.sum_empty, add_zero]; simp [S]
      | succ m hm ih =>
        have hlt : A ≤ A + m := by omega
        have hsub1 : A + m + 1 - 1 = A + m := by omega
        have hsub2 : A + m - 1 + 1 = A + m := by omega
        have hle2 : A ≤ A + m - 1 := by omega
        rw [show A + (m + 1) = (A + m) + 1 by omega, Finset.sum_Ico_succ_top hlt, ih]
        rw [hsub1, show Finset.Ico A (A + m) = Finset.Ico A ((A + m - 1) + 1) by rw [hsub2],
          Finset.sum_Ico_succ_top hle2, hsub2]
        have hSsucc : S (A + m + 1) = S (A + m) + g (A + m) := Finset.sum_Ico_succ_top hlt g
        rw [hSsucc]; push_cast; ring
    have hrew : ∑ n ∈ Finset.Ico A B, ((f n : ℂ) * g n) =
        (K : ℂ) * S B - ∑ n ∈ Finset.Ico A B, ((K - f n : ℝ) : ℂ) * g n := by
      dsimp only [S]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by push_cast; ring
    rw [hrew]
    have h1 : ‖(K : ℂ) * S B‖ ≤ K * M := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hK]
      exact mul_le_mul_of_nonneg_left (hpart B (Finset.mem_Icc.mpr ⟨hAB.le, le_rfl⟩)) hK
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hAB
    have hid := habel (m + 1) (by omega)
    rw [show A + (m + 1) = A + m + 1 by omega] at hid
    rw [show A + m + 1 - 1 = A + m by omega] at hid
    have hlast_nn : 0 ≤ K - f (A + m) := by
      linarith only [(hf_bd (A + m) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2]
    have hdiff : ∀ j ∈ Finset.Ico A (A + m), 0 ≤ f (j + 1) - f j := fun j hj => by
      obtain ⟨hAj, hjlt⟩ := Finset.mem_Ico.mp hj
      linarith only [hf_mono j (j + 1) hAj (by omega) (by omega)]
    have htele : (K - f (A + m)) + ∑ j ∈ Finset.Ico A (A + m), (f (j + 1) - f j) = K - f A := by
      have ht : ∀ q : ℕ, (K - f (A + q)) + ∑ j ∈ Finset.Ico A (A + q), (f (j + 1) - f j) = K - f A := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show A + (q + 1) = (A + q) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
          linarith only [ih]
      exact ht m
    have h2 : ‖∑ n ∈ Finset.Ico A (A + m + 1), ((K - f n : ℝ) : ℂ) * g n‖ ≤ K * M := by
      rw [hid]
      calc ‖((K - f (A + m) : ℝ) : ℂ) * S (A + m + 1) +
              ∑ j ∈ Finset.Ico A (A + m), ((f (j + 1) - f j : ℝ) : ℂ) * S (j + 1)‖
          ≤ ‖((K - f (A + m) : ℝ) : ℂ) * S (A + m + 1)‖ +
              ‖∑ j ∈ Finset.Ico A (A + m), ((f (j + 1) - f j : ℝ) : ℂ) * S (j + 1)‖ := norm_add_le _ _
        _ ≤ (K - f (A + m)) * M + ∑ j ∈ Finset.Ico A (A + m), (f (j + 1) - f j) * M := by
            have ha : ‖((K - f (A + m) : ℝ) : ℂ) * S (A + m + 1)‖ ≤ (K - f (A + m)) * M := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlast_nn]
              exact mul_le_mul_of_nonneg_left
                (hpart (A + m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hlast_nn
            have hb : ‖∑ j ∈ Finset.Ico A (A + m), ((f (j + 1) - f j : ℝ) : ℂ) * S (j + 1)‖ ≤
                ∑ j ∈ Finset.Ico A (A + m), (f (j + 1) - f j) * M := by
              refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j hj => ?_)
              have hdj := hdiff j hj
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdj]
              have hjI := Finset.mem_Ico.mp hj
              exact mul_le_mul_of_nonneg_left
                (hpart (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hdj
            linarith only [ha, hb]
        _ = ((K - f (A + m)) + ∑ j ∈ Finset.Ico A (A + m), (f (j + 1) - f j)) * M := by
            rw [← Finset.sum_mul]; ring
        _ = (K - f A) * M := by rw [htele]
        _ ≤ K * M := mul_le_mul_of_nonneg_right
            (by linarith only [(hf_bd A (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).1]) hM
    exact le_trans (norm_sub_le _ _) (by linarith only [h1, h2])
  · unfold charSum
    rw [Finset.Ico_eq_empty hAB, Finset.sum_empty, norm_zero]
    positivity

/-! ### Deep-column roughness parameters `wDeep` and `hDeep` -/

/-- Roughness cutoff `w = exp(log N / (log log N)^3)`. -/
noncomputable def wDeep (N : ℕ) : ℝ :=
  Real.exp (Real.log N / (Real.log (Real.log N)) ^ 3)

/-- Bonferroni depth parameter `h = ⌊(log log N)^2⌋₊`. -/
noncomputable def hDeep (N : ℕ) : ℕ :=
  ⌊(Real.log (Real.log N)) ^ 2⌋₊

/-- Helper: `10^7 ≤ log (log N)` for `N ≥ deepColumn.N₀`. -/
theorem ten_pow7_le_log_log_deep {N : ℕ} (hN : deepColumn.N₀ ≤ N) :
    (10 : ℝ) ^ 7 ≤ Real.log (Real.log N) := by
  have h1 : E 1 7 ≤ E 5 13998 :=
    le_trans (E_mono_index (by norm_num) 7) (E_strictMono 5 (by omega)).le
  have h2 : (10 : ℝ) ^ 7 ≤ (E 5 13998 : ℝ) := by
    rw [← E1_cast_eq_ten_pow 7]
    exact Nat.cast_le.mpr h1
  exact le_trans h2 (E5_13998_lt_log_log hN).le

/-- Helper: `(log log N)^4 ≤ log N` for `N ≥ deepColumn.N₀`. -/
theorem log_log_pow4_le_log_deep {N : ℕ} (hN : deepColumn.N₀ ≤ N) :
    (Real.log (Real.log N)) ^ 4 ≤ Real.log N := by
  set L := Real.log N
  have hL1000 : (1000 : ℝ) < L := log_deep_gt_1000 hN
  have hLpos : 0 < L := by linarith only [hL1000]
  set t := Real.log L
  have ht0 : 0 ≤ t := Real.log_nonneg (by linarith only [hL1000])
  -- `L = exp t ≥ (t / 4)^4`? Even simpler: `exp (t / 4) ≥ 1 + t / 4 ≥ t / 4` isn't tight enough,
  -- use `exp (t / 4) ≥ (t / 4)^2 / 2` from `Real.quadratic_le_exp_of_nonneg`!
  -- Actually `t ≥ 10^7` so `t / 4 ≥ 2 * 10^6` and `(t / 4)^2 / 2 ≥ t`!
  have ht7 : (10 : ℝ) ^ 7 ≤ t := ten_pow7_le_log_log_deep hN
  have hq := Real.quadratic_le_exp_of_nonneg (show 0 ≤ t / 4 by linarith only [ht0])
  have hge : t ≤ Real.exp (t / 4) := by nlinarith only [hq, ht7]
  have hpow4 : t ^ 4 ≤ Real.exp (t / 4) ^ 4 := pow_le_pow_left₀ ht0 hge 4
  have hexp4 : Real.exp (t / 4) ^ 4 = Real.exp t := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexp4, Real.exp_log hLpos] at hpow4
  exact hpow4

theorem wDeep_ge_exp4 {N : ℕ} (hN : deepColumn.N₀ ≤ N) : Real.exp 4 ≤ wDeep N := by
  unfold wDeep
  apply Real.exp_le_exp.mpr
  set t := Real.log (Real.log N)
  have ht7 : (10 : ℝ) ^ 7 ≤ t := ten_pow7_le_log_log_deep hN
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht7
  rw [le_div_iff₀ (pow_pos htpos 3)]
  have h4 := log_log_pow4_le_log_deep hN
  have h4t : 4 * t ^ 3 ≤ t ^ 4 := by nlinarith only [ht7, pow_pos htpos 3]
  linarith only [h4, h4t]

theorem two_le_wDeep {N : ℕ} (hN : deepColumn.N₀ ≤ N) : (2 : ℝ) ≤ wDeep N := by
  have h1 := wDeep_ge_exp4 hN
  have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have he4 : Real.exp 1 ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
  linarith only [h1, he, he4]

theorem wDeep_pow_le {N : ℕ} (hN : deepColumn.N₀ ≤ N) :
    wDeep N ^ (2 * hDeep N + 1) ≤ (N : ℝ) ^ (5 / 1000 : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 10) (le_trans deepN0_ge_ten hN)
  have hLpos : 0 < Real.log N := lt_trans (by norm_num) (log_deep_gt_1000 hN)
  set t := Real.log (Real.log N)
  have ht7 : (10 : ℝ) ^ 7 ≤ t := ten_pow7_le_log_log_deep hN
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht7
  unfold wDeep hDeep
  rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hNpos]
  apply Real.exp_le_exp.mpr
  have hfl : (⌊t ^ 2⌋₊ : ℝ) ≤ t ^ 2 := Nat.floor_le (sq_nonneg t)
  have h2h : ((2 * ⌊t ^ 2⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * t ^ 2 := by
    push_cast
    nlinarith only [hfl, ht7]
  have hmul : ((2 * ⌊t ^ 2⌋₊ + 1 : ℕ) : ℝ) * (Real.log N / t ^ 3) ≤
      (3 * t ^ 2) * (Real.log N / t ^ 3) :=
    mul_le_mul_of_nonneg_right h2h (div_nonneg hLpos.le (pow_nonneg htpos.le 3))
  have hsimp : (3 * t ^ 2) * (Real.log N / t ^ 3) = (3 / t) * Real.log N := by
    field_simp
  have h3t : 3 / t ≤ 5 / 1000 := by
    rw [div_le_iff₀ htpos]; linarith only [ht7]
  have hstep := mul_le_mul_of_nonneg_right h3t hLpos.le
  linarith only [hmul, hsimp, hstep]

/-- Elementary factorial lower bound: `(k / e)^k ≤ k!` (from `k^k / k! ≤ exp k`). -/
private theorem div_exp_pow_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [div_pow, div_le_iff₀ (pow_pos hepos k)]
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  have hkpos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hkpos] at hexp
  have hek : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul]; simp
  rw [hek] at hexp
  linarith only [hexp]

/-- Bonferroni gap factor at `wDeep N, hDeep N` is at most `exp (-2 (log log N)^2)`. -/
theorem bonf_gap_factor_le {N : ℕ} (hN : deepColumn.N₀ ≤ N) :
    (Real.exp 1 * Real.log (1 + Real.log ⌊wDeep N⌋₊)) ^ (2 * hDeep N + 1) /
        ((2 * hDeep N + 1).factorial : ℝ) ≤
      Real.exp (-(2 * (Real.log (Real.log N)) ^ 2)) := by
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  set t := Real.log (Real.log N)
  have ht7 : (10 : ℝ) ^ 7 ≤ t := ten_pow7_le_log_log_deep hN
  have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht7
  set k := 2 * hDeep N + 1
  have hk_ge : 2 * t ^ 2 - 1 ≤ (k : ℝ) := by
    dsimp only [k, hDeep]
    have hlt := Nat.lt_floor_add_one (t ^ 2)
    push_cast
    linarith only [hlt]
  have hk_ge_sq : t ^ 2 ≤ (k : ℝ) := by nlinarith only [hk_ge, ht7]
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (sq_pos_of_pos htpos) hk_ge_sq
  have hfl_ge2 : (2 : ℝ) ≤ (⌊wDeep N⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (two_le_wDeep hN)
  have hfl_le : (⌊wDeep N⌋₊ : ℝ) ≤ wDeep N := Nat.floor_le (by linarith only [two_le_wDeep hN])
  have hlogw : Real.log ⌊wDeep N⌋₊ ≤ Real.log N := by
    have h1 : Real.log ⌊wDeep N⌋₊ ≤ Real.log (wDeep N) :=
      Real.log_le_log (by linarith only [hfl_ge2]) hfl_le
    rw [wDeep, Real.log_exp] at h1
    have ht3 : 1 ≤ t ^ 3 := one_le_pow₀ (by linarith only [ht7])
    exact le_trans h1 (div_le_self hLpos.le ht3)
  have hlog1 : Real.log (1 + Real.log ⌊wDeep N⌋₊) ≤ 2 * t := by
    have hlogw_nn : 0 ≤ Real.log ⌊wDeep N⌋₊ := Real.log_nonneg (by linarith only [hfl_ge2])
    have hle : 1 + Real.log ⌊wDeep N⌋₊ ≤ 2 * Real.log N := by linarith only [hlogw, hL1000]
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    calc Real.log (1 + Real.log ⌊wDeep N⌋₊)
        ≤ Real.log (2 * Real.log N) := Real.log_le_log (by linarith only [hlogw_nn]) hle
      _ = Real.log 2 + t := Real.log_mul (by norm_num) hLpos.ne'
      _ ≤ 2 * t := by linarith only [h2, ht7]
  have hlog1_nn : 0 ≤ Real.log (1 + Real.log ⌊wDeep N⌋₊) :=
    Real.log_nonneg (by have := Real.log_nonneg (by linarith only [hfl_ge2] : (1 : ℝ) ≤ ⌊wDeep N⌋₊); linarith)
  have hbase_le : Real.exp 1 * Real.log (1 + Real.log ⌊wDeep N⌋₊) ≤ 6 * t := by
    have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    calc Real.exp 1 * Real.log (1 + Real.log ⌊wDeep N⌋₊)
        ≤ 3 * (2 * t) := mul_le_mul he3 hlog1 hlog1_nn (by norm_num)
      _ = 6 * t := by ring
  have hfac : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := div_exp_pow_le_factorial k
  have hratio : Real.exp 1 * (6 * t) / (k : ℝ) ≤ Real.exp (-2) := by
    have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have he2 : (1 : ℝ) / 10 ≤ Real.exp (-2) := by
      rw [Real.exp_neg, inv_eq_one_div]
      apply one_div_le_one_div_of_le (Real.exp_pos 2)
      have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      have hsq : Real.exp 1 ^ 2 ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he3 2
      linarith only [hsq]
    have hnum : Real.exp 1 * (6 * t) ≤ 18 * t := by nlinarith only [he3, htpos]
    have hdiv : Real.exp 1 * (6 * t) / (k : ℝ) ≤ 18 / t := by
      rw [div_le_iff₀ hk_pos]
      have h1 : 18 / t * (k : ℝ) ≥ 18 / t * t ^ 2 :=
        mul_le_mul_of_nonneg_left hk_ge_sq (by positivity)
      have h2 : 18 / t * t ^ 2 = 18 * t := by field_simp
      linarith only [hnum, h1, h2]
    have h18t : 18 / t ≤ 1 / 10 := by
      rw [div_le_iff₀ htpos]; linarith only [ht7]
    linarith only [hdiv, h18t, he2]
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  calc (Real.exp 1 * Real.log (1 + Real.log ⌊wDeep N⌋₊)) ^ k / (k.factorial : ℝ)
      ≤ (6 * t) ^ k / ((k : ℝ) / Real.exp 1) ^ k := by
        apply div_le_div₀ (pow_nonneg (by positivity) k)
          (pow_le_pow_left₀ (by positivity) hbase_le k)
          (pow_pos (div_pos hk_pos (Real.exp_pos 1)) k) hfac
    _ = (Real.exp 1 * (6 * t) / (k : ℝ)) ^ k := by
        rw [← div_pow]; congr 1; field_simp
    _ ≤ (Real.exp (-2)) ^ k := pow_le_pow_left₀ (by positivity) hratio k
    _ = Real.exp (-2 * (k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ Real.exp (-(2 * t ^ 2)) := Real.exp_le_exp.mpr (by linarith only [hk_ge_sq])

theorem wDeep_lt_N_div_log100 {N : ℕ} (hN : deepColumn.N₀ ≤ N) :
    wDeep N < (N : ℝ) / (Real.log N) ^ (100 : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 10) (le_trans deepN0_ge_ten hN)
  have hLpos : 0 < Real.log N := lt_trans (by norm_num) (log_deep_gt_1000 hN)
  have hw : wDeep N ≤ (N : ℝ) ^ (5 / 1000 : ℝ) := by
    have h1 := wDeep_pow_le hN
    have h2 : wDeep N ≤ wDeep N ^ (2 * hDeep N + 1) :=
      le_self_pow₀ (by linarith only [two_le_wDeep hN]) (by omega)
    exact le_trans h2 h1
  obtain ⟨m100, hm100⟩ : ∃ m : ℕ, m = 100 := ⟨100, rfl⟩
  have hdom : (1 : ℝ) * (1 + Real.log N) ^ m100 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    refine deep_rpow_dominates hN one_pos (by rw [Real.log_one]; exact Nat.cast_nonneg _)
      (by rw [hm100]; norm_num) ?_
    have h2 : (2 : ℝ) ≤ (E 1 330 : ℝ) := by
      have : 2 ≤ E 1 330 := by
        rw [E_one]
        exact le_trans (by norm_num : 2 ≤ 10 ^ 1) (nat_pow_le_ten_pow (by omega))
      exact_mod_cast this
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hL100_pos : 0 < (Real.log N) ^ (100 : ℝ) := Real.rpow_pos_of_pos hLpos _
  have hL100 : (Real.log N) ^ (100 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hcast : (Real.log N) ^ (100 : ℝ) = (Real.log N) ^ m100 := by
      rw [← Real.rpow_natCast, hm100]; norm_num
    have h1 : (Real.log N) ^ m100 ≤ (1 + Real.log N) ^ m100 :=
      pow_le_pow_left₀ hLpos.le (by linarith) m100
    rw [hcast]; linarith only [h1, hdom]
  rw [lt_div_iff₀ hL100_pos]
  have hprod : wDeep N * (Real.log N) ^ (100 : ℝ) ≤ (N : ℝ) ^ (505 / 1000 : ℝ) := by
    calc wDeep N * (Real.log N) ^ (100 : ℝ)
        ≤ (N : ℝ) ^ (5 / 1000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
          mul_le_mul hw hL100 hL100_pos.le (by positivity)
      _ = (N : ℝ) ^ (505 / 1000 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
  have hNgt1 : (1 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 10) (le_trans deepN0_ge_ten hN)
  have hlt : (N : ℝ) ^ (505 / 1000 : ℝ) < (N : ℝ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt hNgt1 (by norm_num)
  rw [Real.rpow_one] at hlt
  exact lt_of_le_of_lt hprod hlt

/-- `RoughSWHyp` at `δ = 1/10`, `b = 80000`, `x = N`, `w = wDeep N`. -/
theorem roughSWHyp_deep {N A B : ℕ} {U : ℝ} (hN : deepColumn.N₀ ≤ N)
    (hU : (N : ℝ) ^ (1 / 10 : ℝ) ≤ U) (hA : U ≤ A) (hB : (B : ℝ) ≤ 2 * U + 1) :
    RoughSWHyp (1 / 10) 80000 (N : ℝ) U (wDeep N) A B where
  hδ := by norm_num
  hδ1 := by norm_num
  hb := by norm_num
  hx := by exact_mod_cast lt_of_lt_of_le (by norm_num : 1 < 10) (le_trans deepN0_ge_ten hN)
  hU := hU
  hA := hA
  hB := hB
  hw4 := wDeep_ge_exp4 hN
  hw := by
    unfold wDeep
    apply Real.exp_le_exp.mpr
    have hLpos : 0 < Real.log N := lt_trans (by norm_num) (log_deep_gt_1000 hN)
    have htpos : 0 < Real.log (Real.log N) := lt_of_lt_of_le (by norm_num) (ten_pow7_le_log_log_deep hN)
    exact div_le_div_of_nonneg_right (by linarith only [hLpos]) (pow_nonneg htpos.le 3)
  ht8 := le_trans (by norm_num) (ten_pow7_le_log_log_deep hN)
  ht2 := by
    have ht7 := ten_pow7_le_log_log_deep hN
    have hsq : ((10 : ℝ) ^ 7) ^ 2 ≤ (Real.log (Real.log N)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) ht7 2
    have hnum : 4 * (37 * (80000 : ℝ) + 19) / (1 / 10) ≤ ((10 : ℝ) ^ 7) ^ 2 := by norm_num
    linarith only [hsq, hnum]
  ht3 := by
    have ht7 := ten_pow7_le_log_log_deep hN
    have hcb : ((10 : ℝ) ^ 7) ^ 3 ≤ (Real.log (Real.log N)) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) ht7 3
    have hlog10 : Real.log 10 ≤ 3 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he := Real.exp_one_gt_d9
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      have hp : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith only [he]) 3
      linarith only [hp, show (10 : ℝ) ≤ (2.7 : ℝ) ^ 3 by norm_num]
    have hlog2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have hnum : 4 * (100 * Real.log 10 + 25 * Real.log 2) / (1 / 10 : ℝ) ≤ ((10 : ℝ) ^ 7) ^ 3 := by
      linarith only [hlog10, hlog2]
    linarith only [hcb, hnum]

/-! ### Cauchy–Schwarz bounds for exceptional / boundary subsets -/

open Classical in
/-- Pointwise divisor bound on a weighted discrepancy sum over `S ⊆ Ico 1 N`. -/
theorem abs_sum_disc_weighted_le {N D : ℕ} {F : ℝ} (hF : 0 ≤ F)
    {lam w : ℕ → ℝ} (hlam : ∀ d, |lam d| ≤ F * tau d ^ 2)
    {S : Finset ℕ} (hS : ∀ n ∈ S, n < N) :
    |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ n ∈ S, w n * apDiscTerm N d n| ≤
      F * ∑ n ∈ S, |w n| * (tau (N - n) ^ 3 + (1 + Real.log D) ^ 8) := by
  have hswap : ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ n ∈ S, w n * apDiscTerm N d n =
      ∑ n ∈ S, w n * ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N),
        lam d * apDiscTerm N d n := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun d _ => by ring
  rw [hswap, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun n hn => ?_)
  rw [abs_mul]
  have hlt : n < N := hS n hn
  have hsub_ne : N - n ≠ 0 := by omega
  have hinner : |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N),
      lam d * apDiscTerm N d n| ≤ F * (tau (N - n) ^ 3 + (1 + Real.log D) ^ 8) := by
    calc |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d * apDiscTerm N d n|
        ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), |lam d| * |apDiscTerm N d n| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)
          rw [abs_mul]
      _ ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N),
            (F * tau d ^ 2) * ((if d ∣ (N - n) then (1 : ℝ) else 0) + 1 / (Nat.totient d : ℝ)) := by
          refine Finset.sum_le_sum fun d _ => ?_
          have habs : |apDiscTerm N d n| ≤ (if d ∣ (N - n) then (1 : ℝ) else 0) + 1 / (Nat.totient d : ℝ) := by
            unfold apDiscTerm
            refine le_trans (abs_sub _ _) (add_le_add ?_ ?_)
            · by_cases hmod : n ≡ N [MOD d]
              · have hdvd : d ∣ (N - n) := (Nat.modEq_iff_dvd' hlt.le).mp hmod
                simp [hmod, hdvd]
              · simp only [hmod, ↓reduceIte, abs_zero]
                split_ifs <;> norm_num
            · rw [abs_div, abs_of_nonneg (by split_ifs <;> norm_num : (0 : ℝ) ≤ if n.Coprime d then 1 else 0),
                abs_of_nonneg (Nat.cast_nonneg _)]
              refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
              split_ifs <;> norm_num
          exact mul_le_mul (hlam d) habs (abs_nonneg _) (mul_nonneg hF (sq_nonneg _))
      _ = F * ((∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N),
              if d ∣ (N - n) then tau d ^ 2 else 0) +
            ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N),
              tau d ^ 2 / (Nat.totient d : ℝ)) := by
          rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
      _ ≤ F * (tau (N - n) ^ 3 + (1 + Real.log D) ^ 8) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hF
          · rw [← Finset.sum_filter]
            have hsub_div : ((Finset.Icc 1 D).filter (fun d => d.Coprime N)).filter (fun d => d ∣ (N - n)) ⊆
                (N - n).divisors := by
              intro d hd
              exact Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd).2, hsub_ne⟩
            exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_div fun _ _ _ => sq_nonneg _)
              (sum_divisors_tau_sq_le hsub_ne)
          · exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
              (sum_tau_sq_div_totient_log_le D)
  have hmul := mul_le_mul_of_nonneg_left hinner (abs_nonneg (w n))
  linarith only [hmul, show |w n| * (F * (tau (N - n) ^ 3 + (1 + Real.log D) ^ 8)) =
    F * (|w n| * (tau (N - n) ^ 3 + (1 + Real.log D) ^ 8)) by ring]

/-- Cauchy–Schwarz bound for `∑_{n ∈ S} f n ≤ √(|S|) * √(∑_{n ∈ S} (f n)^2)`. -/
theorem sum_le_sqrt_card_mul_sqrt_sum_sq {S : Finset ℕ} {f : ℕ → ℝ} :
    ∑ n ∈ S, f n ≤ Real.sqrt (S.card : ℝ) * Real.sqrt (∑ n ∈ S, (f n) ^ 2) := by
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hCS
  have h1 : ∑ n ∈ S, f n ≤ Real.sqrt ((∑ n ∈ S, f n) ^ 2) := by
    rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
  calc ∑ n ∈ S, f n
      ≤ Real.sqrt ((∑ n ∈ S, f n) ^ 2) := h1
    _ ≤ Real.sqrt ((S.card : ℝ) * ∑ n ∈ S, (f n) ^ 2) := Real.sqrt_le_sqrt hCS
    _ = Real.sqrt (S.card : ℝ) * Real.sqrt (∑ n ∈ S, (f n) ^ 2) :=
        Real.sqrt_mul (Nat.cast_nonneg _) _

/-- Cauchy–Schwarz bound on `∑_{n ∈ S} τ(N - n)^3` for `S ⊆ range N`. -/
theorem sum_tau_sub_cube_le {N : ℕ} {S : Finset ℕ} (hS : ∀ n ∈ S, n < N) :
    ∑ n ∈ S, tau (N - n) ^ 3 ≤
      Real.sqrt (S.card : ℝ) * Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 63) := by
  have h1 := sum_le_sqrt_card_mul_sqrt_sum_sq (S := S) (f := fun n => tau (N - n) ^ 3)
  refine le_trans h1 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _))
  have hinj : Set.InjOn (fun n => N - n) (S : Set ℕ) := by
    intro a ha b hb heq
    dsimp only at heq
    have ha' := hS a ha; have hb' := hS b hb
    omega
  have hsub : S.image (fun n => N - n) ⊆ Finset.Icc 1 N := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    have := hS n hn
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc ∑ n ∈ S, (tau (N - n) ^ 3) ^ 2
      = ∑ n ∈ S, tau (N - n) ^ 6 := Finset.sum_congr rfl fun n _ => by ring
    _ = ∑ m ∈ S.image (fun n => N - n), tau m ^ 6 :=
        (Finset.sum_image (f := fun m => tau m ^ 6) hinj).symm
    _ ≤ ∑ m ∈ Finset.Icc 1 N, tau m ^ 6 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by unfold tau; positivity
    _ ≤ (N : ℝ) * (1 + Real.log N) ^ 63 := sum_tau_pow_six_le N

open Classical in
/-- Bounded-weight discrepancy bound over `S ⊆ range N` with `D ≤ N`. -/
theorem sum_disc_bounded_subset_le {N D : ℕ} {F M : ℝ}
    (hF : 0 ≤ F) (hM : 0 ≤ M) (hDN : D ≤ N)
    {lam w : ℕ → ℝ} (hlam : ∀ d, |lam d| ≤ F * tau d ^ 2)
    {S : Finset ℕ} (hS : ∀ n ∈ S, n < N) (hw : ∀ n ∈ S, |w n| ≤ M) :
    |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ n ∈ S, w n * apDiscTerm N d n| ≤
      F * M * (Real.sqrt (S.card : ℝ) * Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 63) +
        (S.card : ℝ) * (1 + Real.log N) ^ 8) := by
  have h1 := abs_sum_disc_weighted_le (D := D) (w := w) hF hlam hS
  have hlogD : 1 + Real.log D ≤ 1 + Real.log N := by
    rcases Nat.eq_zero_or_pos D with rfl | hDpos
    · simp; exact Real.log_natCast_nonneg N
    · linarith only [Real.log_le_log (by exact_mod_cast hDpos) (by exact_mod_cast hDN : (D : ℝ) ≤ N)]
  have hlogD_nn : 0 ≤ 1 + Real.log D := by have := Real.log_natCast_nonneg D; linarith
  have hpow8 : (1 + Real.log D) ^ 8 ≤ (1 + Real.log N) ^ 8 := pow_le_pow_left₀ hlogD_nn hlogD 8
  refine le_trans h1 ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hF
  calc ∑ n ∈ S, |w n| * (tau (N - n) ^ 3 + (1 + Real.log D) ^ 8)
      ≤ ∑ n ∈ S, M * (tau (N - n) ^ 3 + (1 + Real.log N) ^ 8) := by
        refine Finset.sum_le_sum fun n hn => mul_le_mul (hw n hn)
          (add_le_add le_rfl hpow8) (by unfold tau; positivity) hM
    _ = M * ((∑ n ∈ S, tau (N - n) ^ 3) + (S.card : ℝ) * (1 + Real.log N) ^ 8) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ M * (Real.sqrt (S.card : ℝ) * Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 63) +
          (S.card : ℝ) * (1 + Real.log N) ^ 8) :=
        mul_le_mul_of_nonneg_left (add_le_add (sum_tau_sub_cube_le hS) le_rfl) hM

open Classical in
/-- `divK 6`-weighted discrepancy bound over `S ⊆ Ico 1 N` with `D ≤ N` (for Type II boundaries). -/
theorem sum_disc_divK6_subset_le {N D : ℕ} {F M : ℝ}
    (hF : 0 ≤ F) (hM : 0 ≤ M) (hDN : D ≤ N)
    {lam w : ℕ → ℝ} (hlam : ∀ d, |lam d| ≤ F * tau d ^ 2)
    {S : Finset ℕ} (hS : ∀ n ∈ S, 1 ≤ n ∧ n < N)
    (hw : ∀ n ∈ S, |w n| ≤ M * (divK 6 n : ℝ)) :
    |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ n ∈ S, w n * apDiscTerm N d n| ≤
      F * M * (Real.sqrt (S.card : ℝ) *
        Real.sqrt (Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 1295) *
          Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 4095)) +
        Real.sqrt (S.card : ℝ) * Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 35) *
          (1 + Real.log N) ^ 8) := by
  have h1 := abs_sum_disc_weighted_le (D := D) (w := w) hF hlam (fun n hn => (hS n hn).2)
  have hlogD : 1 + Real.log D ≤ 1 + Real.log N := by
    rcases Nat.eq_zero_or_pos D with rfl | hDpos
    · simp; exact Real.log_natCast_nonneg N
    · linarith only [Real.log_le_log (by exact_mod_cast hDpos) (by exact_mod_cast hDN : (D : ℝ) ≤ N)]
  have hpow8 : (1 + Real.log D) ^ 8 ≤ (1 + Real.log N) ^ 8 :=
    pow_le_pow_left₀ (by have := Real.log_natCast_nonneg D; linarith) hlogD 8
  have hSsub : S ⊆ Finset.Icc 1 N := fun n hn =>
    Finset.mem_Icc.mpr ⟨(hS n hn).1, (hS n hn).2.le⟩
  have hpart1 : ∑ n ∈ S, (divK 6 n : ℝ) * tau (N - n) ^ 3 ≤
      Real.sqrt (S.card : ℝ) *
        Real.sqrt (Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 1295) *
          Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 4095)) := by
    refine le_trans (sum_le_sqrt_card_mul_sqrt_sum_sq (S := S) (f := fun n => (divK 6 n : ℝ) * tau (N - n) ^ 3)) ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    have hCS2 := Finset.sum_mul_sq_le_sq_mul_sq S (fun n => (divK 6 n : ℝ) ^ 2) (fun n => tau (N - n) ^ 6)
    have hsq_eq : ∑ n ∈ S, ((divK 6 n : ℝ) * tau (N - n) ^ 3) ^ 2 =
        ∑ n ∈ S, (divK 6 n : ℝ) ^ 2 * tau (N - n) ^ 6 :=
      Finset.sum_congr rfl fun n _ => by ring
    rw [hsq_eq]
    have hle_sqrt : ∑ n ∈ S, (divK 6 n : ℝ) ^ 2 * tau (N - n) ^ 6 ≤
        Real.sqrt (∑ n ∈ S, ((divK 6 n : ℝ) ^ 2) ^ 2) *
          Real.sqrt (∑ n ∈ S, (tau (N - n) ^ 6) ^ 2) := by
      rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have h0 : ∑ n ∈ S, (divK 6 n : ℝ) ^ 2 * tau (N - n) ^ 6 ≤
          Real.sqrt ((∑ n ∈ S, (divK 6 n : ℝ) ^ 2 * tau (N - n) ^ 6) ^ 2) := by
        rw [Real.sqrt_sq_eq_abs]; exact le_abs_self _
      exact le_trans h0 (Real.sqrt_le_sqrt hCS2)
    refine le_trans hle_sqrt (mul_le_mul (Real.sqrt_le_sqrt ?_) (Real.sqrt_le_sqrt ?_)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    · calc ∑ n ∈ S, ((divK 6 n : ℝ) ^ 2) ^ 2
          = ∑ n ∈ S, (divK 6 n : ℝ) ^ 4 := Finset.sum_congr rfl fun n _ => by ring
        _ ≤ ∑ n ∈ Finset.Icc 1 N, (divK 6 n : ℝ) ^ 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => by positivity
        _ ≤ (N : ℝ) * (1 + Real.log N) ^ 1295 := sum_divK6_pow_four_le N
    · have hinj : Set.InjOn (fun n => N - n) (S : Set ℕ) := by
        intro a ha b hb heq
        dsimp only at heq
        have ha' := (hS a ha).2; have hb' := (hS b hb).2; omega
      have hsub : S.image (fun n => N - n) ⊆ Finset.Icc 1 N := by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        have := (hS n hn).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc ∑ n ∈ S, (tau (N - n) ^ 6) ^ 2
          = ∑ n ∈ S, tau (N - n) ^ 12 := Finset.sum_congr rfl fun n _ => by ring
        _ = ∑ m ∈ S.image (fun n => N - n), tau m ^ 12 :=
            (Finset.sum_image (f := fun m => tau m ^ 12) hinj).symm
        _ ≤ ∑ m ∈ Finset.Icc 1 N, tau m ^ 12 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by unfold tau; positivity
        _ ≤ (N : ℝ) * (1 + Real.log N) ^ 4095 := sum_tau_pow_twelve_le N
  have hpart2 : ∑ n ∈ S, (divK 6 n : ℝ) ≤
      Real.sqrt (S.card : ℝ) * Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 35) := by
    refine le_trans (sum_le_sqrt_card_mul_sqrt_sum_sq (S := S) (f := fun n => (divK 6 n : ℝ))) ?_
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    calc ∑ n ∈ S, (divK 6 n : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 N, (divK 6 n : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => sq_nonneg _
      _ ≤ (N : ℝ) * (1 + Real.log N) ^ 35 := sum_divK6_sq_le N
  refine le_trans h1 ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hF
  calc ∑ n ∈ S, |w n| * (tau (N - n) ^ 3 + (1 + Real.log D) ^ 8)
      ≤ ∑ n ∈ S, (M * (divK 6 n : ℝ)) * (tau (N - n) ^ 3 + (1 + Real.log N) ^ 8) := by
        refine Finset.sum_le_sum fun n hn => mul_le_mul (hw n hn)
          (add_le_add le_rfl hpow8) (by unfold tau; positivity) (mul_nonneg hM (Nat.cast_nonneg _))
    _ = M * ((∑ n ∈ S, (divK 6 n : ℝ) * tau (N - n) ^ 3) +
          (∑ n ∈ S, (divK 6 n : ℝ)) * (1 + Real.log N) ^ 8) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by ring
    _ ≤ M * (Real.sqrt (S.card : ℝ) *
          Real.sqrt (Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 1295) *
            Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 4095)) +
          Real.sqrt (S.card : ℝ) * Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 35) *
            (1 + Real.log N) ^ 8) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hpart1 (mul_le_mul_of_nonneg_right hpart2 (by have := Real.log_natCast_nonneg N; positivity)))
          hM

theorem deepF_pos : 0 < deepColumn.F := by
  rw [deepColumn_F_eq]
  generalize ((10 : ℕ) ^ 13007) = k
  exact ten_pow_pos k

theorem deepF_nonneg : 0 ≤ deepColumn.F := deepF_pos.le

/-! ### Type I singleton bound with optional monotone `log` weight -/

open Classical in
/-- Single-`m` Type I rough-slot bound with an optional nonnegative monotone weight `g ≤ K`
(covering both `g = 1` and `g = log`). -/
theorem typeI_hb_singleton_bound {N D A B m : ℕ} {K : ℝ}
    (hN : deepColumn.N₀ ≤ N) (hD : D = ⌊(N : ℝ) ^ (32 / 100 : ℝ)⌋₊)
    (hA : 1 ≤ A) (hK : 0 ≤ K)
    {lam g : ℕ → ℝ} (hlam : ∀ d, |lam d| ≤ deepColumn.F * tau d ^ 2)
    (hg_bd : ∀ n ∈ Finset.Ico A B, 0 ≤ g n ∧ g n ≤ K)
    (hg_mono : ∀ x y, A ≤ x → x ≤ y → y < B → g x ≤ g y) :
    |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ n ∈ Finset.Ico A B, g n * roughSeq (fun _ => 1) (wDeep N) n * apDiscTerm N d (n * m)| ≤
      2 * K * deepColumn.F *
        (5 * (N : ℝ) ^ (325 / 1000 : ℝ) * (1 + Real.log N) ^ 7 +
         2 * ((B - A : ℕ) : ℝ) * Real.exp (-(2 * (Real.log (Real.log N)) ^ 2)) *
           (1 + Real.log N) ^ 8) := by
  have hFnn : 0 ≤ deepColumn.F := deepF_nonneg
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 10) (le_trans deepN0_ge_ten hN)
  have hD_le_rpow : (D : ℝ) ≤ (N : ℝ) ^ (32 / 100 : ℝ) := by
    rw [hD]; exact Nat.floor_le (by positivity)
  have hD_le_N : (D : ℝ) ≤ (N : ℝ) := by
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast le_trans (by norm_num : 1 ≤ 10) (le_trans deepN0_ge_ten hN)
    calc (D : ℝ) ≤ (N : ℝ) ^ (32 / 100 : ℝ) := hD_le_rpow
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hlogD : 1 + Real.log D ≤ 1 + Real.log N := by
    rcases Nat.eq_zero_or_pos D with rfl | hDpos
    · simp; exact Real.log_natCast_nonneg N
    · linarith only [Real.log_le_log (by exact_mod_cast hDpos) hD_le_N]
  have hlogD_nn : 0 ≤ 1 + Real.log D := by have := Real.log_natCast_nonneg D; linarith
  have hlogN_nn : 0 ≤ 1 + Real.log N := by have := Real.log_natCast_nonneg N; linarith
  -- Swap `d` and `n` to apply discrete Abel summation on `n ∈ Ico A B`
  let a : ℕ → ℝ := fun n =>
    roughSeq (fun _ => 1) (wDeep N) n *
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d * apDiscTerm N d (n * m)
  have hswap : ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ n ∈ Finset.Ico A B, g n * roughSeq (fun _ => 1) (wDeep N) n * apDiscTerm N d (n * m) =
      ∑ n ∈ Finset.Ico A B, g n * a n := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [a]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  rw [hswap]
  set M := deepColumn.F *
    (5 * (N : ℝ) ^ (325 / 1000 : ℝ) * (1 + Real.log N) ^ 7 +
     2 * ((B - A : ℕ) : ℝ) * Real.exp (-(2 * (Real.log (Real.log N)) ^ 2)) *
       (1 + Real.log N) ^ 8)
  have hMnn : 0 ≤ M := by
    dsimp only [M]; positivity
  have hpart : ∀ t ∈ Finset.Icc A B, |∑ n ∈ Finset.Ico A t, a n| ≤ M := by
    intro t ht
    have ht_le : t ≤ B := (Finset.mem_Icc.mp ht).2
    have hbil : ∑ n ∈ Finset.Ico A t, a n =
        bilinearError N D lam (Finset.Ico A t) {m} (roughSeq (fun _ => 1) (wDeep N)) (fun _ => 1) := by
      dsimp only [a]
      unfold bilinearError apDiscTerm
      simp_rw [Finset.sum_singleton, mul_one]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hbil]
    have hty := typeI_rough_bound (N := N) (D := D) (A := A) (B := t) (h := hDeep N)
      (w := wDeep N) (F := deepColumn.F) hA (two_le_wDeep hN) hFnn hlam {m} (fun _ => 1)
    simp only [Finset.sum_singleton, abs_one, one_mul] at hty
    refine le_trans hty (mul_le_mul_of_nonneg_left ?_ hFnn)
    have hτ3 : ∑ d ∈ Finset.Icc 1 D, tau d ^ 3 ≤ (D : ℝ) * (1 + Real.log N) ^ 7 := by
      calc ∑ d ∈ Finset.Icc 1 D, tau d ^ 3
          ≤ ∑ d ∈ Finset.Icc 1 D, (divK 8 d : ℝ) :=
            Finset.sum_le_sum fun d _ => tau_pow_le_divK (by decide : 1 ≤ 3) d
        _ ≤ (D : ℝ) * (1 + Real.log D) ^ 7 := sum_divK_le 7 D
        _ ≤ (D : ℝ) * (1 + Real.log N) ^ 7 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogD_nn hlogD 7) (Nat.cast_nonneg D)
    have hτ2 : ∑ d ∈ Finset.Icc 1 D, tau d ^ 2 ≤ (D : ℝ) * (1 + Real.log N) ^ 7 := by
      calc ∑ d ∈ Finset.Icc 1 D, tau d ^ 2
          ≤ ∑ d ∈ Finset.Icc 1 D, tau d ^ 3 := by
            refine Finset.sum_le_sum fun d hd => ?_
            have h1 := one_le_tau (Finset.mem_Icc.mp hd).1
            nlinarith only [h1]
        _ ≤ (D : ℝ) * (1 + Real.log N) ^ 7 := hτ3
    have hφ2 : ∑ d ∈ Finset.Icc 1 D, tau d ^ 2 / (Nat.totient d : ℝ) ≤ (1 + Real.log N) ^ 8 :=
      le_trans (sum_tau_sq_div_totient_log_le D) (pow_le_pow_left₀ hlogD_nn hlogD 8)
    have hyD : wDeep N ^ (2 * hDeep N + 1) * (D : ℝ) ≤ (N : ℝ) ^ (325 / 1000 : ℝ) := by
      calc wDeep N ^ (2 * hDeep N + 1) * (D : ℝ)
          ≤ (N : ℝ) ^ (5 / 1000 : ℝ) * (N : ℝ) ^ (32 / 100 : ℝ) :=
            mul_le_mul (wDeep_pow_le hN) hD_le_rpow (Nat.cast_nonneg D) (by positivity)
        _ = (N : ℝ) ^ (325 / 1000 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
    have hA1 : 2 * wDeep N ^ (2 * hDeep N + 1) * (∑ d ∈ Finset.Icc 1 D, tau d ^ 3) +
        3 * wDeep N ^ (2 * hDeep N + 1) * (∑ d ∈ Finset.Icc 1 D, tau d ^ 2) ≤
        5 * (N : ℝ) ^ (325 / 1000 : ℝ) * (1 + Real.log N) ^ 7 := by
      have hwy : 0 ≤ wDeep N ^ (2 * hDeep N + 1) :=
        real_pow_nonneg (by linarith only [two_le_wDeep hN]) _
      have h1 : wDeep N ^ (2 * hDeep N + 1) * (∑ d ∈ Finset.Icc 1 D, tau d ^ 3) ≤
          (N : ℝ) ^ (325 / 1000 : ℝ) * (1 + Real.log N) ^ 7 := by
        calc wDeep N ^ (2 * hDeep N + 1) * (∑ d ∈ Finset.Icc 1 D, tau d ^ 3)
            ≤ wDeep N ^ (2 * hDeep N + 1) * ((D : ℝ) * (1 + Real.log N) ^ 7) :=
              mul_le_mul_of_nonneg_left hτ3 hwy
          _ = (wDeep N ^ (2 * hDeep N + 1) * (D : ℝ)) * (1 + Real.log N) ^ 7 := by ring
          _ ≤ (N : ℝ) ^ (325 / 1000 : ℝ) * (1 + Real.log N) ^ 7 :=
              mul_le_mul_of_nonneg_right hyD (pow_nonneg hlogN_nn 7)
      have h2 : wDeep N ^ (2 * hDeep N + 1) * (∑ d ∈ Finset.Icc 1 D, tau d ^ 2) ≤
          (N : ℝ) ^ (325 / 1000 : ℝ) * (1 + Real.log N) ^ 7 := by
        calc wDeep N ^ (2 * hDeep N + 1) * (∑ d ∈ Finset.Icc 1 D, tau d ^ 2)
            ≤ wDeep N ^ (2 * hDeep N + 1) * ((D : ℝ) * (1 + Real.log N) ^ 7) :=
              mul_le_mul_of_nonneg_left hτ2 hwy
          _ = (wDeep N ^ (2 * hDeep N + 1) * (D : ℝ)) * (1 + Real.log N) ^ 7 := by ring
          _ ≤ (N : ℝ) ^ (325 / 1000 : ℝ) * (1 + Real.log N) ^ 7 :=
              mul_le_mul_of_nonneg_right hyD (pow_nonneg hlogN_nn 7)
      linarith only [h1, h2]
    have hB1 : ((t - A : ℕ) : ℝ) *
          ((Real.exp 1 * Real.log (1 + Real.log ⌊wDeep N⌋₊)) ^ (2 * hDeep N + 1) /
            ((2 * hDeep N + 1).factorial : ℝ)) *
          (2 * ∑ d ∈ Finset.Icc 1 D, tau d ^ 2 / (Nat.totient d : ℝ)) ≤
        2 * ((B - A : ℕ) : ℝ) * Real.exp (-(2 * (Real.log (Real.log N)) ^ 2)) *
          (1 + Real.log N) ^ 8 := by
      have hlen : ((t - A : ℕ) : ℝ) ≤ ((B - A : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le_sub_right ht_le A
      have hgap := bonf_gap_factor_le hN
      have hfl2 : (2 : ℝ) ≤ (⌊wDeep N⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (two_le_wDeep hN)
      have hgap_nn : 0 ≤ (Real.exp 1 * Real.log (1 + Real.log ⌊wDeep N⌋₊)) ^ (2 * hDeep N + 1) /
          ((2 * hDeep N + 1).factorial : ℝ) := by
        have h1 : 0 ≤ Real.log (1 + Real.log ⌊wDeep N⌋₊) :=
          Real.log_nonneg (by have := Real.log_nonneg (by linarith only [hfl2] : (1 : ℝ) ≤ ⌊wDeep N⌋₊); linarith)
        positivity
      have hprod1 : ((t - A : ℕ) : ℝ) *
            ((Real.exp 1 * Real.log (1 + Real.log ⌊wDeep N⌋₊)) ^ (2 * hDeep N + 1) /
              ((2 * hDeep N + 1).factorial : ℝ)) ≤
          ((B - A : ℕ) : ℝ) * Real.exp (-(2 * (Real.log (Real.log N)) ^ 2)) :=
        mul_le_mul hlen hgap hgap_nn (Nat.cast_nonneg _)
      have hprod2 := mul_le_mul hprod1 (mul_le_mul_of_nonneg_left hφ2 (by norm_num : (0 : ℝ) ≤ 2))
        (by positivity) (by positivity)
      linarith only [hprod2, show ((B - A : ℕ) : ℝ) * Real.exp (-(2 * (Real.log (Real.log N)) ^ 2)) *
        (2 * (1 + Real.log N) ^ 8) =
        2 * ((B - A : ℕ) : ℝ) * Real.exp (-(2 * (Real.log (Real.log N)) ^ 2)) * (1 + Real.log N) ^ 8 by ring]
    linarith only [hA1, hB1]
  have hres := abs_sum_mul_monotone_Ico_le hK hMnn hg_bd hg_mono hpart
  linarith only [hres, show 2 * K * M = 2 * K * deepColumn.F *
    (5 * (N : ℝ) ^ (325 / 1000 : ℝ) * (1 + Real.log N) ^ 7 +
     2 * ((B - A : ℕ) : ℝ) * Real.exp (-(2 * (Real.log (Real.log N)) ^ 2)) *
       (1 + Real.log N) ^ 8) by dsimp only [M]; ring]

/-! ### Type II bilinear box bound (conductor split at `R_cut = ⌊L^25000⌋`) -/

open Classical in
/-- Low-conductor helper (`2 ≤ r ≤ R_cut`) for `typeII_bilinear_box_bound`. -/
private theorem typeII_low_k_le {N D R_cut L_A L_B k : ℕ}
    (hN : deepColumn.N₀ ≤ N) (hR1 : 1 ≤ R_cut) (hRN : (R_cut : ℝ) ≤ (N : ℝ))
    {sA sB : Finset ℕ} {a b : ℕ → ℝ}
    (hLprod : (L_A : ℝ) * (L_B : ℝ) ≤ 2 ^ 14 * (N : ℝ))
    (hL1B : ∑ v ∈ sB, |b v| ≤ (L_B : ℝ) * (1 + Real.log N) ^ 10)
    (hLow : ∀ r ∈ Finset.Icc 2 R_cut, ∀ ψ : DirichletCharacter ℂ r, ψ.IsPrimitive →
      ‖charSum sA a k ψ‖ ≤
        (Nat.totient r : ℝ) * tau k * (L_A : ℝ) * (1 + Real.log N) ^ 20 *
          (Real.log N) ^ (-(80000 : ℝ))) :
    ∑ r ∈ Finset.Icc 2 R_cut, (tau r ^ 2 / (Nat.totient r : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
        ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖ ≤
    tau k * (2 ^ 14 * (N : ℝ)) * (R_cut : ℝ) ^ 2 * (1 + Real.log N) ^ 33 *
      (Real.log N) ^ (-(80000 : ℝ)) := by
  have _ := D
  have hLpos : 0 < Real.log N := lt_trans (by norm_num) (log_deep_gt_1000 hN)
  set L1 : ℝ := 1 + Real.log N with hL1_def
  set Lneg80 : ℝ := (Real.log N) ^ (-(80000 : ℝ)) with hLneg80_def
  have hL1_nn : 0 ≤ L1 := by rw [hL1_def]; linarith only [hLpos]
  have hLneg80_nn : 0 ≤ Lneg80 := Real.rpow_nonneg hLpos.le _
  have hB_norm : ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r),
      ‖charSum sB b k ψ‖ ≤ (L_B : ℝ) * L1 ^ 10 := fun r ψ => by
    unfold charSum
    refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun v _ => ?_) hL1B)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |if v.Coprime k then b v else 0| * ‖ψ v‖
        ≤ |b v| * 1 := mul_le_mul (by split_ifs <;> simp) (DirichletCharacter.norm_le_one ψ _)
          (norm_nonneg _) (abs_nonneg _)
      _ = |b v| := mul_one _
  have hr_bound : ∀ r ∈ Finset.Icc 2 R_cut,
      (tau r ^ 2 / (Nat.totient r : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
          ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖ ≤
      tau r ^ 2 * (R_cut : ℝ) * (tau k * (L_A : ℝ) * (L_B : ℝ) * L1 ^ 30 * Lneg80) := by
    intro r hr
    have hrpos : 0 < r := by have := (Finset.mem_Icc.mp hr).1; omega
    have hφpos : (0 : ℝ) < (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.2 hrpos
    have hφle : (Nat.totient r : ℝ) ≤ (R_cut : ℝ) :=
      by exact_mod_cast le_trans (Nat.totient_le r) (Finset.mem_Icc.mp hr).2
    have hcard : (((Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive)).card : ℝ) ≤
        (Nat.totient r : ℝ) := by
      have h1 := Finset.card_filter_le (Finset.univ : Finset (DirichletCharacter ℂ r)) (·.IsPrimitive)
      have h2 : (Finset.univ : Finset (DirichletCharacter ℂ r)).card = Nat.totient r := by
        have : NeZero r := ⟨hrpos.ne'⟩
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
        exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
      exact_mod_cast h1.trans_eq h2
    have hsum_ψ : ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
          ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖ ≤
        (Nat.totient r : ℝ) * ((Nat.totient r : ℝ) *
          (tau k * (L_A : ℝ) * (L_B : ℝ) * L1 ^ 30 * Lneg80)) := by
      calc ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖
          ≤ ∑ _ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
              ((Nat.totient r : ℝ) * tau k * (L_A : ℝ) * L1 ^ 20 * Lneg80) * ((L_B : ℝ) * L1 ^ 10) := by
            refine Finset.sum_le_sum fun ψ hψ => mul_le_mul
              (hLow r hr ψ (Finset.mem_filter.mp hψ).2) (hB_norm r ψ)
              (norm_nonneg _) (by unfold tau; positivity)
        _ = (((Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive)).card : ℝ) *
              ((Nat.totient r : ℝ) * (tau k * (L_A : ℝ) * (L_B : ℝ) * L1 ^ 30 * Lneg80)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; congr 1; ring
        _ ≤ (Nat.totient r : ℝ) * ((Nat.totient r : ℝ) *
              (tau k * (L_A : ℝ) * (L_B : ℝ) * L1 ^ 30 * Lneg80)) :=
            mul_le_mul_of_nonneg_right hcard (by unfold tau; positivity)
    calc (tau r ^ 2 / (Nat.totient r : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖
        ≤ (tau r ^ 2 / (Nat.totient r : ℝ)) *
            ((Nat.totient r : ℝ) * ((Nat.totient r : ℝ) *
              (tau k * (L_A : ℝ) * (L_B : ℝ) * L1 ^ 30 * Lneg80))) :=
          mul_le_mul_of_nonneg_left hsum_ψ (div_nonneg (sq_nonneg _) hφpos.le)
      _ = tau r ^ 2 * (Nat.totient r : ℝ) * (tau k * (L_A : ℝ) * (L_B : ℝ) * L1 ^ 30 * Lneg80) := by
          field_simp
      _ ≤ tau r ^ 2 * (R_cut : ℝ) * (tau k * (L_A : ℝ) * (L_B : ℝ) * L1 ^ 30 * Lneg80) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hφle (sq_nonneg _))
            (by unfold tau; positivity)
  have hτ2_R : ∑ r ∈ Finset.Icc 2 R_cut, tau r ^ 2 ≤ (R_cut : ℝ) * L1 ^ 3 := by
    have hsub : Finset.Icc 2 R_cut ⊆ Finset.Icc 1 R_cut := fun r hr =>
      Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hr).1; omega, (Finset.mem_Icc.mp hr).2⟩
    have hlogR : 1 + Real.log R_cut ≤ L1 := by
      rw [hL1_def]; linarith only [Real.log_le_log (by exact_mod_cast hR1 : (0 : ℝ) < R_cut) hRN]
    calc ∑ r ∈ Finset.Icc 2 R_cut, tau r ^ 2
        ≤ ∑ r ∈ Finset.Icc 1 R_cut, tau r ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ ≤ ∑ r ∈ Finset.Icc 1 R_cut, (divK 4 r : ℝ) :=
          Finset.sum_le_sum fun r _ => tau_pow_le_divK (by decide : 1 ≤ 2) r
      _ ≤ (R_cut : ℝ) * (1 + Real.log R_cut) ^ 3 := sum_divK_le 3 R_cut
      _ ≤ (R_cut : ℝ) * L1 ^ 3 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg R_cut; linarith) hlogR 3)
            (Nat.cast_nonneg _)
  calc ∑ r ∈ Finset.Icc 2 R_cut, (tau r ^ 2 / (Nat.totient r : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
          ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖
      ≤ ∑ r ∈ Finset.Icc 2 R_cut, tau r ^ 2 * (R_cut : ℝ) *
          (tau k * (L_A : ℝ) * (L_B : ℝ) * L1 ^ 30 * Lneg80) := Finset.sum_le_sum hr_bound
    _ = (∑ r ∈ Finset.Icc 2 R_cut, tau r ^ 2) * (R_cut : ℝ) *
          (tau k * ((L_A : ℝ) * (L_B : ℝ)) * L1 ^ 30 * Lneg80) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
    _ ≤ ((R_cut : ℝ) * L1 ^ 3) * (R_cut : ℝ) *
          (tau k * (2 ^ 14 * (N : ℝ)) * L1 ^ 30 * Lneg80) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hτ2_R (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLprod (by unfold tau; positivity)) (pow_nonneg hL1_nn 30)) hLneg80_nn)
          (by unfold tau; positivity) (by positivity)
    _ = tau k * (2 ^ 14 * (N : ℝ)) * (R_cut : ℝ) ^ 2 * L1 ^ 33 * Lneg80 := by ring

open Classical in
/-- High-conductor helper (`R_cut < r ≤ D`) for `typeII_bilinear_box_bound`. -/
private theorem typeII_high_k_le {N D R_cut M_A L_A M_B L_B k : ℕ}
    (hN : deepColumn.N₀ ≤ N) (hD : D = ⌊(N : ℝ) ^ (32 / 100 : ℝ)⌋₊)
    (hR1 : 1 ≤ R_cut) (hR_le_D : R_cut ≤ D)
    (hR_ge_half : (Real.log N) ^ (25000 : ℝ) / 2 ≤ (R_cut : ℝ))
    {sA sB : Finset ℕ} {a b : ℕ → ℝ}
    (hsA : sA ⊆ Finset.Ico M_A (M_A + L_A)) (hsB : sB ⊆ Finset.Ico M_B (M_B + L_B))
    (hLA_ub : (L_A : ℝ) ≤ 2 ^ 6 * (N : ℝ) ^ (69 / 100 : ℝ))
    (hLB_ub : (L_B : ℝ) ≤ 2 ^ 6 * (N : ℝ) ^ (69 / 100 : ℝ))
    (hLprod : (L_A : ℝ) * (L_B : ℝ) ≤ 2 ^ 14 * (N : ℝ))
    (hL2A : ∑ u ∈ sA, (a u) ^ 2 ≤ (L_A : ℝ) * (1 + Real.log N) ^ 40)
    (hL2B : ∑ v ∈ sB, (b v) ^ 2 ≤ (L_B : ℝ) * (1 + Real.log N) ^ 40) :
    ∑ r ∈ Finset.Ioc R_cut D, (tau r ^ 2 / (Nat.totient r : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
        ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖ ≤
    2 * WP57.divD 2 (1 / 100) * (1 + Real.log N) ^ 41 *
      (2 ^ 16 * (N : ℝ) / (Real.log N) ^ (24750 : ℝ) + 2 ^ 15 * (N : ℝ) ^ (86 / 100 : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 10) (le_trans deepN0_ge_ten hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast le_trans (by norm_num : 1 ≤ 10) (le_trans deepN0_ge_ten hN)
  have hLpos : 0 < Real.log N := lt_trans (by norm_num) (log_deep_gt_1000 hN)
  set L1 : ℝ := 1 + Real.log N with hL1_def
  have hL1_nn : 0 ≤ L1 := by rw [hL1_def]; linarith only [hLpos]
  set L25 : ℝ := (Real.log N) ^ (25000 : ℝ) with hL25_def
  set L24750 : ℝ := (Real.log N) ^ (24750 : ℝ) with hL24750_def
  have hL25_pos : 0 < L25 := Real.rpow_pos_of_pos hLpos _
  have hL24750_pos : 0 < L24750 := Real.rpow_pos_of_pos hLpos _
  have hD_le_rpow : (D : ℝ) ≤ (N : ℝ) ^ (32 / 100 : ℝ) := by rw [hD]; exact Nat.floor_le (by positivity)
  have hD_le_N : (D : ℝ) ≤ (N : ℝ) := by
    calc (D : ℝ) ≤ (N : ℝ) ^ (32 / 100 : ℝ) := hD_le_rpow
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hlog2D : ((Nat.log 2 D + 1 : ℕ) : ℝ) ≤ 2 * L1 := by
    have hDpos : 0 < D := lt_of_lt_of_le hR1 hR_le_D
    have h2 : (2 : ℝ) ^ (Nat.log 2 D) ≤ (D : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hDpos.ne'
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hnd : (Nat.log 2 D : ℝ) * Real.log 2 ≤ Real.log N := by
      have h3 : Real.log ((2 : ℝ) ^ Nat.log 2 D) ≤ Real.log N :=
        Real.log_le_log (by positivity) (le_trans h2 hD_le_N)
      rwa [Real.log_pow] at h3
    rw [hL1_def]; push_cast; nlinarith only [hlog2, hnd, hLpos]
  have hprod_sq : Real.sqrt (L_A : ℝ) * Real.sqrt (L_B : ℝ) ≤ 2 ^ 7 * Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    calc Real.sqrt ((L_A : ℝ) * (L_B : ℝ))
        ≤ Real.sqrt ((2 ^ 7) ^ 2 * (N : ℝ)) := by apply Real.sqrt_le_sqrt; linarith only [hLprod]
      _ = 2 ^ 7 * Real.sqrt (N : ℝ) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsqAB : Real.sqrt (∑ u ∈ sA, (a u) ^ 2) * Real.sqrt (∑ v ∈ sB, (b v) ^ 2) ≤
      2 ^ 7 * Real.sqrt (N : ℝ) * L1 ^ 40 := by
    have hA : Real.sqrt (∑ u ∈ sA, (a u) ^ 2) ≤ Real.sqrt (L_A : ℝ) * L1 ^ 20 := by
      calc Real.sqrt (∑ u ∈ sA, (a u) ^ 2)
          ≤ Real.sqrt ((L_A : ℝ) * (L1 ^ 20) ^ 2) := by
            apply Real.sqrt_le_sqrt; linarith only [hL2A, show (L_A : ℝ) * (L1 ^ 20) ^ 2 = (L_A : ℝ) * L1 ^ 40 by ring]
        _ = Real.sqrt (L_A : ℝ) * L1 ^ 20 := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (pow_nonneg hL1_nn 20)]
    have hB : Real.sqrt (∑ v ∈ sB, (b v) ^ 2) ≤ Real.sqrt (L_B : ℝ) * L1 ^ 20 := by
      calc Real.sqrt (∑ v ∈ sB, (b v) ^ 2)
          ≤ Real.sqrt ((L_B : ℝ) * (L1 ^ 20) ^ 2) := by
            apply Real.sqrt_le_sqrt; linarith only [hL2B, show (L_B : ℝ) * (L1 ^ 20) ^ 2 = (L_B : ℝ) * L1 ^ 40 by ring]
        _ = Real.sqrt (L_B : ℝ) * L1 ^ 20 := by rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (pow_nonneg hL1_nn 20)]
    calc Real.sqrt (∑ u ∈ sA, (a u) ^ 2) * Real.sqrt (∑ v ∈ sB, (b v) ^ 2)
        ≤ (Real.sqrt (L_A : ℝ) * L1 ^ 20) * (Real.sqrt (L_B : ℝ) * L1 ^ 20) :=
          mul_le_mul hA hB (Real.sqrt_nonneg _) (by positivity)
      _ = (Real.sqrt (L_A : ℝ) * Real.sqrt (L_B : ℝ)) * L1 ^ 40 := by ring
      _ ≤ (2 ^ 7 * Real.sqrt (N : ℝ)) * L1 ^ 40 := mul_le_mul_of_nonneg_right hprod_sq (pow_nonneg hL1_nn 40)
  have hls := highConductors_ls_bound (R_cut := R_cut) (D := D) (k := k)
    hR1 hR_le_D hsA hsB a b (e_tau := 1 / 100) (by norm_num) (by norm_num)
  have hdivD_nn : 0 ≤ WP57.divD 2 (1 / 100) := (divD_pos (by norm_num) (by norm_num)).le
  have hRpow : L24750 / 2 ≤ (R_cut : ℝ) ^ (1 - (1 / 100 : ℝ)) := by
    have h2le : (2 : ℝ) ^ (99 / 100 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (99 / 100 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h1 : (L25 / 2) ^ (99 / 100 : ℝ) ≤ (R_cut : ℝ) ^ (99 / 100 : ℝ) :=
      Real.rpow_le_rpow (div_nonneg hL25_pos.le (by norm_num)) hR_ge_half (by norm_num)
    have h2 : (L25 / 2) ^ (99 / 100 : ℝ) = L24750 / (2 : ℝ) ^ (99 / 100 : ℝ) := by
      rw [Real.div_rpow hL25_pos.le (by norm_num), hL25_def, hL24750_def, ← Real.rpow_mul hLpos.le]
      congr 1; congr 1; norm_num
    have h3 : L24750 / 2 ≤ L24750 / (2 : ℝ) ^ (99 / 100 : ℝ) :=
      div_le_div_of_nonneg_left hL24750_pos.le (Real.rpow_pos_of_pos (by norm_num) _) h2le
    rw [show (1 - (1 / 100 : ℝ)) = 99 / 100 by norm_num]; linarith only [h1, h2, h3]
  set Br : ℝ := 2 * Real.sqrt (L_A : ℝ) * Real.sqrt (L_B : ℝ) / (R_cut : ℝ) ^ (1 - (1 / 100 : ℝ)) +
    4 * (D : ℝ) ^ (1 / 100 : ℝ) * (Real.sqrt (L_A : ℝ) + Real.sqrt (L_B : ℝ)) +
    8 * (D : ℝ) ^ (1 + (1 / 100 : ℝ)) with hBr_def
  have hBr_nn : 0 ≤ Br := by rw [hBr_def]; positivity
  have hBr_mul : Br * (2 ^ 7 * Real.sqrt (N : ℝ)) ≤
      2 ^ 16 * (N : ℝ) / L24750 + 2 ^ 15 * (N : ℝ) ^ (86 / 100 : ℝ) := by
    have hT1 : 2 * Real.sqrt (L_A : ℝ) * Real.sqrt (L_B : ℝ) / (R_cut : ℝ) ^ (1 - (1 / 100 : ℝ)) *
          (2 ^ 7 * Real.sqrt (N : ℝ)) ≤ 2 ^ 16 * (N : ℝ) / L24750 := by
      have h1 : 2 * Real.sqrt (L_A : ℝ) * Real.sqrt (L_B : ℝ) ≤ 2 ^ 8 * Real.sqrt (N : ℝ) := by linarith only [hprod_sq]
      have h2 := div_le_div₀ (by positivity) h1 (div_pos hL24750_pos (by norm_num)) hRpow
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 2 ^ 7 * Real.sqrt (N : ℝ) by positivity)
      have h4 : 2 ^ 8 * Real.sqrt (N : ℝ) / (L24750 / 2) * (2 ^ 7 * Real.sqrt (N : ℝ)) = 2 ^ 16 * (N : ℝ) / L24750 := by
        have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
        have hne : L24750 ≠ 0 := hL24750_pos.ne'
        field_simp; nlinarith only [hsq]
      linarith only [h3, h4]
    have hDe : (D : ℝ) ^ (1 / 100 : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hD_le_N (by norm_num)
    have hsq_aux : ∀ L : ℕ, (L : ℝ) ≤ 2 ^ 6 * (N : ℝ) ^ (69 / 100 : ℝ) →
        Real.sqrt (L : ℝ) ≤ 2 ^ 3 * (N : ℝ) ^ (345 / 1000 : ℝ) := fun L hL => by
      calc Real.sqrt (L : ℝ) ≤ Real.sqrt (2 ^ 6 * (N : ℝ) ^ (69 / 100 : ℝ)) := Real.sqrt_le_sqrt hL
        _ = 2 ^ 3 * (N : ℝ) ^ (345 / 1000 : ℝ) := by
            rw [Real.sqrt_mul (by positivity),
              show Real.sqrt ((2 : ℝ) ^ 6) = 2 ^ 3 by
                rw [show (2 : ℝ) ^ 6 = ((2 : ℝ) ^ 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
              Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; norm_num
    have hsqA := hsq_aux L_A hLA_ub
    have hsqB := hsq_aux L_B hLB_ub
    have hD1e : (D : ℝ) ^ (1 + (1 / 100 : ℝ)) ≤ (N : ℝ) ^ (33 / 100 : ℝ) := by
      calc (D : ℝ) ^ (1 + (1 / 100 : ℝ))
          ≤ ((N : ℝ) ^ (32 / 100 : ℝ)) ^ (1 + (1 / 100 : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hD_le_rpow (by norm_num)
        _ = (N : ℝ) ^ (3232 / 10000 : ℝ) := by rw [← Real.rpow_mul hNpos.le]; norm_num
        _ ≤ (N : ℝ) ^ (33 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hp1 : (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (345 / 1000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (86 / 100 : ℝ) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hp2 : (N : ℝ) ^ (33 / 100 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (86 / 100 : ℝ) := by
      rw [← Real.rpow_add hNpos]; exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have hsum1 : 4 * (D : ℝ) ^ (1 / 100 : ℝ) * (Real.sqrt (L_A : ℝ) + Real.sqrt (L_B : ℝ)) *
          (2 ^ 7 * Real.sqrt (N : ℝ)) ≤ 2 ^ 13 * (N : ℝ) ^ (86 / 100 : ℝ) := by
      rw [Real.sqrt_eq_rpow (N : ℝ)]
      calc 4 * (D : ℝ) ^ (1 / 100 : ℝ) * (Real.sqrt (L_A : ℝ) + Real.sqrt (L_B : ℝ)) * (2 ^ 7 * (N : ℝ) ^ (1 / 2 : ℝ))
          ≤ 4 * (N : ℝ) ^ (1 / 100 : ℝ) * (2 ^ 4 * (N : ℝ) ^ (345 / 1000 : ℝ)) * (2 ^ 7 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hDe (by norm_num))
              (by linarith only [hsqA, hsqB]) (by positivity) (by positivity)) (by positivity)
        _ = 2 ^ 13 * ((N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (345 / 1000 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ ≤ 2 ^ 13 * (N : ℝ) ^ (86 / 100 : ℝ) := mul_le_mul_of_nonneg_left hp1 (by norm_num)
    have hsum2 : 8 * (D : ℝ) ^ (1 + (1 / 100 : ℝ)) * (2 ^ 7 * Real.sqrt (N : ℝ)) ≤ 2 ^ 10 * (N : ℝ) ^ (86 / 100 : ℝ) := by
      rw [Real.sqrt_eq_rpow (N : ℝ)]
      calc 8 * (D : ℝ) ^ (1 + (1 / 100 : ℝ)) * (2 ^ 7 * (N : ℝ) ^ (1 / 2 : ℝ))
          ≤ 8 * (N : ℝ) ^ (33 / 100 : ℝ) * (2 ^ 7 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD1e (by norm_num)) (by positivity)
        _ = 2 ^ 10 * ((N : ℝ) ^ (33 / 100 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ ≤ 2 ^ 10 * (N : ℝ) ^ (86 / 100 : ℝ) := mul_le_mul_of_nonneg_left hp2 (by norm_num)
    have hN86 : 0 ≤ (N : ℝ) ^ (86 / 100 : ℝ) := by positivity
    rw [hBr_def]; linarith only [hT1, hsum1, hsum2, hN86]
  calc ∑ r ∈ Finset.Ioc R_cut D, (tau r ^ 2 / (Nat.totient r : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
          ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖
      ≤ ((Nat.log 2 D + 1 : ℕ) : ℝ) * WP57.divD 2 (1 / 100) * Br *
          (Real.sqrt (∑ u ∈ sA, (a u) ^ 2) * Real.sqrt (∑ v ∈ sB, (b v) ^ 2)) := by
        linarith only [hls, show ((Nat.log 2 D + 1 : ℕ) : ℝ) * WP57.divD 2 (1 / 100) * Br *
          Real.sqrt (∑ u ∈ sA, (a u) ^ 2) * Real.sqrt (∑ v ∈ sB, (b v) ^ 2) =
          ((Nat.log 2 D + 1 : ℕ) : ℝ) * WP57.divD 2 (1 / 100) * Br *
          (Real.sqrt (∑ u ∈ sA, (a u) ^ 2) * Real.sqrt (∑ v ∈ sB, (b v) ^ 2)) by ring]
    _ ≤ (2 * L1) * WP57.divD 2 (1 / 100) * (Br * (2 ^ 7 * Real.sqrt (N : ℝ) * L1 ^ 40)) := by
        have hm1 := mul_le_mul_of_nonneg_right hlog2D hdivD_nn
        have hm2 := mul_le_mul hm1 (mul_le_mul_of_nonneg_left hsqAB hBr_nn) (by positivity) (by positivity)
        linarith only [hm2]
    _ = 2 * WP57.divD 2 (1 / 100) * L1 ^ 41 * (Br * (2 ^ 7 * Real.sqrt (N : ℝ))) := by ring
    _ ≤ 2 * WP57.divD 2 (1 / 100) * L1 ^ 41 * (2 ^ 16 * (N : ℝ) / L24750 + 2 ^ 15 * (N : ℝ) ^ (86 / 100 : ℝ)) :=
        mul_le_mul_of_nonneg_left hBr_mul (by positivity)

/-- Final numerical domination helper for `typeII_bilinear_box_bound`. -/
private theorem typeII_terms_dom {N : ℕ} {F : ℝ}
    (hN : deepColumn.N₀ ≤ N) (hFpos : 0 < F) (hlogF : Real.log F ≤ (E 2 13008 : ℝ)) :
    F * 2 ^ 14 * (N : ℝ) * (1 + Real.log N) ^ 49 / (Real.log N) ^ (30000 : ℝ) +
    F * 2 ^ 17 * WP57.divD 2 (1 / 100) * (N : ℝ) * (1 + Real.log N) ^ 49 / (Real.log N) ^ (24750 : ℝ) +
    F * 2 ^ 16 * WP57.divD 2 (1 / 100) * (N : ℝ) ^ (86 / 100 : ℝ) * (1 + Real.log N) ^ 49 ≤
      (N : ℝ) / (Real.log N) ^ (20000 : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 10) (le_trans deepN0_ge_ten hN)
  have hLpos : 0 < Real.log N := lt_trans (by norm_num) (log_deep_gt_1000 hN)
  set L1 : ℝ := 1 + Real.log N with hL1_def
  have hL1_nn : 0 ≤ L1 := by rw [hL1_def]; linarith only [hLpos]
  set L24750 : ℝ := (Real.log N) ^ (24750 : ℝ) with hL24750_def
  set L20 : ℝ := (Real.log N) ^ (20000 : ℝ) with hL20_def
  set L30 : ℝ := (Real.log N) ^ (30000 : ℝ) with hL30_def
  set L10 : ℝ := (Real.log N) ^ (10000 : ℝ) with hL10_def
  set L4750 : ℝ := (Real.log N) ^ (4750 : ℝ) with hL4750_def
  have hL24750_pos : 0 < L24750 := Real.rpow_pos_of_pos hLpos _
  have hL20_pos : 0 < L20 := Real.rpow_pos_of_pos hLpos _
  have hL30_pos : 0 < L30 := Real.rpow_pos_of_pos hLpos _
  have hlogD2 : Real.log (WP57.divD 2 (1 / 100)) ≤ (E 2 13000 : ℝ) := by
    refine log_divD_le_E2_13000 (by norm_num) (by norm_num) ?_ (by norm_num)
    have h100 : (100 : ℝ) ≤ (E 1 330 : ℝ) := by
      have : 100 ≤ E 1 330 := by
        rw [E_one]; exact le_trans (by norm_num : 100 ≤ 10 ^ 2) (nat_pow_le_ten_pow (by omega))
      exact_mod_cast this
    exact one_div_le_one_div_of_le (by norm_num) h100
  have hdivD_pos : 0 < WP57.divD 2 (1 / 100) := divD_pos (by norm_num) (by norm_num)
  have hE2_add : (E 2 13008 : ℝ) + (E 2 13000 : ℝ) + 100 ≤ (E 2 13015 : ℝ) := by
    have h1 : E 2 13008 ≤ E 2 13014 := (E_strictMono 2 (by omega)).le
    have h2 : E 2 13000 ≤ E 2 13014 := (E_strictMono 2 (by omega)).le
    have h3 : 100 ≤ E 2 13014 := le_trans (by rw [E_one]; norm_num : 100 ≤ E 1 2)
      (le_trans (E_mono_index (by norm_num) 2) (E_strictMono 2 (by omega)).le)
    have h4 : 3 * E 2 13014 ≤ E 2 13015 := by
      have hk : 1 < 10 ^ 13014 := lt_of_lt_of_le (by norm_num : 1 < 10 ^ 1) (nat_pow_le_ten_pow (by omega))
      have hlt := E2_mul_pow_lt_E2_succ hk
      have h310 : 3 * E 2 13014 ≤ E 2 13014 * 10 ^ 1 := by omega
      exact le_trans h310 hlt.le
    have hnat : E 2 13008 + E 2 13000 + 100 ≤ E 2 13015 := by omega
    exact_mod_cast hnat
  have hC_log : Real.log (3 * F * 2 ^ 17 * WP57.divD 2 (1 / 100)) ≤ (E 2 13015 : ℝ) := by
    set c17 : ℝ := (3 : ℝ) * 2 ^ 17
    have h217 : Real.log c17 ≤ 100 := by
      have hle : c17 ≤ Real.exp 100 := by
        have h1 : c17 ≤ 10 ^ 6 := by dsimp only [c17]; norm_num
        have h2 : (10 : ℝ) ^ 6 ≤ Real.exp 100 := by
          have he : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
          have h100 : Real.exp 100 = Real.exp 1 ^ 100 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h100]
          have hp := pow_le_pow_left₀ (by norm_num) he 100
          have h220 : (10 : ℝ) ^ 6 ≤ (2 : ℝ) ^ 20 := by norm_num
          have h20 : (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ 100 := pow_le_pow_right₀ (by norm_num) (by omega)
          linarith only [h220, h20, hp]
        linarith only [h1, h2]
      exact (Real.log_le_iff_le_exp (by dsimp only [c17]; norm_num)).mpr hle
    have hrew : 3 * F * 2 ^ 17 * WP57.divD 2 (1 / 100) = F * WP57.divD 2 (1 / 100) * c17 := by
      dsimp only [c17]; ring
    rw [hrew, Real.log_mul (by positivity) (by dsimp only [c17]; norm_num),
      Real.log_mul hFpos.ne' hdivD_pos.ne']
    exact le_trans (add_le_add (add_le_add hlogF hlogD2) h217) hE2_add
  have hC1_log : Real.log (3 * F * 2 ^ 14) ≤ (E 2 13015 : ℝ) := by
    have hle : 3 * F * 2 ^ 14 ≤ 3 * F * 2 ^ 17 * WP57.divD 2 (1 / 100) := by
      have hd1 : 1 ≤ WP57.divD 2 (1 / 100) := by
        have := WP57.tau_rpow_le (c := 2) (e := 1 / 100) (by norm_num) (by norm_num) (by decide : 1 ≠ 0)
        simp only [tau, Nat.divisors_one, Finset.card_singleton, Nat.cast_one, Real.one_rpow, mul_one] at this
        exact this
      have h2le : (2 : ℝ) ^ 14 ≤ (2 : ℝ) ^ 17 * WP57.divD 2 (1 / 100) := by nlinarith only [hd1]
      nlinarith only [h2le, hFpos]
    exact le_trans (Real.log_le_log (by positivity) hle) hC_log
  have hDom1 : 3 * F * 2 ^ 14 * L1 ^ 49 ≤ L10 := by
    obtain ⟨m10, hm10⟩ : ∃ m : ℕ, m = 10000 := ⟨10000, rfl⟩
    have hcast : L10 = (Real.log N) ^ m10 := by rw [hL10_def, ← Real.rpow_natCast, hm10]; norm_num
    rw [hcast, hL1_def]
    exact deep_log_dominates hN (by positivity) hC1_log (by omega) (by norm_num)
  have hBnd1 : F * 2 ^ 14 * (N : ℝ) * L1 ^ 49 / L30 ≤ (N : ℝ) / (3 * L20) := by
    rw [div_le_div_iff₀ hL30_pos (by positivity)]
    have h30 : L30 = L10 * L20 := by rw [hL30_def, hL10_def, hL20_def, ← Real.rpow_add hLpos]; norm_num
    rw [h30]
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDom1 hNpos.le) hL20_pos.le
    linarith only [hm]
  have hDom2 : 3 * F * 2 ^ 17 * WP57.divD 2 (1 / 100) * L1 ^ 49 ≤ L4750 := by
    obtain ⟨m47, hm47⟩ : ∃ m : ℕ, m = 4750 := ⟨4750, rfl⟩
    have hcast : L4750 = (Real.log N) ^ m47 := by rw [hL4750_def, ← Real.rpow_natCast, hm47]; norm_num
    rw [hcast, hL1_def]
    exact deep_log_dominates hN (by positivity) hC_log (by omega) (by norm_num)
  have hBnd2 : F * 2 ^ 17 * WP57.divD 2 (1 / 100) * (N : ℝ) * L1 ^ 49 / L24750 ≤ (N : ℝ) / (3 * L20) := by
    rw [div_le_div_iff₀ hL24750_pos (by positivity)]
    have h24 : L24750 = L4750 * L20 := by rw [hL24750_def, hL4750_def, hL20_def, ← Real.rpow_add hLpos]; norm_num
    rw [h24]
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDom2 hNpos.le) hL20_pos.le
    linarith only [hm]
  obtain ⟨m20049, hm20049⟩ : ∃ m : ℕ, m = 20049 := ⟨20049, rfl⟩
  obtain ⟨m20000, hm20000⟩ : ∃ m : ℕ, m = 20000 := ⟨20000, rfl⟩
  have hDom3 : 3 * F * 2 ^ 17 * WP57.divD 2 (1 / 100) * L1 ^ m20049 ≤ (N : ℝ) ^ (14 / 100 : ℝ) := by
    rw [hL1_def]
    refine deep_rpow_dominates hN (by positivity) hC_log (by omega) ?_
    have h10 : (10 : ℝ) ≤ (E 1 330 : ℝ) := by
      have : 10 ≤ E 1 330 := by
        rw [E_one]; exact le_trans (by norm_num : 10 ≤ 10 ^ 1) (nat_pow_le_ten_pow (by omega))
      exact_mod_cast this
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10) h10
    linarith only [this]
  have hBnd3 : F * 2 ^ 16 * WP57.divD 2 (1 / 100) * (N : ℝ) ^ (86 / 100 : ℝ) * L1 ^ 49 ≤ (N : ℝ) / (3 * L20) := by
    rw [le_div_iff₀ (by positivity)]
    have hL20_le : L20 ≤ L1 ^ m20000 := by
      have hcast : L20 = (Real.log N) ^ m20000 := by rw [hL20_def, ← Real.rpow_natCast, hm20000]; norm_num
      rw [hcast, hL1_def]; exact pow_le_pow_left₀ hLpos.le (by linarith) m20000
    have hN14 : (N : ℝ) ^ (14 / 100 : ℝ) * (N : ℝ) ^ (86 / 100 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    set L1_20049 : ℝ := L1 ^ m20049 with hL1_20049_def
    have h1 : L1 ^ 49 * L20 ≤ L1_20049 := by
      rw [hL1_20049_def, show m20049 = 49 + m20000 by omega, pow_add]
      exact mul_le_mul_of_nonneg_left hL20_le (pow_nonneg hL1_nn 49)
    have h2 : F * 2 ^ 16 * WP57.divD 2 (1 / 100) * 3 ≤ 3 * F * 2 ^ 17 * WP57.divD 2 (1 / 100) := by
      have : 0 ≤ F * WP57.divD 2 (1 / 100) := by positivity
      linarith only [this]
    have h3 := mul_le_mul h2 h1 (mul_nonneg (pow_nonneg hL1_nn 49) hL20_pos.le) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (N : ℝ) ^ (86 / 100 : ℝ) by positivity)
    have h5 := mul_le_mul_of_nonneg_right hDom3 (show 0 ≤ (N : ℝ) ^ (86 / 100 : ℝ) by positivity)
    linarith only [h4, h5, hN14, show F * 2 ^ 16 * WP57.divD 2 (1 / 100) * (N : ℝ) ^ (86 / 100 : ℝ) *
      L1 ^ 49 * (3 * L20) = F * 2 ^ 16 * WP57.divD 2 (1 / 100) * 3 * (L1 ^ 49 * L20) * (N : ℝ) ^ (86 / 100 : ℝ) by ring]
  have hthird : (N : ℝ) / (3 * L20) + (N : ℝ) / (3 * L20) + (N : ℝ) / (3 * L20) = (N : ℝ) / L20 := by ring
  linarith only [hBnd1, hBnd2, hBnd3, hthird]

open Classical in
/-- **Type II bilinear box bound** for `CaseOne`: splits conductors at `R_cut = ⌊(log N)^25000⌋₊`,
bounding low conductors (`2 ≤ r ≤ R_cut`) via `hLow` (from `RoughSWLemma`) and high conductors
(`R_cut < r ≤ D`) via `highConductors_ls_bound` (`BilinearLS.lean`). -/
theorem typeII_bilinear_box_bound {N D M_A L_A M_B L_B : ℕ} {F : ℝ}
    (hN : deepColumn.N₀ ≤ N) (hD : D = ⌊(N : ℝ) ^ (32 / 100 : ℝ)⌋₊)
    (hFpos : 0 < F) (hlogF : Real.log F ≤ (E 2 13008 : ℝ))
    {lam a b : ℕ → ℝ} (hlam : ∀ d, |lam d| ≤ F * tau d ^ 2)
    {sA sB : Finset ℕ}
    (hsA : sA ⊆ Finset.Ico M_A (M_A + L_A)) (hsB : sB ⊆ Finset.Ico M_B (M_B + L_B))
    (hLA_ub : (L_A : ℝ) ≤ 2 ^ 6 * (N : ℝ) ^ (69 / 100 : ℝ))
    (hLB_ub : (L_B : ℝ) ≤ 2 ^ 6 * (N : ℝ) ^ (69 / 100 : ℝ))
    (hLprod : (L_A : ℝ) * (L_B : ℝ) ≤ 2 ^ 14 * (N : ℝ))
    (hL2A : ∑ u ∈ sA, (a u) ^ 2 ≤ (L_A : ℝ) * (1 + Real.log N) ^ 40)
    (hL2B : ∑ v ∈ sB, (b v) ^ 2 ≤ (L_B : ℝ) * (1 + Real.log N) ^ 40)
    (hL1B : ∑ v ∈ sB, |b v| ≤ (L_B : ℝ) * (1 + Real.log N) ^ 10)
    (hLow : ∀ k ∈ Finset.Icc 1 D, ∀ r ∈ Finset.Icc 2 ⌊(Real.log N) ^ (25000 : ℝ)⌋₊,
      ∀ ψ : DirichletCharacter ℂ r, ψ.IsPrimitive →
        ‖charSum sA a k ψ‖ ≤
          (Nat.totient r : ℝ) * tau k * (L_A : ℝ) * (1 + Real.log N) ^ 20 *
            (Real.log N) ^ (-(80000 : ℝ))) :
    |bilinearError N D lam sA sB a b| ≤ (N : ℝ) / (Real.log N) ^ (20000 : ℝ) := by
  have hFnn : 0 ≤ F := hFpos.le
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 10) (le_trans deepN0_ge_ten hN)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast le_trans (by norm_num : 1 ≤ 10) (le_trans deepN0_ge_ten hN)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  have hL1 : (1 : ℝ) ≤ Real.log N := by linarith only [hL1000]
  set L1 : ℝ := 1 + Real.log N with hL1_def
  have hL1_nn : 0 ≤ L1 := by rw [hL1_def]; linarith only [hLpos]
  have hD_le_rpow : (D : ℝ) ≤ (N : ℝ) ^ (32 / 100 : ℝ) := by rw [hD]; exact Nat.floor_le (by positivity)
  have hD_le_N : (D : ℝ) ≤ (N : ℝ) := by
    calc (D : ℝ) ≤ (N : ℝ) ^ (32 / 100 : ℝ) := hD_le_rpow
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hlogD : 1 + Real.log D ≤ L1 := by
    rw [hL1_def]
    rcases Nat.eq_zero_or_pos D with rfl | hDpos
    · simp; exact Real.log_natCast_nonneg N
    · linarith only [Real.log_le_log (by exact_mod_cast hDpos) hD_le_N]
  have hlogD_nn : 0 ≤ 1 + Real.log D := by have := Real.log_natCast_nonneg D; linarith
  set L25 : ℝ := (Real.log N) ^ (25000 : ℝ) with hL25_def
  set L24750 : ℝ := (Real.log N) ^ (24750 : ℝ) with hL24750_def
  set L30 : ℝ := (Real.log N) ^ (30000 : ℝ) with hL30_def
  set L50 : ℝ := (Real.log N) ^ (50000 : ℝ) with hL50_def
  set L80 : ℝ := (Real.log N) ^ (80000 : ℝ) with hL80_def
  set Lneg80 : ℝ := (Real.log N) ^ (-(80000 : ℝ)) with hLneg80_def
  have hL25_pos : 0 < L25 := Real.rpow_pos_of_pos hLpos _
  have hL24750_pos : 0 < L24750 := Real.rpow_pos_of_pos hLpos _
  have hL30_pos : 0 < L30 := Real.rpow_pos_of_pos hLpos _
  have hL50_pos : 0 < L50 := Real.rpow_pos_of_pos hLpos _
  have hL80_pos : 0 < L80 := Real.rpow_pos_of_pos hLpos _
  have hLneg80_pos : 0 < Lneg80 := Real.rpow_pos_of_pos hLpos _
  set R_cut := ⌊L25⌋₊
  have hL25_ge2 : (2 : ℝ) ≤ L25 := by
    calc (2 : ℝ) ≤ (Real.log N) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith only [hL1000]
      _ ≤ L25 := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hR_ge_half : L25 / 2 ≤ (R_cut : ℝ) := by
    have hlt := Nat.lt_floor_add_one L25; linarith only [hlt, hL25_ge2]
  have hR1 : 1 ≤ R_cut := by
    have h1 : (1 : ℝ) ≤ (R_cut : ℝ) := by linarith only [hR_ge_half, hL25_ge2]
    exact_mod_cast h1
  have hR_le_D : R_cut ≤ D := by
    obtain ⟨m25, hm25⟩ : ∃ m : ℕ, m = 25000 := ⟨25000, rfl⟩
    have hdom : (1 : ℝ) * (1 + Real.log N) ^ m25 ≤ (N : ℝ) ^ (32 / 100 : ℝ) := by
      refine deep_rpow_dominates hN one_pos (by rw [Real.log_one]; exact Nat.cast_nonneg _)
        (by rw [hm25]; norm_num) ?_
      have h4 : (4 : ℝ) ≤ (E 1 330 : ℝ) := by
        have : 4 ≤ E 1 330 := by
          rw [E_one]; exact le_trans (by norm_num : 4 ≤ 10 ^ 1) (nat_pow_le_ten_pow (by omega))
        exact_mod_cast this
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) h4
      linarith only [this]
    have hpow : L25 ≤ (N : ℝ) ^ (32 / 100 : ℝ) := by
      have hcast : L25 = (Real.log N) ^ m25 := by rw [hL25_def, ← Real.rpow_natCast, hm25]; norm_num
      have h1 : (Real.log N) ^ m25 ≤ (1 + Real.log N) ^ m25 := pow_le_pow_left₀ hLpos.le (by linarith) m25
      rw [hcast]; linarith only [h1, hdom]
    rw [hD]; exact Nat.floor_mono hpow
  have hR_le_N : (R_cut : ℝ) ≤ (N : ℝ) := le_trans (by exact_mod_cast hR_le_D) hD_le_N
  have hcond := bilinearError_le_conductor_sum (N := N) (D := D) hFnn hlam sA sB a b
  have hsum_k_low : ∑ k ∈ Finset.Icc 1 D, (tau k ^ 2 / (Nat.totient k : ℝ)) * tau k ≤ L1 ^ 16 := by
    have heq : ∑ k ∈ Finset.Icc 1 D, (tau k ^ 2 / (Nat.totient k : ℝ)) * tau k =
        ∑ k ∈ Finset.Icc 1 D, tau k ^ 3 / (Nat.totient k : ℝ) := Finset.sum_congr rfl fun k _ => by ring
    rw [heq]; exact le_trans (sum_tau_cube_div_totient_log_le D) (pow_le_pow_left₀ hlogD_nn hlogD 16)
  have hsum_k_high : ∑ k ∈ Finset.Icc 1 D, tau k ^ 2 / (Nat.totient k : ℝ) ≤ L1 ^ 8 :=
    le_trans (sum_tau_sq_div_totient_log_le D) (pow_le_pow_left₀ hlogD_nn hlogD 8)
  have hR_ub : (R_cut : ℝ) ≤ L25 := Nat.floor_le hL25_pos.le
  have hR2_L : (R_cut : ℝ) ^ 2 * Lneg80 ≤ 1 / L30 := by
    have hsq : (R_cut : ℝ) ^ 2 ≤ L50 := by
      have h1 : (R_cut : ℝ) ^ 2 ≤ L25 ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR_ub 2
      have h2 : L25 ^ 2 = L50 := by rw [hL25_def, hL50_def, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num
      rwa [h2] at h1
    have hrp : Lneg80 = 1 / L80 := by rw [hLneg80_def, hL80_def, Real.rpow_neg hLpos.le, one_div]
    have h80 : L80 = L50 * L30 := by rw [hL80_def, hL50_def, hL30_def, ← Real.rpow_add hLpos]; norm_num
    rw [hrp]
    calc (R_cut : ℝ) ^ 2 * (1 / L80) ≤ L50 * (1 / L80) := mul_le_mul_of_nonneg_right hsq (div_nonneg zero_le_one hL80_pos.le)
      _ = 1 / L30 := by rw [h80]; have := hL50_pos.ne'; have := hL30_pos.ne'; field_simp
  have hsplit_sum : ∑ k ∈ Finset.Icc 1 D, (tau k ^ 2 / (Nat.totient k : ℝ)) *
        ∑ r ∈ Finset.Icc 2 D, (tau r ^ 2 / (Nat.totient r : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖ ≤
      L1 ^ 16 * ((2 ^ 14 * (N : ℝ)) * (R_cut : ℝ) ^ 2 * L1 ^ 33 * Lneg80) +
      L1 ^ 8 * (2 * WP57.divD 2 (1 / 100) * L1 ^ 41 * (2 ^ 16 * (N : ℝ) / L24750 + 2 ^ 15 * (N : ℝ) ^ (86 / 100 : ℝ))) := by
    have hunion : Finset.Icc 2 D = Finset.Icc 2 R_cut ∪ Finset.Ioc R_cut D := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 2 R_cut) (Finset.Ioc R_cut D) := by
      rw [Finset.disjoint_left]; intro r h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    have hpt : ∀ k ∈ Finset.Icc 1 D,
        (tau k ^ 2 / (Nat.totient k : ℝ)) *
          ∑ r ∈ Finset.Icc 2 D, (tau r ^ 2 / (Nat.totient r : ℝ)) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
              ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖ ≤
        ((tau k ^ 2 / (Nat.totient k : ℝ)) * tau k) * ((2 ^ 14 * (N : ℝ)) * (R_cut : ℝ) ^ 2 * L1 ^ 33 * Lneg80) +
        (tau k ^ 2 / (Nat.totient k : ℝ)) *
          (2 * WP57.divD 2 (1 / 100) * L1 ^ 41 * (2 ^ 16 * (N : ℝ) / L24750 + 2 ^ 15 * (N : ℝ) ^ (86 / 100 : ℝ))) := by
      intro k hk
      rw [hunion, Finset.sum_union hdisj, mul_add]
      have hlo := typeII_low_k_le (D := D) hN hR1 hR_le_N hLprod hL1B (hLow k hk)
      have hhi := typeII_high_k_le (k := k) hN hD hR1 hR_le_D hR_ge_half hsA hsB hLA_ub hLB_ub hLprod hL2A hL2B
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left hhi (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)))
      have hm := mul_le_mul_of_nonneg_left hlo (div_nonneg (sq_nonneg (tau k)) (Nat.cast_nonneg (Nat.totient k)))
      linarith only [hm]
    calc ∑ k ∈ Finset.Icc 1 D, _
        ≤ ∑ k ∈ Finset.Icc 1 D, (((tau k ^ 2 / (Nat.totient k : ℝ)) * tau k) *
            ((2 ^ 14 * (N : ℝ)) * (R_cut : ℝ) ^ 2 * L1 ^ 33 * Lneg80) +
          (tau k ^ 2 / (Nat.totient k : ℝ)) *
            (2 * WP57.divD 2 (1 / 100) * L1 ^ 41 * (2 ^ 16 * (N : ℝ) / L24750 + 2 ^ 15 * (N : ℝ) ^ (86 / 100 : ℝ)))) :=
          Finset.sum_le_sum hpt
      _ = (∑ k ∈ Finset.Icc 1 D, (tau k ^ 2 / (Nat.totient k : ℝ)) * tau k) *
            ((2 ^ 14 * (N : ℝ)) * (R_cut : ℝ) ^ 2 * L1 ^ 33 * Lneg80) +
          (∑ k ∈ Finset.Icc 1 D, tau k ^ 2 / (Nat.totient k : ℝ)) *
            (2 * WP57.divD 2 (1 / 100) * L1 ^ 41 * (2 ^ 16 * (N : ℝ) / L24750 + 2 ^ 15 * (N : ℝ) ^ (86 / 100 : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hsum_k_low (by positivity))
          (mul_le_mul_of_nonneg_right hsum_k_high (by
            have := (divD_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 100)).le; positivity))
  have hlow_fin : L1 ^ 16 * ((2 ^ 14 * (N : ℝ)) * (R_cut : ℝ) ^ 2 * L1 ^ 33 * Lneg80) ≤
      2 ^ 14 * (N : ℝ) * L1 ^ 49 / L30 := by
    have hm := mul_le_mul_of_nonneg_left hR2_L (show 0 ≤ 2 ^ 14 * (N : ℝ) * L1 ^ 49 by positivity)
    linarith only [hm, show 2 ^ 14 * (N : ℝ) * L1 ^ 49 * ((R_cut : ℝ) ^ 2 * Lneg80) =
      L1 ^ 16 * ((2 ^ 14 * (N : ℝ)) * (R_cut : ℝ) ^ 2 * L1 ^ 33 * Lneg80) by ring,
      show 2 ^ 14 * (N : ℝ) * L1 ^ 49 * (1 / L30) = 2 ^ 14 * (N : ℝ) * L1 ^ 49 / L30 by ring]
  have htotal : |bilinearError N D lam sA sB a b| ≤
      F * 2 ^ 14 * (N : ℝ) * L1 ^ 49 / L30 +
      F * 2 ^ 17 * WP57.divD 2 (1 / 100) * (N : ℝ) * L1 ^ 49 / L24750 +
      F * 2 ^ 16 * WP57.divD 2 (1 / 100) * (N : ℝ) ^ (86 / 100 : ℝ) * L1 ^ 49 := by
    have hfin := mul_le_mul_of_nonneg_left (le_trans hsplit_sum (add_le_add hlow_fin le_rfl)) hFnn
    have hle := le_trans hcond hfin
    linarith only [hle, show F * (2 ^ 14 * (N : ℝ) * L1 ^ 49 / L30 +
      L1 ^ 8 * (2 * WP57.divD 2 (1 / 100) * L1 ^ 41 * (2 ^ 16 * (N : ℝ) / L24750 + 2 ^ 15 * (N : ℝ) ^ (86 / 100 : ℝ)))) =
      F * 2 ^ 14 * (N : ℝ) * L1 ^ 49 / L30 +
      F * 2 ^ 17 * WP57.divD 2 (1 / 100) * (N : ℝ) * L1 ^ 49 / L24750 +
      F * 2 ^ 16 * WP57.divD 2 (1 / 100) * (N : ℝ) ^ (86 / 100 : ℝ) * L1 ^ 49 by ring]
  exact le_trans htotal (typeII_terms_dom hN hFpos hlogF)

end GoldbachBelowTwo.Distribution.TransferPP
