import GoldbachBelowTwo.Distribution.TransferPP.CaseOne

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Fine-grid boundary-tuple bound for multi-prime charts (`2 ≤ C.k ≤ 20900`)

Layer 3b-1:
* Shared fine-grid / constant dominance helpers (`multi_exp_le_one_add_two_mul`,
  `multi_fine_ratio_pow_lt_two`, `multi_factorial_le_log`, `multi_sum_inv_primes_pow_le`,
  `multi_eight_pow_le_log`).
* `multi_bdry_error_bound`: bounds the contribution to `C.error N` of all prime tuples `t ∈ T_set`
  whose fine-grid box `g` (at granularity `T = ⌈(log N)^{100}⌉₊`) fails any of the interior
  conditions (wall-straddling, product-top-straddling, or tiny-product) by
  `N / (2 * (Real.log N) ^ 10)`.
-/

open Finset Real
open scoped BigOperators

namespace GoldbachBelowTwo.Distribution.TransferPP

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.RoughSWProof

/-! ### Elementary analytic helpers shared with `MultiBox` -/

/-- For `0 ≤ δ ≤ 1/2`, `exp δ ≤ 1 + 2 δ`. -/
theorem multi_exp_le_one_add_two_mul {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    Real.exp δ ≤ 1 + 2 * δ := by
  have h1m : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
  have hpos : 0 < Real.exp δ := Real.exp_pos δ
  have hmul : (1 - δ) * Real.exp δ ≤ 1 := by
    calc (1 - δ) * Real.exp δ ≤ Real.exp (-δ) * Real.exp δ := mul_le_mul_of_nonneg_right h1m hpos.le
      _ = Real.exp (-δ + δ) := (Real.exp_add (-δ) δ).symm
      _ = 1 := by rw [neg_add_cancel, Real.exp_zero]
  have h1m_pos : 0 < 1 - δ := by linarith only [h1]
  have hinv : Real.exp δ ≤ 1 / (1 - δ) := (le_div_iff₀' h1m_pos).mpr hmul
  have hdiv : 1 / (1 - δ) ≤ 1 + 2 * δ := by
    rw [div_le_iff₀ h1m_pos]
    nlinarith only [h0, h1]
  exact le_trans hinv hdiv

/-- For `N ≥ N₀`, `T ≥ (log N)^{100}`, and `m ≤ 20900`, `(1 + 2 / T) ^ m ≤ 1 + 4 * m / T < 2`
and `1 - 2 * m / T ≤ 1 / (1 + 2 / T) ^ m`. -/
theorem multi_fine_ratio_pow_bounds {N T m : ℕ} (hN : deepColumn.N₀ ≤ N)
    (hT : (Real.log N) ^ (100 : ℝ) ≤ (T : ℝ)) (hm : m ≤ 20900) :
    (1 + 2 / (T : ℝ)) ^ m ≤ 1 + 4 * (m : ℝ) / (T : ℝ) ∧
    (1 + 2 / (T : ℝ)) ^ m < 2 ∧
    1 - 2 * (m : ℝ) / (T : ℝ) ≤ 1 / (1 + 2 / (T : ℝ)) ^ m := by
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  have hL1 : (1 : ℝ) ≤ Real.log N := by linarith only [hL1000]
  have hT_ge : (1000 : ℝ) ^ 3 ≤ (T : ℝ) := by
    have h1 : (1000 : ℝ) ^ 3 ≤ (Real.log N) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by norm_num) hL1000.le 3
    have h2 : (Real.log N) ^ (3 : ℝ) ≤ (Real.log N) ^ (100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith only [h1, h2, hT]
  have hTpos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by norm_num) hT_ge
  have hmR : (m : ℝ) ≤ 20900 := by exact_mod_cast hm
  set δ : ℝ := 2 * (m : ℝ) / (T : ℝ)
  have hδ0 : 0 ≤ δ := by positivity
  have hδ_le : δ ≤ 1 / 100 := by
    dsimp only [δ]; rw [div_le_div_iff₀ hTpos (by norm_num)]
    linarith only [hmR, hT_ge]
  have hpow_exp : (1 + 2 / (T : ℝ)) ^ m ≤ Real.exp δ := by
    calc (1 + 2 / (T : ℝ)) ^ m
        ≤ (Real.exp (2 / (T : ℝ))) ^ m :=
          pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (2 / (T : ℝ))]) m
      _ = Real.exp ((m : ℝ) * (2 / (T : ℝ))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp δ := by congr 1; dsimp only [δ]; ring
  have h1 : (1 + 2 / (T : ℝ)) ^ m ≤ 1 + 4 * (m : ℝ) / (T : ℝ) := by
    have he := multi_exp_le_one_add_two_mul hδ0 (by linarith only [hδ_le])
    linarith only [hpow_exp, he, show 2 * δ = 4 * (m : ℝ) / (T : ℝ) by dsimp only [δ]; ring]
  have h2 : (1 + 2 / (T : ℝ)) ^ m < 2 := by
    linarith only [h1, hδ_le, show 4 * (m : ℝ) / (T : ℝ) = 2 * δ by dsimp only [δ]; ring]
  have h3 : 1 - 2 * (m : ℝ) / (T : ℝ) ≤ 1 / (1 + 2 / (T : ℝ)) ^ m := by
    have hpow_pos : 0 < (1 + 2 / (T : ℝ)) ^ m := pow_pos (by positivity) m
    have hinv_le : Real.exp (-δ) ≤ 1 / (1 + 2 / (T : ℝ)) ^ m := by
      rw [Real.exp_neg, one_div]
      exact (inv_le_inv₀ (Real.exp_pos δ) hpow_pos).mpr hpow_exp
    have hlin : 1 - δ ≤ Real.exp (-δ) := by linarith only [Real.add_one_le_exp (-δ)]
    linarith only [hlin, hinv_le]
  exact ⟨h1, h2, h3⟩

/-- For `N ≥ N₀` and `m ≤ 20900`, `(m! : ℝ) ≤ Real.log N`. -/
theorem multi_factorial_le_log {N m : ℕ} (hN : deepColumn.N₀ ≤ N) (hm : m ≤ 20900) :
    (m.factorial : ℝ) ≤ Real.log N := by
  have hpos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  refine deep_const_le_log hN hpos ?_
  obtain ⟨m209, hm209⟩ : ∃ k : ℕ, k = 20900 := ⟨_, rfl⟩
  have hle_pow : m.factorial ≤ m209 ^ m209 := by
    have hm' : m ≤ m209 := hm209 ▸ hm
    have h1 : m.factorial ≤ m ^ m := Nat.factorial_le_pow m
    have h2 : m ^ m ≤ m209 ^ m := Nat.pow_le_pow_left hm' m
    have h3 : m209 ^ m ≤ m209 ^ m209 := Nat.pow_le_pow_right (by rw [hm209]; decide) hm'
    exact le_trans h1 (le_trans h2 h3)
  have hlog : Real.log (m.factorial : ℝ) ≤ 20900 * Real.log 20900 := by
    calc Real.log (m.factorial : ℝ)
        ≤ Real.log ((m209 : ℝ) ^ m209) :=
          Real.log_le_log hpos (by exact_mod_cast hle_pow)
      _ = (m209 : ℝ) * Real.log (m209 : ℝ) := Real.log_pow _ _
      _ = 20900 * Real.log 20900 := by rw [hm209]; norm_num
  have hlog20900 : Real.log 20900 ≤ 20900 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20900)]
  have hE : (20900 : ℝ) * 20900 ≤ (E 2 13015 : ℝ) := by
    have : 20900 * 20900 ≤ E 2 13015 :=
      le_trans (by rw [E_one]; norm_num : 20900 * 20900 ≤ E 1 9)
        (le_trans (E_mono_index (by decide) 9) (E_strictMono 2 (by decide)).le)
    exact_mod_cast this
  nlinarith only [hlog, hlog20900, hE]

/-- For `N ≥ N₀` and `m ≤ 20900`, `(8 : ℝ) ^ m ≤ Real.log N`. -/
theorem multi_eight_pow_le_log {N m : ℕ} (hN : deepColumn.N₀ ≤ N) (hm : m ≤ 20900) :
    (8 : ℝ) ^ m ≤ Real.log N := by
  refine deep_const_le_log hN (by positivity) ?_
  rw [Real.log_pow]
  have hlog8 : Real.log 8 ≤ 8 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
  have hmR : (m : ℝ) ≤ 20900 := by exact_mod_cast hm
  have hE : (20900 : ℝ) * 8 ≤ (E 2 13015 : ℝ) := by
    have : 20900 * 8 ≤ E 2 13015 :=
      le_trans (by rw [E_one]; norm_num : 20900 * 8 ≤ E 1 6)
        (le_trans (E_mono_index (by decide) 6) (E_strictMono 2 (by decide)).le)
    exact_mod_cast this
  nlinarith only [hlog8, hmR, hE, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8)]

/-- For `N ≥ N₀` and `m ≤ 20900`, `(∑_{p ∈ (range N).filter Prime} 1 / p) ^ m ≤ (Real.log N) ^ 2`. -/
theorem multi_sum_inv_primes_pow_le {N m : ℕ} (hN : deepColumn.N₀ ≤ N) (hm : m ≤ 20900) :
    (∑ p ∈ (Finset.range N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ m ≤ (Real.log N) ^ 2 := by
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  have hL1 : (1 : ℝ) ≤ Real.log N := by linarith only [hL1000]
  have hsub : (Finset.range N).filter Nat.Prime ⊆ (Finset.Icc 2 N).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpr, hpP⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.two_le, (Finset.mem_range.mp hpr).le⟩, hpP⟩
  have hsum_le : ∑ p ∈ (Finset.range N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.exp 1 * Real.log (1 + Real.log N) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      (sum_inv_primes_le (by clear hN; omega))
  -- Elementary bound `Real.log (1 + L) ≤ 40000 * (2 * L) ^ (1 / 40000) ≤ 80000 * L ^ (1 / 40000)`
  have hlog_rpow : Real.log (1 + Real.log N) ≤ 80000 * (Real.log N) ^ ((1 : ℝ) / 40000) := by
    have h1L_pos : 0 < 1 + Real.log N := by linarith only [hLpos]
    have h1L_le : 1 + Real.log N ≤ 2 * Real.log N := by linarith only [hL1000]
    have hpow_le : Real.log ((1 + Real.log N) ^ ((1 : ℝ) / 40000)) ≤ (1 + Real.log N) ^ ((1 : ℝ) / 40000) := by
      linarith only [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h1L_pos ((1 : ℝ) / 40000))]
    rw [Real.log_rpow h1L_pos] at hpow_le
    have h2rpow : (1 + Real.log N) ^ ((1 : ℝ) / 40000) ≤ 2 * (Real.log N) ^ ((1 : ℝ) / 40000) := by
      calc (1 + Real.log N) ^ ((1 : ℝ) / 40000)
          ≤ (2 * Real.log N) ^ ((1 : ℝ) / 40000) := Real.rpow_le_rpow h1L_pos.le h1L_le (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 40000) * (Real.log N) ^ ((1 : ℝ) / 40000) :=
            Real.mul_rpow (by norm_num) hLpos.le
        _ ≤ (2 : ℝ) ^ (1 : ℝ) * (Real.log N) ^ ((1 : ℝ) / 40000) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
              (Real.rpow_nonneg hLpos.le _)
        _ = 2 * (Real.log N) ^ ((1 : ℝ) / 40000) := by rw [Real.rpow_one]
    linarith only [hpow_le, h2rpow]
  have hexp3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
  have hbase : ∑ p ∈ (Finset.range N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      240000 * (Real.log N) ^ ((1 : ℝ) / 40000) := by
    have h1 := mul_le_mul hexp3 hlog_rpow (Real.log_nonneg (by linarith only [hLpos])) (by norm_num)
    linarith only [hsum_le, h1]
  have h240_le : (240000 : ℝ) ^ m ≤ Real.log N := by
    refine deep_const_le_log hN (by positivity) ?_
    rw [Real.log_pow]
    have hlogc : Real.log 240000 ≤ 240000 := by
      linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 240000)]
    have hmR : (m : ℝ) ≤ 20900 := by exact_mod_cast hm
    have hE : (20900 : ℝ) * 240000 ≤ (E 2 13015 : ℝ) := by
      have : 20900 * 240000 ≤ E 2 13015 :=
        le_trans (by rw [E_one]; norm_num : 20900 * 240000 ≤ E 1 10)
          (le_trans (E_mono_index (by decide) 10) (E_strictMono 2 (by decide)).le)
      exact_mod_cast this
    nlinarith only [hlogc, hmR, hE, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 240000)]
  have hrpow_m : ((Real.log N) ^ ((1 : ℝ) / 40000)) ^ m ≤ Real.log N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    calc (Real.log N) ^ ((1 : ℝ) / 40000 * (m : ℝ))
        ≤ (Real.log N) ^ (1 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
          have hmR : (m : ℝ) ≤ 20900 := by exact_mod_cast hm
          linarith only [hmR]
      _ = Real.log N := Real.rpow_one _
  calc (∑ p ∈ (Finset.range N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ m
      ≤ (240000 * (Real.log N) ^ ((1 : ℝ) / 40000)) ^ m :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hbase m
    _ = (240000 : ℝ) ^ m * ((Real.log N) ^ ((1 : ℝ) / 40000)) ^ m := mul_pow _ _ m
    _ ≤ Real.log N * Real.log N := mul_le_mul h240_le hrpow_m (by positivity) hLpos.le
    _ = (Real.log N) ^ 2 := (sq _).symm

/-! ### Single-wall straddling tuple count -/

open Classical in
/-- For a single wall `w` with `w.1 i_w ≠ 0` attaining `M_w = max_i |w.1 i| > 0`, the number of
prime tuples `t ∈ T_set` whose fine-grid box straddles `w` (so `∑ w.1 i * log (t i)` lies within
`2 * k * M_w / T` below `w.2 * log N`) is at most `N / (2 * L ^ 95 * deepColumn.walls)`. -/
private theorem single_wall_bdry_card_le {N k T : ℕ}
    (hN : deepColumn.N₀ ≤ N) (hk1 : 1 ≤ k) (hkmax : k ≤ deepColumn.kmax)
    (hT : (Real.log N) ^ (100 : ℝ) ≤ (T : ℝ))
    (w : (Fin k → ℝ) × ℝ) {i_w : Fin k} (hMw_pos : 0 < |w.1 i_w|)
    (hMw_max : ∀ i : Fin k, |w.1 i| ≤ |w.1 i_w|) :
    let P_N := (Finset.range N).filter Nat.Prime
    let S_w := (Fintype.piFinset (fun _ : Fin k => P_N)).filter (fun t =>
      (∀ i, (N : ℝ) ^ deepColumn.α ≤ (t i : ℝ)) ∧ ∏ i, t i < N ∧
      w.2 * Real.log N - 2 * (k : ℝ) * |w.1 i_w| / (T : ℝ) ≤ ∑ i, w.1 i * Real.log (t i) ∧
      ∑ i, w.1 i * Real.log (t i) < w.2 * Real.log N)
    (S_w.card : ℝ) ≤ (N : ℝ) / (2 * (deepColumn.walls : ℝ) * (Real.log N) ^ (95 : ℝ)) := by
  intro P_N S_w
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by clear hN; omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by clear hN; omega : 1 ≤ N)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  have hL1 : (1 : ℝ) ≤ Real.log N := by linarith only [hL1000]
  have hT_ge : (1000 : ℝ) ^ 3 ≤ (T : ℝ) := by
    have h1 : (1000 : ℝ) ^ 3 ≤ (Real.log N) ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by norm_num) hL1000.le 3
    have h2 : (Real.log N) ^ (3 : ℝ) ≤ (Real.log N) ^ (100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith only [h1, h2, hT]
  have hTpos : (0 : ℝ) < (T : ℝ) := lt_of_lt_of_le (by norm_num) hT_ge
  have hk20900 : k ≤ 20900 := hkmax
  have hkR : (k : ℝ) ≤ 20900 := by exact_mod_cast hkmax
  set M_w : ℝ := |w.1 i_w|
  set δ : ℝ := 2 * (k : ℝ) / (T : ℝ)
  have hδ0 : 0 ≤ δ := by positivity
  have hδ_le : δ ≤ 1 / 2 := by
    dsimp only [δ]; rw [div_le_div_iff₀ hTpos (by norm_num)]; linarith only [hkR, hT_ge]
  -- Fiber over `y : ι → ℕ` where `ι = {j : Fin k // j ≠ i_w}`
  let ι := {j : Fin k // j ≠ i_w}
  set boxY := Fintype.piFinset (fun _ : ι => P_N)
  let fiber : (ι → ℕ) → Finset ℕ := fun y => P_N.filter (fun p =>
    (fun i : Fin k => if h : i = i_w then p else y ⟨i, h⟩) ∈ S_w)
  have hcard_eq : S_w.card = ∑ y ∈ boxY, (fiber y).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun t _ => ⟨fun j : ι => t j.1, t i_w⟩) ?_ ?_ ?_
    · intro t ht
      have htpi := (Finset.mem_filter.mp ht).1
      refine Finset.mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mp htpi j.1,
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp htpi i_w, ?_⟩⟩
      convert ht using 1; funext i; split_ifs with h
      · subst h; rfl
      · rfl
    · intro t₁ _ t₂ _ heq
      funext i
      by_cases h : i = i_w
      · subst h; exact congrArg Sigma.snd heq
      · exact congrFun (Sigma.mk.inj heq).1 ⟨i, h⟩
    · intro yp hyp
      obtain ⟨hy, hp⟩ := Finset.mem_sigma.mp hyp
      refine ⟨fun i => if h : i = i_w then yp.2 else yp.1 ⟨i, h⟩, (Finset.mem_filter.mp hp).2, ?_⟩
      ext1
      · funext j; simp [j.2]
      · simp
  -- For each `y ∈ boxY`, if `fiber y` is nonempty then `∏ j, y j < N^{1-α}` AND `(fiber y).card ≤ 2δ * N / ∏ y + 1`
  set boxY_small := boxY.filter (fun y => ((∏ j : ι, y j : ℕ) : ℝ) < (N : ℝ) ^ (1 - deepColumn.α))
  have hfiber_le : ∀ y ∈ boxY, ((fiber y).card : ℝ) ≤
      (4 * (k : ℝ) * (N : ℝ) / (T : ℝ)) * (∏ j : ι, (1 : ℝ) / (y j : ℝ)) +
        if y ∈ boxY_small then (1 : ℝ) else 0 := by
    intro y hy
    by_cases hne : (fiber y).Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hp₀_Sw := (Finset.mem_filter.mp hp₀).2
      obtain ⟨_, hp₀_min, hp₀_prod, _, _⟩ := Finset.mem_filter.mp hp₀_Sw
      have hprod_eq : ∀ p : ℕ, ∏ i : Fin k, (if h : i = i_w then p else y ⟨i, h⟩) = p * ∏ j : ι, y j := fun p => by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i_w)]
        simp only [↓reduceDIte]; congr 1
        refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
          (fun r hr => by simp [(Finset.mem_erase.mp hr).1])
      set Py : ℕ := ∏ j : ι, y j
      have hPy_pos : 0 < Py := Finset.prod_pos fun j _ =>
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hy j)).2.pos
      have hPy_R_pos : (0 : ℝ) < (Py : ℝ) := Nat.cast_pos.mpr hPy_pos
      have hp₀_lt_div : (p₀ : ℝ) < (N : ℝ) / (Py : ℝ) := by
        rw [lt_div_iff₀ hPy_R_pos]
        rw [hprod_eq] at hp₀_prod
        exact_mod_cast hp₀_prod
      have hy_small : y ∈ boxY_small := by
        refine Finset.mem_filter.mpr ⟨hy, ?_⟩
        have hmin0 : (N : ℝ) ^ deepColumn.α ≤ (p₀ : ℝ) := by
          have := hp₀_min i_w; simp only [↓reduceDIte] at this; exact this
        have hlt1 : (N : ℝ) ^ deepColumn.α * (Py : ℝ) < (N : ℝ) := by
          have h1 : (p₀ : ℝ) * (Py : ℝ) < (N : ℝ) := by rw [hprod_eq] at hp₀_prod; exact_mod_cast hp₀_prod
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmin0 hPy_R_pos.le) h1
        have hN_split : (N : ℝ) ^ deepColumn.α * (N : ℝ) ^ (1 - deepColumn.α) = (N : ℝ) := by
          rw [← Real.rpow_add hNpos, add_sub_cancel, Real.rpow_one]
        have hpos_α : 0 < (N : ℝ) ^ deepColumn.α := Real.rpow_pos_of_pos hNpos _
        nlinarith only [hlt1, hN_split, hpos_α]
      rw [ite_eq_left hy_small]
      -- Compute interval `[L_y, L_y * exp δ]` containing all `p ∈ fiber y`
      let θ : ℝ := (w.2 * Real.log N - ∑ j : ι, w.1 j.1 * Real.log (y j)) / M_w
      let L_y : ℝ := if 0 ≤ w.1 i_w then Real.exp (θ - δ) else Real.exp (-θ)
      have hLy_pos : 0 < L_y := by dsimp only [L_y]; split_ifs <;> exact Real.exp_pos _
      have hp_in : ∀ p ∈ fiber y, L_y ≤ (p : ℝ) ∧ (p : ℝ) ≤ L_y * Real.exp δ := by
        intro p hp
        have hp_Sw := (Finset.mem_filter.mp hp).2
        obtain ⟨_, _, _, hlo, hhi⟩ := Finset.mem_filter.mp hp_Sw
        have hsum_split : ∑ i : Fin k, w.1 i * Real.log ((if h : i = i_w then p else y ⟨i, h⟩ : ℕ) : ℝ) =
            w.1 i_w * Real.log (p : ℝ) + ∑ j : ι, w.1 j.1 * Real.log (y j : ℝ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i_w)]
          simp only [↓reduceDIte]; congr 1
          refine Finset.sum_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
            (fun r hr => by simp [(Finset.mem_erase.mp hr).1])
        rw [hsum_split] at hlo hhi
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.pos
        have hlo' : θ - δ ≤ (w.1 i_w / M_w) * Real.log (p : ℝ) := by
          dsimp only [θ, δ]
          have h1 : w.2 * Real.log N - ∑ j : ι, w.1 j.1 * Real.log (y j : ℝ) - 2 * (k : ℝ) * M_w / (T : ℝ) ≤
              w.1 i_w * Real.log (p : ℝ) := by linarith only [hlo]
          have h2 := div_le_div_of_nonneg_right h1 hMw_pos.le
          have h3 : (w.2 * Real.log N - ∑ j : ι, w.1 j.1 * Real.log (y j : ℝ) - 2 * (k : ℝ) * M_w / (T : ℝ)) / M_w =
              (w.2 * Real.log N - ∑ j : ι, w.1 j.1 * Real.log (y j : ℝ)) / M_w - 2 * (k : ℝ) / (T : ℝ) := by
            field_simp [hMw_pos.ne']
          have h4 : w.1 i_w * Real.log (p : ℝ) / M_w = w.1 i_w / M_w * Real.log (p : ℝ) := by ring
          linarith only [h2, h3, h4]
        have hhi' : (w.1 i_w / M_w) * Real.log (p : ℝ) ≤ θ := by
          dsimp only [θ]
          have h1 : w.1 i_w * Real.log (p : ℝ) ≤ w.2 * Real.log N - ∑ j : ι, w.1 j.1 * Real.log (y j : ℝ) := by
            linarith only [hhi]
          have h2 := div_le_div_of_nonneg_right h1 hMw_pos.le
          rwa [mul_div_right_comm] at h2
        dsimp only [L_y]
        split_ifs with hs
        · have hdiv1 : w.1 i_w / M_w = 1 := by
            dsimp only [M_w]; rw [abs_of_nonneg hs, div_self (by linarith only [hMw_pos, abs_of_nonneg hs])]
          rw [hdiv1, one_mul] at hlo' hhi'
          refine ⟨by rw [← Real.exp_log hp_pos]; exact Real.exp_le_exp.mpr hlo', ?_⟩
          rw [← Real.exp_add, sub_add_cancel, ← Real.exp_log hp_pos]
          exact Real.exp_le_exp.mpr hhi'
        · have hlt0 : w.1 i_w < 0 := not_le.mp hs
          have hdivm1 : w.1 i_w / M_w = -1 := by
            dsimp only [M_w]; rw [abs_of_neg hlt0, div_neg, div_self hlt0.ne]
          rw [hdivm1, neg_one_mul] at hlo' hhi'
          refine ⟨by rw [← Real.exp_log hp_pos]; exact Real.exp_le_exp.mpr (by linarith only [hhi']), ?_⟩
          rw [← Real.exp_add, ← Real.exp_log hp_pos]
          exact Real.exp_le_exp.mpr (by linarith only [hlo'])
      have hLy_lt : L_y < (N : ℝ) / (Py : ℝ) := lt_of_le_of_lt (hp_in p₀ hp₀).1 hp₀_lt_div
      have hsub_Icc : fiber y ⊆ Finset.Icc ⌈L_y⌉₊ ⌊L_y * Real.exp δ⌋₊ := fun p hp =>
        Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr (hp_in p hp).1, Nat.le_floor (hp_in p hp).2⟩
      have hcard_Icc : ((fiber y).card : ℝ) ≤ L_y * (Real.exp δ - 1) + 1 := by
        have h1 : (fiber y).card ≤ ⌊L_y * Real.exp δ⌋₊ + 1 - ⌈L_y⌉₊ := by
          have := Finset.card_le_card hsub_Icc; rwa [Nat.card_Icc] at this
        have hle_fl : ⌈L_y⌉₊ ≤ ⌊L_y * Real.exp δ⌋₊ :=
          le_trans (Nat.ceil_le.mpr (hp_in p₀ hp₀).1) (Nat.le_floor (hp_in p₀ hp₀).2)
        have hcast : ((⌊L_y * Real.exp δ⌋₊ + 1 - ⌈L_y⌉₊ : ℕ) : ℝ) =
            (⌊L_y * Real.exp δ⌋₊ : ℝ) + 1 - (⌈L_y⌉₊ : ℝ) := by
          rw [Nat.cast_sub (by clear hN; omega), Nat.cast_add, Nat.cast_one]
        have hfl := Nat.floor_le (mul_nonneg hLy_pos.le (Real.exp_pos δ).le)
        have hcl := Nat.le_ceil L_y
        have h2 : ((fiber y).card : ℝ) ≤ (⌊L_y * Real.exp δ⌋₊ : ℝ) + 1 - (⌈L_y⌉₊ : ℝ) := by
          rw [← hcast]; exact_mod_cast h1
        linarith only [h2, hfl, hcl]
      have hexp_gap : Real.exp δ - 1 ≤ 2 * δ := by linarith only [multi_exp_le_one_add_two_mul hδ0 hδ_le]
      have hprod_inv : ∏ j : ι, (1 : ℝ) / (y j : ℝ) = 1 / (Py : ℝ) := by
        dsimp only [Py]; rw [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
      rw [hprod_inv]
      have hm1 : L_y * (Real.exp δ - 1) ≤ ((N : ℝ) / (Py : ℝ)) * (2 * δ) :=
        mul_le_mul hLy_lt.le hexp_gap (sub_nonneg.mpr (Real.one_le_exp hδ0)) (div_nonneg hNpos.le hPy_R_pos.le)
      have heq : ((N : ℝ) / (Py : ℝ)) * (2 * δ) = 4 * (k : ℝ) * (N : ℝ) / (T : ℝ) * (1 / (Py : ℝ)) := by
        dsimp only [δ]; ring
      linarith only [hcard_Icc, hm1, heq]
    · have hemp : fiber y = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      have hnn1 : 0 ≤ (4 * (k : ℝ) * (N : ℝ) / (T : ℝ)) * (∏ j : ι, (1 : ℝ) / (y j : ℝ)) :=
        mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
      have hnn2 : 0 ≤ (if y ∈ boxY_small then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      linarith only [hnn1, hnn2]
  -- Sum over `y ∈ boxY`
  have hsum_card : (S_w.card : ℝ) ≤
      (4 * (k : ℝ) * (N : ℝ) / (T : ℝ)) * (∑ p ∈ P_N, (1 : ℝ) / (p : ℝ)) ^ (k - 1) +
        (boxY_small.card : ℝ) := by
    have h1 : (S_w.card : ℝ) = ∑ y ∈ boxY, ((fiber y).card : ℝ) := by rw [hcard_eq, Nat.cast_sum]
    rw [h1]
    have h2 : ∑ y ∈ boxY, ((fiber y).card : ℝ) ≤
        (4 * (k : ℝ) * (N : ℝ) / (T : ℝ)) * (∑ y ∈ boxY, ∏ j : ι, (1 : ℝ) / (y j : ℝ)) +
        ∑ y ∈ boxY, (if y ∈ boxY_small then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hfiber_le
    have hbox_prod : ∑ y ∈ boxY, ∏ j : ι, (1 : ℝ) / (y j : ℝ) =
        (∑ p ∈ P_N, (1 : ℝ) / (p : ℝ)) ^ (k - 1) := by
      dsimp only [boxY]
      rw [← Finset.prod_univ_sum (t := fun _ : ι => P_N) (f := fun _ p => (1 : ℝ) / (p : ℝ)),
        Finset.prod_const, Finset.card_univ]
      have hcard_ι : Fintype.card ι = k - 1 := by
        dsimp only [ι]; rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      rw [hcard_ι]
    have hsmall_sum : ∑ y ∈ boxY, (if y ∈ boxY_small then (1 : ℝ) else 0) = (boxY_small.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj]
      congr 1; ext y; simp only [Finset.mem_filter, boxY_small, and_self_left]
    rw [hbox_prod, hsmall_sum] at h2; exact h2
  -- Bound `boxY_small.card ≤ (k - 1)! * N^{1 - α}` via `card_prime_tuples_prod_eq_le`
  have hsmall_card : (boxY_small.card : ℝ) ≤ ((k - 1).factorial : ℝ) * (N : ℝ) ^ (1 - deepColumn.α) := by
    set B_lim : ℕ := ⌊(N : ℝ) ^ (1 - deepColumn.α)⌋₊
    have hmaps : ∀ y ∈ boxY_small, (∏ j : ι, y j) ∈ Finset.Icc 1 B_lim := fun y hy => by
      obtain ⟨hybox, hlt⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_Icc.mpr ⟨Finset.prod_pos fun j _ => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hybox j)).2.pos,
        Nat.le_floor hlt.le⟩
    have hfib_card : ∀ P ∈ Finset.Icc 1 B_lim,
        (boxY_small.filter (fun y => ∏ j : ι, y j = P)).card ≤ (k - 1).factorial := by
      intro P _
      have hcard_ι : Fintype.card ι = k - 1 := by
        dsimp only [ι]; rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      let eqv : Fin (k - 1) ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_ι])
      let img := (boxY_small.filter (fun y => ∏ j : ι, y j = P)).image (fun y i => y (eqv i))
      have hinj : (boxY_small.filter (fun y => ∏ j : ι, y j = P)).card ≤ img.card := by
        refine Finset.card_le_card_of_injOn (fun y i => y (eqv i))
          (fun y hy => Finset.mem_image_of_mem _ hy) ?_
        intro y₁ _ y₂ _ heq; funext j
        have := congrFun heq (eqv.symm j); simpa only [Equiv.apply_symm_apply] using this
      refine le_trans hinj (card_prime_tuples_prod_eq_le (k - 1) P img fun f hf => ?_)
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨hy_sm, hprod⟩ := Finset.mem_filter.mp hy
      have hybox := (Finset.mem_filter.mp hy_sm).1
      refine ⟨fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hybox (eqv i))).2, ?_⟩
      rw [Equiv.prod_comp eqv y]; exact hprod
    have hnat : boxY_small.card ≤ B_lim * (k - 1).factorial := by
      have h1 := Finset.card_eq_sum_card_fiberwise hmaps
      rw [h1]
      calc ∑ P ∈ Finset.Icc 1 B_lim, (boxY_small.filter (fun y => ∏ j : ι, y j = P)).card
          ≤ ∑ _P ∈ Finset.Icc 1 B_lim, (k - 1).factorial := Finset.sum_le_sum hfib_card
        _ = B_lim * (k - 1).factorial := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, show B_lim + 1 - 1 = B_lim by clear hN; omega]
    calc (boxY_small.card : ℝ)
        ≤ (B_lim : ℝ) * ((k - 1).factorial : ℝ) := by exact_mod_cast hnat
      _ ≤ (N : ℝ) ^ (1 - deepColumn.α) * ((k - 1).factorial : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (Real.rpow_nonneg hNpos.le _)) (Nat.cast_nonneg _)
      _ = ((k - 1).factorial : ℝ) * (N : ℝ) ^ (1 - deepColumn.α) := mul_comm _ _
  -- Combine both terms (`≤ N / (4 * walls * L^95)` each)
  have hwalls_eq : (deepColumn.walls : ℝ) = (10 : ℝ) ^ (10 : ℕ) := by
    change ((10 ^ 10 : ℕ) : ℝ) = _; norm_num
  have hwalls_pos : (0 : ℝ) < (deepColumn.walls : ℝ) := by rw [hwalls_eq]; positivity
  have hterm1 : (4 * (k : ℝ) * (N : ℝ) / (T : ℝ)) * (∑ p ∈ P_N, (1 : ℝ) / (p : ℝ)) ^ (k - 1) ≤
      (N : ℝ) / (4 * (deepColumn.walls : ℝ) * (Real.log N) ^ (95 : ℝ)) := by
    have hinv_pow := multi_sum_inv_primes_pow_le hN (m := k - 1) (by clear hN; omega)
    have h1 : (4 * (k : ℝ) * (N : ℝ) / (T : ℝ)) * (∑ p ∈ P_N, (1 : ℝ) / (p : ℝ)) ^ (k - 1) ≤
        (4 * 20900 * (N : ℝ) / (Real.log N) ^ (100 : ℝ)) * (Real.log N) ^ 2 := by
      refine mul_le_mul ?_ hinv_pow (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _) (by positivity)
      exact div_le_div₀ (by positivity) (by nlinarith only [hkR, hNpos]) (Real.rpow_pos_of_pos hLpos _) hT
    refine le_trans h1 ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)
      (mul_pos (mul_pos (by norm_num) hwalls_pos) (Real.rpow_pos_of_pos hLpos _))]
    have hL100_eq : (Real.log N) ^ (100 : ℝ) = (Real.log N) ^ (95 : ℝ) * (Real.log N) ^ 2 * (Real.log N) ^ 3 := by
      have h2 : (Real.log N) ^ (2 : ℕ) = (Real.log N) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      have h3 : (Real.log N) ^ (3 : ℕ) = (Real.log N) ^ (3 : ℝ) := (Real.rpow_natCast _ 3).symm
      rw [h2, h3, ← Real.rpow_add hLpos, ← Real.rpow_add hLpos]; norm_num
    have hconst : (16 * 20900 : ℝ) * (deepColumn.walls : ℝ) ≤ (Real.log N) ^ 3 := by
      have hL50 : (10 : ℝ) ^ 50 < Real.log N := log_deep_ge hN
      have hL3 : ((10 : ℝ) ^ 50) ^ 3 ≤ (Real.log N) ^ 3 := pow_le_pow_left₀ (by positivity) hL50.le 3
      rw [hwalls_eq]
      have hnum : (16 * 20900 : ℝ) * (10 : ℝ) ^ (10 : ℕ) ≤ ((10 : ℝ) ^ 50) ^ 3 := by norm_num
      linarith only [hL3, hnum]
    rw [hL100_eq]
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hNpos.le)
      (mul_nonneg (Real.rpow_nonneg hLpos.le (95 : ℝ)) (sq_nonneg (Real.log N)))
    linarith only [hm,
      show 4 * 20900 * (N : ℝ) * (Real.log N) ^ 2 * (4 * (deepColumn.walls : ℝ) * (Real.log N) ^ (95 : ℝ)) =
        (16 * 20900 * (deepColumn.walls : ℝ)) * (N : ℝ) * ((Real.log N) ^ (95 : ℝ) * (Real.log N) ^ 2) by ring,
      show (N : ℝ) * ((Real.log N) ^ (95 : ℝ) * (Real.log N) ^ 2 * (Real.log N) ^ 3) =
        (Real.log N) ^ 3 * (N : ℝ) * ((Real.log N) ^ (95 : ℝ) * (Real.log N) ^ 2) by ring]
  have hterm2 : (boxY_small.card : ℝ) ≤ (N : ℝ) / (4 * (deepColumn.walls : ℝ) * (Real.log N) ^ (95 : ℝ)) := by
    refine le_trans hsmall_card ?_
    rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) hwalls_pos) (Real.rpow_pos_of_pos hLpos _))]
    have hfac := multi_factorial_le_log hN (m := k - 1) (by clear hN; omega)
    have hdom : (4 * (deepColumn.walls : ℝ)) * (1 + Real.log N) ^ 96 ≤ (N : ℝ) ^ deepColumn.α := by
      refine deep_rpow_dominates hN (by positivity) ?_ (by decide) ?_
      · rw [hwalls_eq]
        have h1 : Real.log (4 * (10 : ℝ) ^ (10 : ℕ)) ≤ 4 * (10 : ℝ) ^ (10 : ℕ) := by
          linarith only [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 4 * (10 : ℝ) ^ (10 : ℕ))]
        have hE : 4 * (10 : ℝ) ^ (10 : ℕ) ≤ (E 2 13015 : ℝ) := by
          have : 4 * 10 ^ 10 ≤ E 2 13015 :=
            le_trans (by rw [E_one]; norm_num : 4 * 10 ^ 10 ≤ E 1 11)
              (le_trans (E_mono_index (by decide) 11) (E_strictMono 2 (by decide)).le)
          exact_mod_cast this
        linarith only [h1, hE]
      · rw [deepColumn_alpha_eq_inv_E1]
        exact one_div_le_one_div_of_le (E1_pos 320) (E1_mono (by decide))
    have hL96 : Real.log N * (Real.log N) ^ (95 : ℝ) ≤ (1 + Real.log N) ^ 96 := by
      have h1 : Real.log N * (Real.log N) ^ (95 : ℝ) = (Real.log N) ^ (96 : ℕ) := by
        rw [← Real.rpow_natCast, show ((96 : ℕ) : ℝ) = 1 + 95 by norm_num, Real.rpow_add hLpos, Real.rpow_one]
      rw [h1]
      exact pow_le_pow_left₀ hLpos.le (by linarith only [hLpos]) 96
    have hN_split : (N : ℝ) ^ (1 - deepColumn.α) * (N : ℝ) ^ deepColumn.α = (N : ℝ) := by
      rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
    calc ((k - 1).factorial : ℝ) * (N : ℝ) ^ (1 - deepColumn.α) *
          (4 * (deepColumn.walls : ℝ) * (Real.log N) ^ (95 : ℝ))
        = (N : ℝ) ^ (1 - deepColumn.α) *
          (4 * (deepColumn.walls : ℝ) * (((k - 1).factorial : ℝ) * (Real.log N) ^ (95 : ℝ))) := by ring
      _ ≤ (N : ℝ) ^ (1 - deepColumn.α) *
          (4 * (deepColumn.walls : ℝ) * (Real.log N * (Real.log N) ^ (95 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg hLpos.le _)) (by positivity))
            (Real.rpow_nonneg hNpos.le _)
      _ ≤ (N : ℝ) ^ (1 - deepColumn.α) * (4 * (deepColumn.walls : ℝ) * (1 + Real.log N) ^ 96) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL96 (by positivity))
            (Real.rpow_nonneg hNpos.le _)
      _ ≤ (N : ℝ) ^ (1 - deepColumn.α) * (N : ℝ) ^ deepColumn.α :=
          mul_le_mul_of_nonneg_left hdom (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) := hN_split
  have hhalf : (N : ℝ) / (4 * (deepColumn.walls : ℝ) * (Real.log N) ^ (95 : ℝ)) +
      (N : ℝ) / (4 * (deepColumn.walls : ℝ) * (Real.log N) ^ (95 : ℝ)) =
      (N : ℝ) / (2 * (deepColumn.walls : ℝ) * (Real.log N) ^ (95 : ℝ)) := by
    rw [← add_div, ← two_mul,
      show 4 * (deepColumn.walls : ℝ) * (Real.log N) ^ (95 : ℝ) =
        2 * (2 * (deepColumn.walls : ℝ) * (Real.log N) ^ (95 : ℝ)) by ring,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  linarith only [hsum_card, hterm1, hterm2, hhalf]

/-! ### Dominance helper for the total boundary discrepancy -/

private theorem multi_bdry_disc_dom {N S_card : ℕ} (hN : deepColumn.N₀ ≤ N)
    (hScard : (S_card : ℝ) ≤ 2 * (N : ℝ) / (Real.log N) ^ (95 : ℝ)) :
    deepColumn.F * Real.log N *
      (Real.sqrt (S_card : ℝ) * Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 63) +
        (S_card : ℝ) * (1 + Real.log N) ^ 8) ≤
    (N : ℝ) / (2 * (Real.log N) ^ 10) := by
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by clear hN; omega : 0 < N)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  have hL1 : (1 : ℝ) ≤ Real.log N := by linarith only [hL1000]
  set L1 : ℝ := 1 + Real.log N with hL1_def
  have hL1_pos : 0 < L1 := by rw [hL1_def]; linarith only [hLpos]
  obtain ⟨F0, hF0⟩ : ∃ F0 : ℝ, F0 = deepColumn.F := ⟨_, rfl⟩
  rw [← hF0]
  have hFpos : 0 < F0 := by
    rw [hF0, deepColumn_F_eq]; generalize ((10 : ℕ) ^ 13007) = k; exact ten_pow_pos k
  have hlogF : Real.log F0 ≤ (E 2 13008 : ℝ) := by rw [hF0]; exact log_deepF_le_E2_13008
  obtain ⟨m94, hm94⟩ : ∃ m : ℕ, m = 94 := ⟨_, rfl⟩
  obtain ⟨m47, hm47⟩ : ∃ m : ℕ, m = 47 := ⟨_, rfl⟩
  have hS_94 : (S_card : ℝ) ≤ 2 * (N : ℝ) / (Real.log N) ^ m94 := by
    refine le_trans hScard (div_le_div_of_nonneg_left (by positivity) (real_pow_pos hLpos m94) ?_)
    rw [← Real.rpow_natCast, hm94]; exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hsqrtS : Real.sqrt (S_card : ℝ) ≤ 2 * Real.sqrt (N : ℝ) / (Real.log N) ^ m47 := by
    have h4 : (2 : ℝ) * (N : ℝ) / (Real.log N) ^ m94 ≤ 4 * (N : ℝ) / (Real.log N) ^ m94 := by
      have : 0 ≤ (N : ℝ) / (Real.log N) ^ m94 := by positivity
      linarith only [this,
        show 2 * (N : ℝ) / (Real.log N) ^ m94 = 2 * ((N : ℝ) / (Real.log N) ^ m94) by ring,
        show 4 * (N : ℝ) / (Real.log N) ^ m94 = 4 * ((N : ℝ) / (Real.log N) ^ m94) by ring]
    calc Real.sqrt (S_card : ℝ)
        ≤ Real.sqrt (4 * (N : ℝ) / ((Real.log N) ^ m47) ^ 2) := by
          rw [← pow_mul, show m47 * 2 = m94 by rw [hm47, hm94]]
          exact Real.sqrt_le_sqrt (le_trans hS_94 h4)
      _ = Real.sqrt (4 * (N : ℝ)) / Real.sqrt (((Real.log N) ^ m47) ^ 2) := Real.sqrt_div (by positivity) _
      _ = (2 * Real.sqrt (N : ℝ)) / (Real.log N) ^ m47 := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
            Real.sqrt_sq (pow_nonneg hLpos.le m47)]
  have hsqrtN63 : Real.sqrt ((N : ℝ) * L1 ^ 63) ≤ Real.sqrt (N : ℝ) * L1 ^ 32 := by
    have hle : (N : ℝ) * L1 ^ 63 ≤ (N : ℝ) * (L1 ^ 32) ^ 2 := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by rw [hL1_def]; linarith only [hLpos]) (by decide)) hNpos.le
    calc Real.sqrt ((N : ℝ) * L1 ^ 63)
        ≤ Real.sqrt ((N : ℝ) * (L1 ^ 32) ^ 2) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt (N : ℝ) * Real.sqrt ((L1 ^ 32) ^ 2) := Real.sqrt_mul hNpos.le _
      _ = Real.sqrt (N : ℝ) * L1 ^ 32 := by rw [Real.sqrt_sq (pow_nonneg hL1_pos.le 32)]
  have hT1 : Real.sqrt (S_card : ℝ) * Real.sqrt ((N : ℝ) * L1 ^ 63) ≤
      2 * (N : ℝ) * L1 ^ 32 / (Real.log N) ^ m47 := by
    have hm := mul_le_mul hsqrtS hsqrtN63 (Real.sqrt_nonneg _) (by positivity)
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    have heq : 2 * Real.sqrt (N : ℝ) / (Real.log N) ^ m47 * (Real.sqrt (N : ℝ) * L1 ^ 32) =
        2 * (N : ℝ) * L1 ^ 32 / (Real.log N) ^ m47 := by
      rw [div_mul_eq_mul_div]; congr 1
      calc 2 * Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) * L1 ^ 32)
          = 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * L1 ^ 32 := by ring
        _ = 2 * (N : ℝ) * L1 ^ 32 := by rw [hsq]
    linarith only [hm, heq]
  have hT2 : (S_card : ℝ) * L1 ^ 8 ≤ 2 * (N : ℝ) * L1 ^ 32 / (Real.log N) ^ m47 := by
    have h1 : (S_card : ℝ) * L1 ^ 8 ≤ 2 * (N : ℝ) * L1 ^ 8 / (Real.log N) ^ m94 := by
      have hm := mul_le_mul_of_nonneg_right hS_94 (pow_nonneg hL1_pos.le 8)
      rwa [div_mul_eq_mul_div] at hm
    have hL47_le : (Real.log N) ^ m47 ≤ (Real.log N) ^ m94 := pow_le_pow_right₀ hL1 (by rw [hm47, hm94]; decide)
    have hL8_le : L1 ^ 8 ≤ L1 ^ 32 := pow_le_pow_right₀ (by rw [hL1_def]; linarith only [hLpos]) (by decide)
    exact le_trans h1 (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hL8_le (by positivity))
      (real_pow_pos hLpos m47) hL47_le)
  have hcomb : F0 * Real.log N * (Real.sqrt (S_card : ℝ) * Real.sqrt ((N : ℝ) * L1 ^ 63) + (S_card : ℝ) * L1 ^ 8) ≤
      4 * F0 * (N : ℝ) * L1 ^ 33 / (Real.log N) ^ m47 := by
    have hsum : Real.sqrt (S_card : ℝ) * Real.sqrt ((N : ℝ) * L1 ^ 63) + (S_card : ℝ) * L1 ^ 8 ≤
        4 * (N : ℝ) * L1 ^ 32 / (Real.log N) ^ m47 := by
      linarith only [hT1, hT2, show 2 * (N : ℝ) * L1 ^ 32 / (Real.log N) ^ m47 +
        2 * (N : ℝ) * L1 ^ 32 / (Real.log N) ^ m47 = 4 * (N : ℝ) * L1 ^ 32 / (Real.log N) ^ m47 by ring]
    have hL_le : Real.log N ≤ L1 := by rw [hL1_def]; linarith
    have hm1 := mul_le_mul_of_nonneg_left hsum (mul_nonneg hFpos.le hLpos.le)
    have hm2 := mul_le_mul_of_nonneg_left hL_le (show 0 ≤ 4 * F0 * (N : ℝ) * L1 ^ 32 / (Real.log N) ^ m47 by positivity)
    linarith only [hm1, hm2,
      show F0 * Real.log N * (4 * (N : ℝ) * L1 ^ 32 / (Real.log N) ^ m47) =
        4 * F0 * (N : ℝ) * L1 ^ 32 / (Real.log N) ^ m47 * Real.log N by ring,
      show 4 * F0 * (N : ℝ) * L1 ^ 32 / (Real.log N) ^ m47 * L1 =
        4 * F0 * (N : ℝ) * L1 ^ 33 / (Real.log N) ^ m47 by ring]
  refine le_trans hcomb ?_
  rw [div_le_div_iff₀ (real_pow_pos hLpos m47) (mul_pos (by norm_num) (real_pow_pos hLpos 10))]
  have hdom : (8 * F0) * L1 ^ 33 ≤ (Real.log N) ^ 37 := by
    rw [hL1_def]
    refine deep_log_dominates hN (by positivity) ?_ (by decide) (by decide)
    rw [Real.log_mul (by norm_num) hFpos.ne']
    have hlog8 : Real.log 8 ≤ 8 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hE : (8 : ℝ) + (E 2 13008 : ℝ) ≤ (E 2 13015 : ℝ) := by
      have h1 : 8 ≤ E 2 13014 := le_trans (by rw [E_one]; norm_num : 8 ≤ E 1 1)
        (le_trans (E_mono_index (by decide) 1) (E_strictMono 2 (by decide)).le)
      have h2 : E 2 13008 ≤ E 2 13014 := (E_strictMono 2 (by decide)).le
      have h3 : 2 * E 2 13014 ≤ E 2 13015 := by
        have hk : 1 < 10 ^ 13014 := lt_of_lt_of_le (by norm_num : 1 < 10 ^ 1) (nat_pow_le_ten_pow (by decide))
        have hlt : E 2 13014 * 10 ^ 1 < E 2 13015 := E2_mul_pow_lt_E2_succ hk
        clear hN; omega
      have hnat : 8 + E 2 13008 ≤ E 2 13015 := by clear hN; omega
      exact_mod_cast hnat
    linarith only [hlog8, hlogF, hE]
  have hpow47 : (Real.log N) ^ m47 = (Real.log N) ^ 37 * (Real.log N) ^ 10 := by
    rw [← pow_add, hm47]
  rw [hpow47]
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdom hNpos.le) (pow_nonneg hLpos.le 10)
  linarith only [hm,
    show 4 * F0 * (N : ℝ) * L1 ^ 33 * (2 * (Real.log N) ^ 10) =
      8 * F0 * L1 ^ 33 * (N : ℝ) * (Real.log N) ^ 10 by ring,
    show (N : ℝ) * ((Real.log N) ^ 37 * (Real.log N) ^ 10) =
      (Real.log N) ^ 37 * (N : ℝ) * (Real.log N) ^ 10 by ring]

/-! ### Main boundary-tuple theorem: `multi_bdry_error_bound` -/

open Classical in
/-- Total progression discrepancy over all prime tuples `t ∈ T_set` whose fine-grid box `g`
(at `T = ⌈(log N)^{100}⌉₊`) fails any of the three interior conditions (region membership,
`∏ (fineHi - 1) < N`, or `N / L^{108} ≤ ∏ fineLo`) is `≤ N / (2 * (log N)^10)`. -/
theorem multi_bdry_error_bound {N D T : ℕ} {C : PPChart}
    (hN : deepColumn.N₀ ≤ N) (hD : D = ⌊(N : ℝ) ^ (32 / 100 : ℝ)⌋₊)
    (hT_lo : (Real.log N) ^ (100 : ℝ) ≤ (T : ℝ))
    (hk1 : 1 ≤ C.k) (hkmax : C.k ≤ deepColumn.kmax)
    (hmin : ∀ t : Fin C.k → ℕ, C.region.mem N t → ∀ i, (N : ℝ) ^ deepColumn.α ≤ (t i : ℝ))
    (hwalls : C.region.walls.length ≤ deepColumn.walls)
    (hadm : ∀ a ∈ C.atoms, a.Admissible N deepColumn.ζ deepColumn.K)
    (hnorm : C.norm ≤ deepColumn.F)
    (G_bdry : Finset (Fin C.k → ℕ × ℕ))
    (hG_sub : ∀ g ∈ G_bdry, (∀ i, g i ∈ fineGrid N T) ∧
      ((∃ t' ∈ Fintype.piFinset (fun i => (fineCell (g i).1 (g i).2 T).filter Nat.Prime), ¬ C.region.mem N t') ∨
       N ≤ ∏ i, (fineHi (g i).1 (g i).2 T - 1) ∨
       ((∏ i, fineLo (g i).1 (g i).2 T : ℕ) : ℝ) < (N : ℝ) / (Real.log N) ^ (108 : ℝ))) :
    |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
        ∑ g ∈ G_bdry,
          ∑ t ∈ (Fintype.piFinset (fun i => (fineCell (g i).1 (g i).2 T).filter Nat.Prime)).filter
              (fun t => C.region.mem N t ∧ ∏ i, t i < N),
            apDiscTerm N d (∏ i, t i)| ≤
      (N : ℝ) / (2 * (Real.log N) ^ 10) := by
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by clear hN; omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by clear hN; omega : 1 ≤ N)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  have hL1 : (1 : ℝ) ≤ Real.log N := by linarith only [hL1000]
  have hT1 : 1 ≤ T := by
    have : (1 : ℝ) ≤ (Real.log N) ^ (100 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    exact_mod_cast le_trans this hT_lo
  have hD_le_N : D ≤ N := by
    have h1 : (D : ℝ) ≤ (N : ℝ) ^ (32 / 100 : ℝ) := by rw [hD]; exact Nat.floor_le (by positivity)
    have h2 : (N : ℝ) ^ (32 / 100 : ℝ) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ (32 / 100 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast le_trans h1 h2
  have hlam : ∀ d, |C.lam d| ≤ deepColumn.F * tau d ^ 2 := fun d =>
    le_trans (abs_lam_le_norm_mul_tau_sq C hadm d)
      (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _))
  -- Collapse the disjoint `G_bdry` union into a single finset `T_bdry` of prime tuples
  let boxT : (Fin C.k → ℕ × ℕ) → Finset (Fin C.k → ℕ) := fun g =>
    (Fintype.piFinset (fun i => (fineCell (g i).1 (g i).2 T).filter Nat.Prime)).filter
      (fun t => C.region.mem N t ∧ ∏ i, t i < N)
  have hdisj : Set.PairwiseDisjoint (G_bdry : Set (Fin C.k → ℕ × ℕ)) boxT := by
    intro g₁ hg₁ g₂ hg₂ hne
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    apply hne; funext i
    have h1 := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ht₁).1 i)).1
    have h2 := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp ht₂).1 i)).1
    by_contra hne_i
    exact Finset.disjoint_left.mp (fineCell_pairwiseDisjoint N T ((hG_sub g₁ hg₁).1 i) ((hG_sub g₂ hg₂).1 i) hne_i) h1 h2
  set T_bdry := G_bdry.biUnion boxT
  set S_prod := T_bdry.image (fun t => ∏ i, t i)
  let w_prod : ℕ → ℝ := fun n => ((T_bdry.filter (fun t => ∏ i, t i = n)).card : ℝ)
  have hcollapse :
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
        ∑ g ∈ G_bdry, ∑ t ∈ boxT g, apDiscTerm N d (∏ i, t i) =
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
        ∑ n ∈ S_prod, w_prod n * apDiscTerm N d n := by
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    rw [← Finset.sum_biUnion hdisj]
    have hmaps : ∀ t ∈ T_bdry, (∏ i, t i) ∈ S_prod := fun t ht => Finset.mem_image_of_mem _ ht
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : Fin C.k → ℕ => ∏ i, t i) hmaps]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hcongr : ∑ t ∈ T_bdry.filter (fun t => ∏ i, t i = n), apDiscTerm N d (∏ i, t i) =
        ∑ _t ∈ T_bdry.filter (fun t => ∏ i, t i = n), apDiscTerm N d n :=
      Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  change |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), C.lam d *
      ∑ g ∈ G_bdry, ∑ t ∈ boxT g, apDiscTerm N d (∏ i, t i)| ≤ _
  rw [hcollapse]
  -- Properties of `S_prod` and `w_prod`: `n < N`, `|w_prod n| ≤ log N`
  have hS_ltN : ∀ n ∈ S_prod, n < N := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨g, _, htg⟩ := Finset.mem_biUnion.mp ht
    exact (Finset.mem_filter.mp htg).2.2
  have hw_le : ∀ n ∈ S_prod, |w_prod n| ≤ Real.log N := by
    intro n _
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    have hcard : (T_bdry.filter (fun t => ∏ i, t i = n)).card ≤ C.k.factorial := by
      refine card_prime_tuples_prod_eq_le C.k n _ fun t ht => ?_
      obtain ⟨htb, hprod⟩ := Finset.mem_filter.mp ht
      obtain ⟨g, _, htg⟩ := Finset.mem_biUnion.mp htb
      exact ⟨fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp htg).1 i)).2, hprod⟩
    dsimp only [w_prod]
    exact le_trans (Nat.cast_le.mpr hcard) (multi_factorial_le_log hN hkmax)
  -- Bound `S_prod.card ≤ 2 * N / L^{95}` by covering `S_prod` with `S_tiny ∪ S_top ∪ S_walls`
  set S_tiny := Finset.Ico 1 (⌊2 * (N : ℝ) / (Real.log N) ^ (108 : ℝ)⌋₊ + 1)
  set S_top := Finset.Ico (N - ⌊2 * (C.k : ℝ) * (N : ℝ) / (T : ℝ)⌋₊ - 1) N
  set P_N := (Finset.range N).filter Nat.Prime
  let wallTuples : ((Fin C.k → ℝ) × ℝ) → Finset (Fin C.k → ℕ) := fun w =>
    (Fintype.piFinset (fun _ : Fin C.k => P_N)).filter (fun t =>
      (∀ i, (N : ℝ) ^ deepColumn.α ≤ (t i : ℝ)) ∧ ∏ i, t i < N ∧
      ∃ i_w : Fin C.k, 0 < |w.1 i_w| ∧ (∀ i, |w.1 i| ≤ |w.1 i_w|) ∧
        w.2 * Real.log N - 2 * (C.k : ℝ) * |w.1 i_w| / (T : ℝ) ≤ ∑ i, w.1 i * Real.log (t i) ∧
        ∑ i, w.1 i * Real.log (t i) < w.2 * Real.log N)
  set S_walls := C.region.walls.toFinset.biUnion (fun w => (wallTuples w).image (fun t => ∏ i, t i))
  have hS_cover : S_prod ⊆ S_tiny ∪ (S_top ∪ S_walls) := by
    intro n hn
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨g, hg, htg⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨htbox, htmem, htprod⟩ := Finset.mem_filter.mp htg
    have ht_prime : ∀ i, (t i).Prime := fun i => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp htbox i)).2
    have ht_cell : ∀ i, t i ∈ fineCell (g i).1 (g i).2 T := fun i =>
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp htbox i)).1
    have ht_ltN : ∀ i, t i < N := fun i =>
      lt_of_le_of_lt (Nat.le_of_dvd (Finset.prod_pos fun j _ => (ht_prime j).pos)
        (Finset.dvd_prod_of_mem t (Finset.mem_univ i))) htprod
    have hrat_bounds := multi_fine_ratio_pow_bounds hN hT_lo hkmax
    simp only [Finset.mem_union]
    rcases (hG_sub g hg).2 with ⟨t', ht', hnot_mem⟩ | htop | htiny
    · -- Wall straddling case
      right; right
      have hex_w : ∃ w ∈ C.region.walls, w.2 * Real.log N ≤ ∑ i, w.1 i * Real.log (t' i) := by
        unfold LogRegion.mem at hnot_mem; push Not at hnot_mem; exact hnot_mem
      obtain ⟨w, hw_mem, hw_t'⟩ := hex_w
      have hw_t : ∑ i, w.1 i * Real.log (t i) < w.2 * Real.log N := htmem w hw_mem
      -- Find `i_w` maximizing `|w.1 i|`; must have `0 < |w.1 i_w|`
      have huniv_ne : (Finset.univ : Finset (Fin C.k)).Nonempty := ⟨⟨0, hk1⟩, Finset.mem_univ _⟩
      obtain ⟨i_w, _, hiw_max⟩ := Finset.exists_max_image Finset.univ (fun i : Fin C.k => |w.1 i|) huniv_ne
      have hMw_pos : 0 < |w.1 i_w| := by
        by_contra hle
        have h0 : ∀ i, w.1 i = 0 := fun i => abs_eq_zero.mp (le_antisymm (le_trans (hiw_max i (Finset.mem_univ i)) (not_lt.mp hle)) (abs_nonneg _))
        simp only [h0, zero_mul, Finset.sum_const_zero] at hw_t hw_t'
        linarith only [hw_t, hw_t']
      have hdiff : w.2 * Real.log N - ∑ i, w.1 i * Real.log (t i) ≤ 2 * (C.k : ℝ) * |w.1 i_w| / (T : ℝ) := by
        have h1 : w.2 * Real.log N - ∑ i, w.1 i * Real.log (t i) ≤
            ∑ i, w.1 i * (Real.log (t' i) - Real.log (t i)) := by
          have : ∑ i, w.1 i * (Real.log (t' i) - Real.log (t i)) =
              (∑ i, w.1 i * Real.log (t' i)) - (∑ i, w.1 i * Real.log (t i)) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
          linarith only [hw_t', this]
        calc w.2 * Real.log N - ∑ i, w.1 i * Real.log (t i)
            ≤ ∑ i, w.1 i * (Real.log (t' i) - Real.log (t i)) := h1
          _ ≤ ∑ i, |w.1 i * (Real.log (t' i) - Real.log (t i))| := Finset.sum_le_sum fun i _ => le_abs_self _
          _ ≤ ∑ _i : Fin C.k, |w.1 i_w| * (2 / (T : ℝ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul]
              have ht'_cell : t' i ∈ fineCell (g i).1 (g i).2 T :=
                (Finset.mem_filter.mp (Fintype.mem_piFinset.mp ht' i)).1
              exact mul_le_mul (hiw_max i (Finset.mem_univ i))
                (fineCell_abs_log_sub_le hT1 (ht_cell i) ht'_cell) (abs_nonneg _) (abs_nonneg _)
          _ = 2 * (C.k : ℝ) * |w.1 i_w| / (T : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      refine Finset.mem_biUnion.mpr ⟨w, List.mem_toFinset.mpr hw_mem, Finset.mem_image_of_mem _ ?_⟩
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ht_ltN i), ht_prime i⟩,
        hmin t htmem, htprod, i_w, hMw_pos, fun i => hiw_max i (Finset.mem_univ i),
        by linarith only [hdiff], hw_t⟩
    · -- Top-product straddling case (`N ≤ ∏ (fineHi - 1)`)
      right; left
      refine Finset.mem_Ico.mpr ⟨?_, htprod⟩
      have hhi_mem : ∀ i, fineHi (g i).1 (g i).2 T - 1 ∈ fineCell (g i).1 (g i).2 T := fun i => by
        have hlt := (Finset.mem_Ico.mp (ht_cell i)).2
        have hlo := (Finset.mem_Ico.mp (ht_cell i)).1
        exact Finset.mem_Ico.mpr ⟨by clear hN; omega, by clear hN; omega⟩
      have hprod_le : ((∏ i, (fineHi (g i).1 (g i).2 T - 1) : ℕ) : ℝ) ≤
          (1 + 2 / (T : ℝ)) ^ C.k * ((∏ i, t i : ℕ) : ℝ) := by
        have hpow_prod : (1 + 2 / (T : ℝ)) ^ C.k = ∏ _i : Fin C.k, (1 + 2 / (T : ℝ)) := by simp
        rw [Nat.cast_prod, Nat.cast_prod, hpow_prod, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
          fineCell_ratio_le hT1 (ht_cell i) (hhi_mem i)
      have hN_le : (N : ℝ) ≤ (1 + 2 / (T : ℝ)) ^ C.k * ((∏ i, t i : ℕ) : ℝ) :=
        le_trans (by exact_mod_cast htop) hprod_le
      have hprod_ge : (N : ℝ) * (1 - 2 * (C.k : ℝ) / (T : ℝ)) ≤ ((∏ i, t i : ℕ) : ℝ) := by
        have h1 : (N : ℝ) / (1 + 2 / (T : ℝ)) ^ C.k ≤ ((∏ i, t i : ℕ) : ℝ) :=
          (div_le_iff₀' (pow_pos (by positivity) C.k)).mpr hN_le
        have h2 := mul_le_mul_of_nonneg_left hrat_bounds.2.2 hNpos.le
        rw [mul_one_div] at h2; exact le_trans h2 h1
      have hfl := Nat.lt_floor_add_one (2 * (C.k : ℝ) * (N : ℝ) / (T : ℝ))
      have hsub_R : (N : ℝ) - (⌊2 * (C.k : ℝ) * (N : ℝ) / (T : ℝ)⌋₊ : ℝ) - 1 < ((∏ i, t i : ℕ) : ℝ) := by
        linarith only [hprod_ge, hfl, show (N : ℝ) * (1 - 2 * (C.k : ℝ) / (T : ℝ)) =
          (N : ℝ) - 2 * (C.k : ℝ) * (N : ℝ) / (T : ℝ) by ring]
      by_cases hbig : ⌊2 * (C.k : ℝ) * (N : ℝ) / (T : ℝ)⌋₊ + 1 ≤ N
      · have hcast : ((N - ⌊2 * (C.k : ℝ) * (N : ℝ) / (T : ℝ)⌋₊ - 1 : ℕ) : ℝ) =
            (N : ℝ) - (⌊2 * (C.k : ℝ) * (N : ℝ) / (T : ℝ)⌋₊ : ℝ) - 1 := by
          rw [Nat.cast_sub (by clear hN; omega), Nat.cast_sub (by clear hN; omega), Nat.cast_one]
        rw [← hcast] at hsub_R
        exact le_of_lt (by exact_mod_cast hsub_R)
      · have h0 : N - ⌊2 * (C.k : ℝ) * (N : ℝ) / (T : ℝ)⌋₊ - 1 = 0 := by clear hN; omega
        rw [h0]; exact Nat.zero_le _
    · -- Tiny-product case (`∏ fineLo < N / L^{108}`)
      left
      refine Finset.mem_Ico.mpr ⟨Finset.prod_pos fun i _ => (ht_prime i).pos, ?_⟩
      have hlo_mem : ∀ i, fineLo (g i).1 (g i).2 T ∈ fineCell (g i).1 (g i).2 T := fun i =>
        Finset.mem_Ico.mpr ⟨le_rfl, lt_of_le_of_lt (Finset.mem_Ico.mp (ht_cell i)).1 (Finset.mem_Ico.mp (ht_cell i)).2⟩
      have hprod_le : ((∏ i, t i : ℕ) : ℝ) ≤ (1 + 2 / (T : ℝ)) ^ C.k * ((∏ i, fineLo (g i).1 (g i).2 T : ℕ) : ℝ) := by
        have hpow_prod : (1 + 2 / (T : ℝ)) ^ C.k = ∏ _i : Fin C.k, (1 + 2 / (T : ℝ)) := by simp
        rw [Nat.cast_prod, Nat.cast_prod, hpow_prod, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ =>
          fineCell_ratio_le hT1 (hlo_mem i) (ht_cell i)
      have hlt2 : ((∏ i, t i : ℕ) : ℝ) < 2 * (N : ℝ) / (Real.log N) ^ (108 : ℝ) := by
        calc ((∏ i, t i : ℕ) : ℝ)
            ≤ (1 + 2 / (T : ℝ)) ^ C.k * ((∏ i, fineLo (g i).1 (g i).2 T : ℕ) : ℝ) := hprod_le
          _ < 2 * ((N : ℝ) / (Real.log N) ^ (108 : ℝ)) :=
              mul_lt_mul'' hrat_bounds.2.1 htiny (pow_nonneg (by positivity) _) (Nat.cast_nonneg _)
          _ = 2 * (N : ℝ) / (Real.log N) ^ (108 : ℝ) := by ring
      have hfl := Nat.lt_floor_add_one (2 * (N : ℝ) / (Real.log N) ^ (108 : ℝ))
      have hlt_nat : ((∏ i, t i : ℕ) : ℝ) < ((⌊2 * (N : ℝ) / (Real.log N) ^ (108 : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; linarith only [hlt2, hfl]
      exact_mod_cast hlt_nat
  -- Bound the three cardinalities
  have hcard_tiny : (S_tiny.card : ℝ) ≤ (N : ℝ) / (2 * (Real.log N) ^ (95 : ℝ)) := by
    have h1 : (S_tiny.card : ℝ) ≤ 2 * (N : ℝ) / (Real.log N) ^ (108 : ℝ) := by
      have hnat : S_tiny.card ≤ ⌊2 * (N : ℝ) / (Real.log N) ^ (108 : ℝ)⌋₊ := by
        dsimp only [S_tiny]; rw [Nat.card_Ico]; clear hN; omega
      exact le_trans (Nat.cast_le.mpr hnat) (Nat.floor_le (by positivity))
    refine le_trans h1 ?_
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (mul_pos (by norm_num) (Real.rpow_pos_of_pos hLpos _))]
    have hpow : (Real.log N) ^ (108 : ℝ) = (Real.log N) ^ (95 : ℝ) * (Real.log N) ^ (13 : ℝ) := by
      rw [← Real.rpow_add hLpos]; norm_num
    have h4le : (4 : ℝ) ≤ (Real.log N) ^ (13 : ℝ) := by
      have h1 : (Real.log N) ^ (1 : ℝ) ≤ (Real.log N) ^ (13 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      rw [Real.rpow_one] at h1; linarith only [h1, hL1000]
    rw [hpow]
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4le hNpos.le) (Real.rpow_nonneg hLpos.le (95 : ℝ))
    linarith only [hm,
      show 2 * (N : ℝ) * (2 * (Real.log N) ^ (95 : ℝ)) = 4 * (N : ℝ) * (Real.log N) ^ (95 : ℝ) by ring,
      show (N : ℝ) * ((Real.log N) ^ (95 : ℝ) * (Real.log N) ^ (13 : ℝ)) =
        (Real.log N) ^ (13 : ℝ) * (N : ℝ) * (Real.log N) ^ (95 : ℝ) by ring]
  have hcard_top : (S_top.card : ℝ) ≤ (N : ℝ) / (2 * (Real.log N) ^ (95 : ℝ)) := by
    have hnat : S_top.card ≤ ⌊2 * (C.k : ℝ) * (N : ℝ) / (T : ℝ)⌋₊ + 1 := by
      dsimp only [S_top]; rw [Nat.card_Ico]; clear hN; omega
    have h1 : (S_top.card : ℝ) ≤ 2 * (C.k : ℝ) * (N : ℝ) / (T : ℝ) + 1 := by
      have h2 : (S_top.card : ℝ) ≤ (⌊2 * (C.k : ℝ) * (N : ℝ) / (T : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast hnat
      linarith only [h2, Nat.floor_le (show 0 ≤ 2 * (C.k : ℝ) * (N : ℝ) / (T : ℝ) by positivity)]
    have h2 : 2 * (C.k : ℝ) * (N : ℝ) / (T : ℝ) ≤ (N : ℝ) / (4 * (Real.log N) ^ (95 : ℝ)) := by
      have h3 : 2 * (C.k : ℝ) * (N : ℝ) / (T : ℝ) ≤ 41800 * (N : ℝ) / (Real.log N) ^ (100 : ℝ) :=
        div_le_div₀ (by positivity) (by
          have hkR : (C.k : ℝ) ≤ 20900 := by exact_mod_cast hkmax
          nlinarith only [hkR, hNpos])
          (Real.rpow_pos_of_pos hLpos _) hT_lo
      refine le_trans h3 ?_
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hLpos _) (mul_pos (by norm_num) (Real.rpow_pos_of_pos hLpos _))]
      have hpow : (Real.log N) ^ (100 : ℝ) = (Real.log N) ^ (95 : ℝ) * (Real.log N) ^ 5 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hLpos]; norm_num
      have hconst : (4 * 41800 : ℝ) ≤ (Real.log N) ^ 5 := by
        have h5 : (1000 : ℝ) ^ 5 ≤ (Real.log N) ^ 5 := pow_le_pow_left₀ (by norm_num) hL1000.le 5
        linarith only [h5, show (4 * 41800 : ℝ) = 167200 by norm_num,
          show (1000 : ℝ) ^ 5 = 10 ^ 15 by norm_num]
      rw [hpow]
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hNpos.le) (Real.rpow_nonneg hLpos.le (95 : ℝ))
      linarith only [hm,
        show 41800 * (N : ℝ) * (4 * (Real.log N) ^ (95 : ℝ)) = 4 * 41800 * (N : ℝ) * (Real.log N) ^ (95 : ℝ) by ring,
        show (N : ℝ) * ((Real.log N) ^ (95 : ℝ) * (Real.log N) ^ 5) =
          (Real.log N) ^ 5 * (N : ℝ) * (Real.log N) ^ (95 : ℝ) by ring]
    have h1_le : (1 : ℝ) ≤ (N : ℝ) / (4 * (Real.log N) ^ (95 : ℝ)) := by
      rw [le_div_iff₀ (mul_pos (by norm_num) (Real.rpow_pos_of_pos hLpos _)), one_mul]
      have hdom : (4 : ℝ) * (1 + Real.log N) ^ 95 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
        refine deep_rpow_dominates hN (by norm_num) ?_ (by decide) ?_
        · have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
          have hE : (4 : ℝ) ≤ (E 2 13015 : ℝ) := by
            have : 4 ≤ E 2 13015 := le_trans (by rw [E_one]; norm_num : 4 ≤ E 1 1)
              (le_trans (E_mono_index (by decide) 1) (E_strictMono 2 (by decide)).le)
            exact_mod_cast this
          linarith only [h1, hE]
        · have h10 : (10 : ℝ) ≤ (E 1 330 : ℝ) := by
            have : 10 ≤ E 1 330 := by
              rw [E_one]; exact le_trans (by norm_num : 10 ≤ 10 ^ 1) (nat_pow_le_ten_pow (by decide))
            exact_mod_cast this
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10) h10
          linarith only [this]
      have hL95 : (Real.log N) ^ (95 : ℝ) ≤ (1 + Real.log N) ^ 95 := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow hLpos.le (by linarith only [hLpos]) (by norm_num)
      have hNhalf : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) := by
        calc (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      linarith only [hdom, hNhalf, mul_le_mul_of_nonneg_left hL95 (by norm_num : (0 : ℝ) ≤ 4)]
    have hhalf : (N : ℝ) / (4 * (Real.log N) ^ (95 : ℝ)) + (N : ℝ) / (4 * (Real.log N) ^ (95 : ℝ)) =
        (N : ℝ) / (2 * (Real.log N) ^ (95 : ℝ)) := by
      rw [← add_div, ← two_mul,
        show 4 * (Real.log N) ^ (95 : ℝ) = 2 * (2 * (Real.log N) ^ (95 : ℝ)) by ring,
        mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    linarith only [h1, h2, h1_le, hhalf]
  have hcard_walls : (S_walls.card : ℝ) ≤ (N : ℝ) / (Real.log N) ^ (95 : ℝ) := by
    have hbiU : (S_walls.card : ℝ) ≤ ∑ w ∈ C.region.walls.toFinset, ((wallTuples w).card : ℝ) := by
      have h1 : S_walls.card ≤ ∑ w ∈ C.region.walls.toFinset, ((wallTuples w).image (fun t => ∏ i, t i)).card :=
        Finset.card_biUnion_le
      have h2 : ∑ w ∈ C.region.walls.toFinset, ((wallTuples w).image (fun t => ∏ i, t i)).card ≤
          ∑ w ∈ C.region.walls.toFinset, (wallTuples w).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le
      exact_mod_cast le_trans h1 h2
    have heach_w : ∀ w ∈ C.region.walls.toFinset,
        ((wallTuples w).card : ℝ) ≤ (N : ℝ) / (2 * (deepColumn.walls : ℝ) * (Real.log N) ^ (95 : ℝ)) := by
      intro w _
      by_cases hex : ∃ i_w : Fin C.k, 0 < |w.1 i_w| ∧ ∀ i, |w.1 i| ≤ |w.1 i_w|
      · obtain ⟨i_w, hMw_pos, hMw_max⟩ := hex
        have hsub_w : wallTuples w ⊆ (Fintype.piFinset (fun _ : Fin C.k => P_N)).filter (fun t =>
            (∀ i, (N : ℝ) ^ deepColumn.α ≤ (t i : ℝ)) ∧ ∏ i, t i < N ∧
            w.2 * Real.log N - 2 * (C.k : ℝ) * |w.1 i_w| / (T : ℝ) ≤ ∑ i, w.1 i * Real.log (t i) ∧
            ∑ i, w.1 i * Real.log (t i) < w.2 * Real.log N) := by
          intro t ht
          obtain ⟨htpi, htmin, htprod, i_w', _, hiw'_max, hlo', hhi'⟩ := Finset.mem_filter.mp ht
          have heq_M : |w.1 i_w'| = |w.1 i_w| := le_antisymm (hMw_max i_w') (hiw'_max i_w)
          rw [heq_M] at hlo'
          exact Finset.mem_filter.mpr ⟨htpi, htmin, htprod, hlo', hhi'⟩
        exact le_trans (by exact_mod_cast Finset.card_le_card hsub_w)
          (single_wall_bdry_card_le hN hk1 hkmax hT_lo w hMw_pos hMw_max)
      · have hemp : wallTuples w = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro t ht
          obtain ⟨_, _, _, i_w, hpos, hmax, _, _⟩ := Finset.mem_filter.mp ht
          exact hex ⟨i_w, hpos, hmax⟩
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        have hwalls_pos : (0 : ℝ) < (deepColumn.walls : ℝ) := by
          change (0 : ℝ) < ((10 ^ 10 : ℕ) : ℝ); positivity
        positivity
    have hcard_list : (C.region.walls.toFinset.card : ℝ) ≤ (deepColumn.walls : ℝ) := by
      exact_mod_cast le_trans (List.toFinset_card_le C.region.walls) hwalls
    have hwalls_pos : (0 : ℝ) < (deepColumn.walls : ℝ) := by
      change (0 : ℝ) < ((10 ^ 10 : ℕ) : ℝ); positivity
    calc (S_walls.card : ℝ)
        ≤ ∑ _w ∈ C.region.walls.toFinset, (N : ℝ) / (2 * (deepColumn.walls : ℝ) * (Real.log N) ^ (95 : ℝ)) :=
          le_trans hbiU (Finset.sum_le_sum heach_w)
      _ = (C.region.walls.toFinset.card : ℝ) * ((N : ℝ) / (2 * (deepColumn.walls : ℝ) * (Real.log N) ^ (95 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (deepColumn.walls : ℝ) * ((N : ℝ) / (2 * (deepColumn.walls : ℝ) * (Real.log N) ^ (95 : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_list (by positivity)
      _ = (N : ℝ) / (2 * (Real.log N) ^ (95 : ℝ)) := by
          rw [mul_div_assoc',
            show 2 * (deepColumn.walls : ℝ) * (Real.log N) ^ (95 : ℝ) =
              (deepColumn.walls : ℝ) * (2 * (Real.log N) ^ (95 : ℝ)) by ring,
            mul_div_mul_left _ _ hwalls_pos.ne']
      _ ≤ (N : ℝ) / (Real.log N) ^ (95 : ℝ) :=
          div_le_div_of_nonneg_left hNpos.le (Real.rpow_pos_of_pos hLpos _)
            (by have := Real.rpow_pos_of_pos hLpos (95 : ℝ); linarith only [this])
  have hScard : (S_prod.card : ℝ) ≤ 2 * (N : ℝ) / (Real.log N) ^ (95 : ℝ) := by
    have h1 : S_prod.card ≤ S_tiny.card + S_top.card + S_walls.card := by
      have hsub := Finset.card_le_card hS_cover
      have hu1 := Finset.card_union_le S_tiny (S_top ∪ S_walls)
      have hu2 := Finset.card_union_le S_top S_walls
      clear hN; omega
    have h1R : (S_prod.card : ℝ) ≤ (S_tiny.card : ℝ) + (S_top.card : ℝ) + (S_walls.card : ℝ) := by
      exact_mod_cast h1
    have hsum2 : (N : ℝ) / (2 * (Real.log N) ^ (95 : ℝ)) + (N : ℝ) / (2 * (Real.log N) ^ (95 : ℝ)) +
        (N : ℝ) / (Real.log N) ^ (95 : ℝ) = 2 * (N : ℝ) / (Real.log N) ^ (95 : ℝ) := by
      rw [← add_div, ← two_mul,
        mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), ← add_div, ← two_mul]
    linarith only [h1R, hcard_tiny, hcard_top, hcard_walls, hsum2]
  have hdisc := sum_disc_bounded_subset_le (N := N) (D := D) (F := deepColumn.F) (M := Real.log N)
    deepF_nonneg hLpos.le hD_le_N hlam hS_ltN hw_le
  exact le_trans hdisc (multi_bdry_disc_dom hN hScard)

end GoldbachBelowTwo.Distribution.TransferPP
