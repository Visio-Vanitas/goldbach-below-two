import GoldbachBelowTwo.Distribution.TransferPP.HBTuple

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Type I dyadic box bound and Type II fine-grid boundary bound for `PrimeSeqHB`

Layer 2b:
* `hb_dyadic_typeI_bound`: bounds any Type I dyadic Heath–Brown box (having a smooth/log variable
  with `2^{e r₀} ≥ N^{0.36}`) via `typeI_hb_singleton_bound`.
* `hb_typeII_bdry_bound`: bounds the union of all non-interior Type II fine-grid boxes at
  `T_HB = ⌈(log N)^{4_300_000}⌉₊` via `sum_disc_divK7_subset_le`.
-/

open Finset Real
open scoped BigOperators

namespace GoldbachBelowTwo.Distribution.TransferPP

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.RoughSWProof

/-! ### Helper: bounding `divK m n` for `m ≤ 6` by `divK 6 n` and `divK 5 n` -/

theorem divK_mono_left {a b n : ℕ} (hab : a ≤ b) (hn : 1 ≤ n) : divK a n ≤ divK b n := by
  induction hab with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [divK_succ_eq]
    have hmem : (1, n) ∈ n.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul n, by omega⟩
    have hle := Finset.single_le_sum (f := fun ab : ℕ × ℕ => divK k ab.2) (fun _ _ => Nat.zero_le _) hmem
    exact le_trans ih hle

/-- Bound on `hbFactor` product over a subset of `Fin (2 * j)` (at most one `log` factor). -/
theorem abs_prod_hbFactor_le {Z w : ℝ} {j N : ℕ} (S : Finset (Fin (2 * j)))
    {x : Fin (2 * j) → ℕ} (hx1 : ∀ r ∈ S, 1 ≤ x r) (hxN : ∀ r ∈ S, x r ≤ N) :
    |∏ r ∈ S, hbFactor Z w j r (x r)| ≤ 1 + Real.log N := by
  have hLnn : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rw [Finset.abs_prod]
  have hpt : ∀ r ∈ S, |hbFactor Z w j r (x r)| ≤ if r.1 + 1 = 2 * j then 1 + Real.log N else 1 := by
    intro r hr
    have h1 := hbFactor_abs_le (Z := Z) (w := w) r (hx1 r hr) (hxN r hr)
    split_ifs at h1 ⊢ <;> linarith only [h1]
  calc ∏ r ∈ S, |hbFactor Z w j r (x r)|
      ≤ ∏ r ∈ S, (if r.1 + 1 = 2 * j then 1 + Real.log N else 1) :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hpt
    _ ≤ 1 + Real.log N := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        have hcard : (S.filter (fun r : Fin (2 * j) => r.1 + 1 = 2 * j)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun a ha b hb => ?_
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          exact Fin.ext (by omega)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
        · rw [h0, pow_zero]; linarith only [hLnn]
        · rw [h1, pow_one]

/-! ### Type I dyadic Heath–Brown box bound -/

private theorem typeI_box_dom {N : ℕ} (hN : deepColumn.N₀ ≤ N) :
    40 * deepColumn.F * (1 + Real.log N) ^ 13 * (N : ℝ) ^ (965 / 1000 : ℝ) +
    32 * deepColumn.F * (1 + Real.log N) ^ 15 * (N : ℝ) *
      Real.exp (-(2 * (Real.log (Real.log N)) ^ 2)) ≤
    (N : ℝ) / (84 * (2 * (1 + Real.log N)) ^ 6 * (Real.log N) ^ (2_140_000 : ℝ)) := by
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  set L1 : ℝ := 1 + Real.log N with hL1_def
  have hL1_nn : 0 ≤ L1 := by rw [hL1_def]; linarith only [hLpos]
  obtain ⟨F0, hF0⟩ : ∃ F0 : ℝ, F0 = deepColumn.F := ⟨_, rfl⟩
  rw [← hF0]
  have hFpos : 0 < F0 := by
    rw [hF0, deepColumn_F_eq]; generalize ((10 : ℕ) ^ 13007) = k; exact ten_pow_pos k
  have hlogF : Real.log F0 ≤ (E 2 13008 : ℝ) := by rw [hF0]; exact log_deepF_le_E2_13008
  have hlogC_le : ∀ c : ℝ, 0 < c → c ≤ 10 ^ 7 → Real.log (c * F0) ≤ (E 2 13015 : ℝ) := by
    intro c hc0 hcle
    rw [Real.log_mul hc0.ne' hFpos.ne']
    have hc_log : Real.log c ≤ 10 ^ 7 :=
      le_trans (le_trans (Real.log_le_sub_one_of_pos hc0) (by linarith only [hcle])) (by linarith only [hcle])
    have hE : (10 : ℝ) ^ 7 + (E 2 13008 : ℝ) ≤ (E 2 13015 : ℝ) := by
      have h1 : 10 ^ 7 ≤ E 2 13014 := le_trans (by rw [E_one] : 10 ^ 7 ≤ E 1 7)
        (le_trans (E_mono_index (by decide) 7) (E_strictMono 2 (by decide)).le)
      have h2 : E 2 13008 ≤ E 2 13014 := (E_strictMono 2 (by decide)).le
      have h3 : 2 * E 2 13014 ≤ E 2 13015 := by
        have hk : 1 < 10 ^ 13014 := lt_of_lt_of_le (by norm_num : 1 < 10 ^ 1) (nat_pow_le_ten_pow (by decide))
        have hlt := E2_mul_pow_lt_E2_succ hk
        have : 2 * E 2 13014 ≤ E 2 13014 * 10 ^ 1 := by omega
        exact le_trans this hlt.le
      have hnat : 10 ^ 7 + E 2 13008 ≤ E 2 13015 := by omega
      exact_mod_cast hnat
    linarith only [hc_log, hlogF, hE]
  obtain ⟨m214, hm214⟩ : ∃ m : ℕ, m = 2_140_000 := ⟨_, rfl⟩
  obtain ⟨m214_19, hm214_19⟩ : ∃ m : ℕ, m = 2_140_019 := ⟨_, rfl⟩
  have hLpow_eq : (Real.log N) ^ (2_140_000 : ℝ) = (Real.log N) ^ m214 := by
    rw [← Real.rpow_natCast, hm214]; norm_num
  have hLpow_le : (Real.log N) ^ m214 ≤ L1 ^ m214 :=
    pow_le_pow_left₀ hLpos.le (by rw [hL1_def]; linarith only [hLpos]) m214
  have hden_pos : 0 < 84 * (2 * L1) ^ 6 * (Real.log N) ^ m214 := by positivity
  -- Term 1: `40 * F0 * L1^13 * N^{0.965} ≤ N / (2 * den)`
  have hT1 : 40 * F0 * L1 ^ 13 * (N : ℝ) ^ (965 / 1000 : ℝ) ≤
      (N : ℝ) / (2 * (84 * (2 * L1) ^ 6 * (Real.log N) ^ m214)) := by
    rw [le_div_iff₀ (by positivity)]
    have hdom : (2 * 84 * 64 * 40 * F0) * L1 ^ m214_19 ≤ (N : ℝ) ^ (35 / 1000 : ℝ) := by
      rw [hL1_def]
      refine deep_rpow_dominates hN (by positivity)
        (hlogC_le (2 * 84 * 64 * 40) (by norm_num) (by norm_num))
        (by rw [hm214_19]; decide) ?_
      have h100 : (100 : ℝ) ≤ (E 1 330 : ℝ) := by
        have : 100 ≤ E 1 330 := by
          rw [E_one]; exact le_trans (by norm_num : 100 ≤ 10 ^ 2) (nat_pow_le_ten_pow (by decide))
        exact_mod_cast this
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 100) h100
      linarith only [this]
    have hN35 : (N : ℝ) ^ (35 / 1000 : ℝ) * (N : ℝ) ^ (965 / 1000 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    have hpow_add : L1 ^ 19 * L1 ^ m214 = L1 ^ m214_19 := by
      rw [← pow_add, show 19 + m214 = m214_19 by rw [hm214, hm214_19]]
    have h1 : (2 * 84 * 64 * 40 * F0) * L1 ^ 19 * (Real.log N) ^ m214 ≤ (N : ℝ) ^ (35 / 1000 : ℝ) := by
      calc (2 * 84 * 64 * 40 * F0) * L1 ^ 19 * (Real.log N) ^ m214
          ≤ (2 * 84 * 64 * 40 * F0) * L1 ^ 19 * L1 ^ m214 :=
            mul_le_mul_of_nonneg_left hLpow_le (by positivity)
        _ = (2 * 84 * 64 * 40 * F0) * L1 ^ m214_19 := by rw [mul_assoc, hpow_add]
        _ ≤ (N : ℝ) ^ (35 / 1000 : ℝ) := hdom
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (N : ℝ) ^ (965 / 1000 : ℝ) by positivity)
    linarith only [h2, hN35, show 40 * F0 * L1 ^ 13 * (N : ℝ) ^ (965 / 1000 : ℝ) *
      (2 * (84 * (2 * L1) ^ 6 * (Real.log N) ^ m214)) =
      2 * 84 * 64 * 40 * F0 * L1 ^ 19 * (Real.log N) ^ m214 * (N : ℝ) ^ (965 / 1000 : ℝ) by ring]
  -- Term 2: `32 * F0 * L1^15 * N * exp(-2 t^2) ≤ N / (2 * den)`
  have hT2 : 32 * F0 * L1 ^ 15 * (N : ℝ) * Real.exp (-(2 * (Real.log (Real.log N)) ^ 2)) ≤
      (N : ℝ) / (2 * (84 * (2 * L1) ^ 6 * (Real.log N) ^ m214)) := by
    have hdom := deep_exp_neg_sq_log_dominates_big hN (C := 2 * 84 * 64 * 32 * F0) (B := 21) (M := m214)
      (by positivity) (hlogC_le (2 * 84 * 64 * 32) (by norm_num) (by norm_num))
      (by decide) (by rw [hm214]; decide)
    rw [le_div_iff₀ (by positivity)]
    have hdom' := (le_div_iff₀ (real_pow_pos hLpos m214)).mp hdom
    have hmul := mul_le_mul_of_nonneg_right hdom' hNpos.le
    rw [one_mul, ← hL1_def] at hmul
    linarith only [hmul, show 32 * F0 * L1 ^ 15 * (N : ℝ) * Real.exp (-(2 * (Real.log (Real.log N)) ^ 2)) *
      (2 * (84 * (2 * L1) ^ 6 * (Real.log N) ^ m214)) =
      2 * 84 * 64 * 32 * F0 * L1 ^ 21 * Real.exp (-(2 * (Real.log (Real.log N)) ^ 2)) *
        (Real.log N) ^ m214 * (N : ℝ) by ring]
  rw [hLpow_eq]
  have hhalf : (N : ℝ) / (2 * (84 * (2 * L1) ^ 6 * (Real.log N) ^ m214)) +
      (N : ℝ) / (2 * (84 * (2 * L1) ^ 6 * (Real.log N) ^ m214)) =
      (N : ℝ) / (84 * (2 * L1) ^ 6 * (Real.log N) ^ m214) := by
    rw [← add_div, ← two_mul, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  linarith only [hT1, hT2, hhalf]

open Classical in
private theorem hb_dyadic_typeI_split {N D A t j : ℕ} (Z : ℝ) (lam β : ℕ → ℝ) (sM : Finset ℕ)
    (e : Fin (2 * j) → ℕ) (r₀ : Fin (2 * j)) :
    let ι := {r : Fin (2 * j) // r ≠ r₀}
    let boxY := Fintype.piFinset (fun r : ι => Finset.Ico (2 ^ (e r.1)) (2 ^ (e r.1 + 1)))
    let prodY : (ι → ℕ) → ℕ := fun y => ∏ r : ι, y r
    let coeffY : (ι → ℕ) → ℝ := fun y => ∏ r : ι, hbFactor Z (wDeep N) j r.1 (y r)
    let A_y : (ι → ℕ) → ℕ := fun y => max (2 ^ (e r₀)) ((A + prodY y - 1) / prodY y)
    let B_y : (ι → ℕ) → ℕ := fun y => min (2 ^ (e r₀ + 1)) ((t + prodY y - 1) / prodY y)
    ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ m ∈ sM, β m *
          ∑ x ∈ (Fintype.piFinset (fun r : Fin (2 * j) => Finset.Ico (2 ^ (e r)) (2 ^ (e r + 1)))).filter
              (fun x => A ≤ ∏ r, x r ∧ ∏ r, x r < t),
            (∏ r, hbFactor Z (wDeep N) j r (x r)) * apDiscTerm N d (m * ∏ r, x r) =
      ∑ m ∈ sM, β m * ∑ y ∈ boxY, coeffY y *
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
          ∑ n ∈ Finset.Ico (A_y y) (B_y y),
            hbFactor Z (wDeep N) j r₀ n * apDiscTerm N d (n * (m * prodY y)) := by
  intro ι boxY prodY coeffY A_y B_y
  have hprodY_pos : ∀ y ∈ boxY, 1 ≤ prodY y := fun y hy => by
    dsimp only [prodY]
    refine Finset.one_le_prod fun r _ => ?_
    exact le_trans (Nat.one_le_pow (e r.1) 2 (by decide)) (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hy r)).1
  have hinner : ∀ (d m : ℕ),
      ∑ x ∈ (Fintype.piFinset (fun r : Fin (2 * j) => Finset.Ico (2 ^ (e r)) (2 ^ (e r + 1)))).filter
          (fun x => A ≤ ∏ r, x r ∧ ∏ r, x r < t),
        (∏ r, hbFactor Z (wDeep N) j r (x r)) * apDiscTerm N d (m * ∏ r, x r) =
      ∑ y ∈ boxY, coeffY y * ∑ n ∈ Finset.Ico (A_y y) (B_y y),
        hbFactor Z (wDeep N) j r₀ n * apDiscTerm N d (n * (m * prodY y)) := by
    intro d m
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun x => ⟨fun r : ι => x r.1, x r₀⟩)
      (fun yn r => if h : r = r₀ then yn.2 else yn.1 ⟨r, h⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxbox, hlo, hhi⟩ := Finset.mem_filter.mp hx
      have hy : (fun r : ι => x r.1) ∈ boxY :=
        Fintype.mem_piFinset.mpr fun r => Fintype.mem_piFinset.mp hxbox r.1
      have hpy : 1 ≤ prodY (fun r : ι => x r.1) := hprodY_pos _ hy
      have hpx : ∏ r, x r = x r₀ * prodY (fun r : ι => x r.1) := by
        dsimp only [prodY]
        rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ r₀)]
        congr 1
        refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro r _; exact ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩
        · intro _ _; rfl
      rw [hpx] at hlo hhi
      have hxr0 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxbox r₀)
      refine Finset.mem_sigma.mpr ⟨hy, Finset.mem_Ico.mpr ⟨max_le_iff.mpr ?_, lt_min_iff.mpr ?_⟩⟩
      · dsimp only
        refine ⟨hxr0.1, ?_⟩
        set P := prodY (fun r : ι => x r.1)
        have hP : 0 < P := hpy
        have hlt : A + P - 1 < (x r₀ + 1) * P := by
          have : (x r₀ + 1) * P = x r₀ * P + P := by ring
          omega
        have hq := (Nat.div_lt_iff_lt_mul hP).mpr hlt
        omega
      · dsimp only
        refine ⟨hxr0.2, ?_⟩
        set P := prodY (fun r : ι => x r.1)
        have hP : 0 < P := hpy
        have hlt : (x r₀ + 1) * P ≤ t + P - 1 := by
          have : (x r₀ + 1) * P = x r₀ * P + P := by ring
          omega
        have hlt2 : x r₀ + 1 ≤ (t + P - 1) / P := (Nat.le_div_iff_mul_le hP).mpr hlt
        omega
    · intro yn hyn
      obtain ⟨hy, hn⟩ := Finset.mem_sigma.mp hyn
      have hpy : 1 ≤ prodY yn.1 := hprodY_pos _ hy
      obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hn
      have hn_box : yn.2 ∈ Finset.Ico (2 ^ (e r₀)) (2 ^ (e r₀ + 1)) :=
        Finset.mem_Ico.mpr ⟨le_trans (le_max_left _ _) hn_lo, lt_of_lt_of_le hn_hi (min_le_left _ _)⟩
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r => ?_, ?_⟩
      · split_ifs with h
        · subst h; exact hn_box
        · exact Fintype.mem_piFinset.mp hy ⟨r, h⟩
      · have hprod : ∏ r, (if h : r = r₀ then yn.2 else yn.1 ⟨r, h⟩) = yn.2 * prodY yn.1 := by
          dsimp only [prodY]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
          simp only [↓reduceDIte]
          congr 1
          refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro r _; exact ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩
          · intro r hr; simp only [(Finset.mem_erase.mp hr).1, ↓reduceDIte]
        rw [hprod]
        set P := prodY yn.1
        have hP : 0 < P := hpy
        have h1 : (A + P - 1) / P ≤ yn.2 := le_trans (le_max_right _ _) hn_lo
        have h2 : yn.2 < (t + P - 1) / P := lt_of_lt_of_le hn_hi (min_le_right _ _)
        have hlo : A ≤ yn.2 * P := by
          have hdiv := Nat.div_add_mod (A + P - 1) P
          have hmod := Nat.mod_lt (A + P - 1) hP
          have hmul := Nat.mul_le_mul_right P h1
          have : (A + P - 1) / P * P = P * ((A + P - 1) / P) := mul_comm _ _
          omega
        have hhi : yn.2 * P < t := by
          have hmul : (yn.2 + 1) * P ≤ t + P - 1 :=
            le_trans (Nat.mul_le_mul_right P h2) (Nat.div_mul_le_self _ _)
          have : (yn.2 + 1) * P = yn.2 * P + P := by ring
          omega
        exact ⟨hlo, hhi⟩
    · intro x _
      funext r; dsimp only; split_ifs with h
      · subst h; rfl
      · rfl
    · intro yn _
      ext1
      · funext r; simp [r.2]
      · simp
    · intro x _
      have hpx : ∏ r, x r = x r₀ * prodY (fun r : ι => x r.1) := by
        dsimp only [prodY]
        rw [← Finset.mul_prod_erase Finset.univ x (Finset.mem_univ r₀)]
        congr 1
        refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro r _; exact ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩
        · intro _ _; rfl
      have hpf : ∏ r, hbFactor Z (wDeep N) j r (x r) =
          coeffY (fun r : ι => x r.1) * hbFactor Z (wDeep N) j r₀ (x r₀) := by
        dsimp only [coeffY]
        rw [← Finset.mul_prod_erase Finset.univ (fun r => hbFactor Z (wDeep N) j r (x r)) (Finset.mem_univ r₀),
          mul_comm]
        congr 1
        refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro r _; exact ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩
        · intro _ _; rfl
      rw [hpx, hpf, show m * (x r₀ * prodY (fun r : ι => x r.1)) = x r₀ * (m * prodY (fun r : ι => x r.1)) by ring]
      ring
  simp_rw [hinner]
  have hcomm1 : ∀ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N),
      lam d * ∑ m ∈ sM, β m * ∑ y ∈ boxY, coeffY y *
        ∑ n ∈ Finset.Ico (A_y y) (B_y y), hbFactor Z (wDeep N) j r₀ n * apDiscTerm N d (n * (m * prodY y)) =
      ∑ m ∈ sM, β m * ∑ y ∈ boxY, coeffY y *
        (lam d * ∑ n ∈ Finset.Ico (A_y y) (B_y y), hbFactor Z (wDeep N) j r₀ n * apDiscTerm N d (n * (m * prodY y))) := by
    intro d _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [Finset.sum_congr rfl hcomm1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum]

open Classical in
/-- Type I dyadic Heath–Brown box bound: when some smooth/log coordinate `r₀` (`j ≤ r₀.1`)
satisfies `2^{e r₀} ≥ N^{0.36}`, the box error is `≤ N / (84 * (2(1+L))^6 * L^{2_140_000})`. -/
theorem hb_dyadic_typeI_bound {N D A B t M j : ℕ}
    (hN : deepColumn.N₀ ≤ N) (hD : D = ⌊(N : ℝ) ^ (32 / 100 : ℝ)⌋₊)
    (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    {lam β : ℕ → ℝ} (hlam : ∀ d, |lam d| ≤ deepColumn.F * tau d ^ 2)
    {sM : Finset ℕ} (hβ_sum : ∑ m ∈ sM, |β m| ≤ 2 * (M : ℝ))
    (hAt : A ≤ t) (htB : t ≤ B) (hB_le : B ≤ N) (hMB : (M : ℝ) * (B : ℝ) ≤ 2 * (N : ℝ))
    {e : Fin (2 * j) → ℕ}
    {r₀ : Fin (2 * j)} (hr₀_ge : j ≤ r₀.1)
    (hr₀_big : (N : ℝ) ^ (36 / 100 : ℝ) ≤ ((2 ^ (e r₀) : ℕ) : ℝ)) :
    |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ m ∈ sM, β m *
          ∑ x ∈ (Fintype.piFinset (fun r : Fin (2 * j) => Finset.Ico (2 ^ (e r)) (2 ^ (e r + 1)))).filter
              (fun x => A ≤ ∏ r, x r ∧ ∏ r, x r < t),
            (∏ r, hbFactor ((2 * N : ℝ) ^ ((1 : ℝ) / 3)) (wDeep N) j r (x r)) *
              apDiscTerm N d (m * ∏ r, x r)| ≤
      (N : ℝ) / (84 * (2 * (1 + Real.log N)) ^ 6 * (Real.log N) ^ (2_140_000 : ℝ)) := by
  set Z : ℝ := (2 * N : ℝ) ^ ((1 : ℝ) / 3)
  set L1 : ℝ := 1 + Real.log N with hL1_def
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by clear hN; omega : 0 < N)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  have hL1_nn : 0 ≤ L1 := by rw [hL1_def]; linarith only [hLpos]
  let ι := {r : Fin (2 * j) // r ≠ r₀}
  set boxY := Fintype.piFinset (fun r : ι => Finset.Ico (2 ^ (e r.1)) (2 ^ (e r.1 + 1)))
  let prodY : (ι → ℕ) → ℕ := fun y => ∏ r : ι, y r
  let coeffY : (ι → ℕ) → ℝ := fun y => ∏ r : ι, hbFactor Z (wDeep N) j r.1 (y r)
  let A_y : (ι → ℕ) → ℕ := fun y => max (2 ^ (e r₀)) ((A + prodY y - 1) / prodY y)
  let B_y : (ι → ℕ) → ℕ := fun y => min (2 ^ (e r₀ + 1)) ((t + prodY y - 1) / prodY y)
  have hprodY_pos : ∀ y ∈ boxY, 1 ≤ prodY y := fun y hy => by
    dsimp only [prodY]
    refine Finset.one_le_prod fun r _ => ?_
    exact le_trans (Nat.one_le_pow (e r.1) 2 (by decide)) (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hy r)).1
  rw [hb_dyadic_typeI_split (D := D) (A := A) (t := t) Z lam β sM e r₀]
  obtain ⟨F0, hF0⟩ : ∃ F0 : ℝ, F0 = deepColumn.F := ⟨_, rfl⟩
  have hF0_nn : 0 ≤ F0 := hF0 ▸ deepF_nonneg
  -- Apply `typeI_hb_singleton_bound` to each `(m, y)` with `A_y y < B_y y`
  set boxY_act := boxY.filter (fun y => A_y y < B_y y)
  have hsingle : ∀ m ∈ sM, ∀ y ∈ boxY_act,
      |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ n ∈ Finset.Ico (A_y y) (B_y y), hbFactor Z (wDeep N) j r₀ n * apDiscTerm N d (n * (m * prodY y))| ≤
      2 * L1 * F0 *
        (5 * (N : ℝ) ^ (325 / 1000 : ℝ) * L1 ^ 7 +
         2 * ((B_y y - A_y y : ℕ) : ℝ) * Real.exp (-(2 * (Real.log (Real.log N)) ^ 2)) * L1 ^ 8) := by
    intro m _ y hy
    rw [hF0]
    have hAB : A_y y < B_y y := (Finset.mem_filter.mp hy).2
    have hA1 : 1 ≤ A_y y := le_trans (Nat.one_le_pow _ 2 (by decide)) (le_max_left _ _)
    have hB_le_t : B_y y ≤ B := by
      have hpy := hprodY_pos y (Finset.mem_filter.mp hy).1
      have h1 : B_y y ≤ (t + prodY y - 1) / prodY y := min_le_right _ _
      have h2 : (t + prodY y - 1) / prodY y ≤ t := by
        have : t + prodY y - 1 ≤ t * prodY y + (prodY y - 1) := by
          have : t * 1 ≤ t * prodY y := Nat.mul_le_mul_left t hpy
          clear hN; omega
        have hlt : t + prodY y - 1 < (t + 1) * prodY y := by
          have : (t + 1) * prodY y = t * prodY y + prodY y := by ring
          clear hN; omega
        have := (Nat.div_lt_iff_lt_mul hpy).mpr hlt
        clear hN; omega
      exact le_trans h1 (le_trans h2 htB)
    let g : ℕ → ℝ := if r₀.1 + 1 < 2 * j then fun _ => 1 else fun n => Real.log n
    have hfac : ∀ n, hbFactor Z (wDeep N) j r₀ n = g n * roughSeq (fun _ => 1) (wDeep N) n := by
      intro n
      unfold hbFactor; dsimp only [g]
      have hnot : ¬ r₀.1 < j := by clear hN; omega
      simp only [hnot, ↓reduceIte]
      split_ifs <;> ring
    simp_rw [hfac]
    refine typeI_hb_singleton_bound (K := L1) hN hD hA1 hL1_nn hlam ?_ ?_
    · intro n hn
      dsimp only [g]
      split_ifs
      · exact ⟨zero_le_one, by rw [hL1_def]; linarith only [hLpos]⟩
      · refine ⟨Real.log_natCast_nonneg n, ?_⟩
        have hn1 : 1 ≤ n := le_trans hA1 (Finset.mem_Ico.mp hn).1
        have hnN : n ≤ N := le_trans (Finset.mem_Ico.mp hn).2.le (le_trans hB_le_t hB_le)
        have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by clear hN; omega))) (Nat.cast_le.mpr hnN)
        rw [hL1_def]; linarith only [hlog]
    · intro x₁ x₂ hx₁ hle _
      dsimp only [g]
      split_ifs
      · exact le_rfl
      · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by clear hN; omega))) (Nat.cast_le.mpr hle)
  -- For `y ∈ boxY_act`, `prodY y ≤ ⌊B / 2^{e r₀}⌋₊` and `B_y y - A_y y ≤ 2 * B / prodY y` and `|coeffY y| ≤ L1`
  set M_y := ⌊(B : ℝ) / ((2 ^ (e r₀) : ℕ) : ℝ)⌋₊
  have hy_props : ∀ y ∈ boxY_act,
      prodY y ≤ M_y ∧ prodY y ≤ N ∧ |coeffY y| ≤ L1 ∧
      ((B_y y - A_y y : ℕ) : ℝ) ≤ 2 * (B : ℝ) / (prodY y : ℝ) := by
    intro y hy
    have hybox := (Finset.mem_filter.mp hy).1
    have hAB : A_y y < B_y y := (Finset.mem_filter.mp hy).2
    have hpy : 1 ≤ prodY y := hprodY_pos y hybox
    have hlt_t : 2 ^ (e r₀) * prodY y < t := by
      have h1 : 2 ^ (e r₀) < (t + prodY y - 1) / prodY y :=
        lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hAB (min_le_right _ _))
      have hmul : (2 ^ (e r₀) + 1) * prodY y ≤ t + prodY y - 1 :=
        le_trans (Nat.mul_le_mul_right _ h1) (Nat.div_mul_le_self _ _)
      have : (2 ^ (e r₀) + 1) * prodY y = 2 ^ (e r₀) * prodY y + prodY y := by ring
      clear hN; omega
    have hlt_B : 2 ^ (e r₀) * prodY y < B := lt_of_lt_of_le hlt_t htB
    have hpy_le_B : prodY y ≤ B := by
      have h2e1 : 1 ≤ 2 ^ (e r₀) := Nat.one_le_pow _ 2 (by decide)
      have := Nat.mul_le_mul_right (prodY y) h2e1
      clear hN; omega
    have hpy_le_My : prodY y ≤ M_y := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.pow_pos (show (0 : ℕ) < 2 by decide)))]
      exact_mod_cast (by rw [mul_comm]; exact hlt_B.le : prodY y * 2 ^ (e r₀) ≤ B)
    have hcoeff : |coeffY y| ≤ L1 := by
      dsimp only [coeffY]
      let xext : Fin (2 * j) → ℕ := fun r => if h : r = r₀ then 1 else y ⟨r, h⟩
      have hprod_eq : ∏ r : ι, hbFactor Z (wDeep N) j r.1 (y r) =
          ∏ r ∈ Finset.univ.erase r₀, hbFactor Z (wDeep N) j r (xext r) := by
        symm
        refine Finset.prod_bij (fun r hr => ⟨r, (Finset.mem_erase.mp hr).1⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro r _; exact ⟨r.1, Finset.mem_erase.mpr ⟨r.2, Finset.mem_univ _⟩, rfl⟩
        · intro r hr; dsimp only [xext]; simp [(Finset.mem_erase.mp hr).1]
      rw [hprod_eq]
      refine abs_prod_hbFactor_le (Finset.univ.erase r₀) ?_ ?_
      · intro r hr
        have hne := (Finset.mem_erase.mp hr).1
        dsimp only [xext]; simp only [hne, ↓reduceDIte]
        exact le_trans (Nat.one_le_pow _ 2 (by decide)) (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hybox ⟨r, hne⟩)).1
      · intro r hr
        have hne := (Finset.mem_erase.mp hr).1
        dsimp only [xext]; simp only [hne, ↓reduceDIte]
        have hdvd : y ⟨r, hne⟩ ∣ prodY y := Finset.dvd_prod_of_mem y (Finset.mem_univ (⟨r, hne⟩ : ι))
        exact le_trans (Nat.le_of_dvd hpy hdvd) (le_trans hpy_le_B hB_le)
    have hgap : ((B_y y - A_y y : ℕ) : ℝ) ≤ 2 * (B : ℝ) / (prodY y : ℝ) := by
      have hB_le_div : B_y y ≤ B / prodY y + 1 := by
        have h1 : B_y y ≤ (t + prodY y - 1) / prodY y := min_le_right _ _
        have h2 : (t + prodY y - 1) / prodY y ≤ (B + prodY y - 1) / prodY y :=
          Nat.div_le_div_right (by clear hN; omega)
        have h3 : (B + prodY y - 1) / prodY y ≤ B / prodY y + 1 := by
          have hdm := Nat.div_add_mod B (prodY y)
          have hlt : B + prodY y - 1 < (B / prodY y + 2) * prodY y := by
            have hmod := Nat.mod_lt B hpy
            have : (B / prodY y + 2) * prodY y = prodY y * (B / prodY y) + 2 * prodY y := by ring
            clear hN; omega
          have := (Nat.div_lt_iff_lt_mul hpy).mpr hlt
          clear hN; omega
        exact le_trans h1 (le_trans h2 h3)
      have hsub : B_y y - A_y y ≤ B / prodY y := by
        have hA1 : 1 ≤ A_y y := le_trans (Nat.one_le_pow _ 2 (by decide)) (le_max_left _ _)
        clear hN; omega
      have hcast : ((B_y y - A_y y : ℕ) : ℝ) ≤ (B : ℝ) / (prodY y : ℝ) :=
        le_trans (Nat.cast_le.mpr hsub) Nat.cast_div_le
      have hpos : 0 ≤ (B : ℝ) / (prodY y : ℝ) := by positivity
      linarith only [hcast, hpos, show 2 * (B : ℝ) / (prodY y : ℝ) = 2 * ((B : ℝ) / (prodY y : ℝ)) by ring]
    exact ⟨hpy_le_My, le_trans hpy_le_B hB_le, hcoeff, hgap⟩
  -- Fiberwise collapse over `k = prodY y` (`card ≤ divK 5 k`)
  have hfiber_card : ∀ k ∈ Finset.Icc 1 M_y,
      ((boxY_act.filter (fun y => prodY y = k)).card : ℝ) ≤ (divK 5 k : ℝ) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N := by
      have h1 : (M_y : ℝ) ≤ (B : ℝ) / ((2 ^ (e r₀) : ℕ) : ℝ) := Nat.floor_le (by positivity)
      have h2 : (B : ℝ) / ((2 ^ (e r₀) : ℕ) : ℝ) ≤ (N : ℝ) := by
        have h2e1 : (1 : ℝ) ≤ ((2 ^ (e r₀) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ 2 (by decide)
        exact le_trans (div_le_self (Nat.cast_nonneg B) h2e1) (Nat.cast_le.mpr hB_le)
      have hMyN : M_y ≤ N := by exact_mod_cast le_trans h1 h2
      exact le_trans (Finset.mem_Icc.mp hk).2 hMyN
    have hcard_nat : (boxY_act.filter (fun y => prodY y = k)).card ≤ divK (2 * j - 1) k := by
      rw [← card_tuples_prod_eq_divK (N := N) hk1 hkN]
      -- Inject `y : ι → ℕ` into `Fin (2 * j - 1) → ℕ` via `Fintype.equivOfCardEq`
      have hcard_ι : Fintype.card ι = 2 * j - 1 := by
        dsimp only [ι]; rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
      let eqv : Fin (2 * j - 1) ≃ ι := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_ι])
      let mapY : (ι → ℕ) → (Fin (2 * j - 1) → ℕ) := fun y i => y (eqv i)
      refine Finset.card_le_card_of_injOn mapY ?_ ?_
      · intro y hy
        obtain ⟨hyact, hprod⟩ := Finset.mem_filter.mp hy
        have hybox := (Finset.mem_filter.mp hyact).1
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
        · exact le_trans (Nat.one_le_pow _ 2 (by decide)) (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hybox (eqv i))).1
        · have hdvd : y (eqv i) ∣ k := by rw [← hprod]; exact Finset.dvd_prod_of_mem y (Finset.mem_univ (eqv i))
          exact le_trans (Nat.le_of_dvd hk1 hdvd) hkN
        · dsimp only [mapY]
          rw [Equiv.prod_comp eqv y]; exact hprod
      · intro y₁ _ y₂ _ heq
        funext r
        have := congrFun heq (eqv.symm r)
        simpa only [mapY, Equiv.apply_symm_apply] using this
    have hmono : divK (2 * j - 1) k ≤ divK 5 k := divK_mono_left (by clear hN; omega) hk1
    exact_mod_cast le_trans hcard_nat hmono
  set Elog : ℝ := Real.exp (-(2 * (Real.log (Real.log N)) ^ 2))
  have hElog_nn : 0 ≤ Elog := (Real.exp_pos _).le
  set N325 : ℝ := (N : ℝ) ^ (325 / 1000 : ℝ)
  have hN325_nn : 0 ≤ N325 := Real.rpow_nonneg hNpos.le _
  have htermA_nn : 0 ≤ 5 * N325 * L1 ^ 7 := mul_nonneg (mul_nonneg (by norm_num) hN325_nn) (pow_nonneg hL1_nn 7)
  have htermB_nn : 0 ≤ 4 * (B : ℝ) * Elog * L1 ^ 8 :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg B)) hElog_nn) (pow_nonneg hL1_nn 8)
  have hsum_y : ∑ y ∈ boxY_act, |coeffY y| *
        (5 * N325 * L1 ^ 7 +
         2 * ((B_y y - A_y y : ℕ) : ℝ) * Elog * L1 ^ 8) ≤
      L1 * (5 * N325 * L1 ^ 7 * ((M_y : ℝ) * L1 ^ 4) +
        4 * (B : ℝ) * Elog * L1 ^ 8 * L1 ^ 5) := by
    have hmaps : ∀ y ∈ boxY_act, prodY y ∈ Finset.Icc 1 M_y := fun y hy =>
      Finset.mem_Icc.mpr ⟨hprodY_pos y (Finset.mem_filter.mp hy).1, (hy_props y hy).1⟩
    have hlogM : 1 + Real.log M_y ≤ L1 := by
      have hMyN : (M_y : ℝ) ≤ (N : ℝ) := by
        have h1 : (M_y : ℝ) ≤ (B : ℝ) / ((2 ^ (e r₀) : ℕ) : ℝ) := Nat.floor_le (by positivity)
        have h2e1 : (1 : ℝ) ≤ ((2 ^ (e r₀) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ 2 (by decide)
        exact le_trans h1 (le_trans (div_le_self (Nat.cast_nonneg B) h2e1) (Nat.cast_le.mpr hB_le))
      rw [hL1_def]
      rcases Nat.eq_zero_or_pos M_y with h0 | hpos
      · simp [h0]; exact hLpos.le
      · linarith only [Real.log_le_log (Nat.cast_pos.mpr hpos) hMyN]
    have hlogM_nn : 0 ≤ 1 + Real.log M_y := by have := Real.log_natCast_nonneg M_y; linarith
    have hS1 : ∑ k ∈ Finset.Icc 1 M_y, (divK 5 k : ℝ) ≤ (M_y : ℝ) * L1 ^ 4 :=
      le_trans (sum_divK_le 4 M_y) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogM_nn hlogM 4) (Nat.cast_nonneg _))
    have hS2 : ∑ k ∈ Finset.Icc 1 M_y, (divK 5 k : ℝ) / (k : ℝ) ≤ L1 ^ 5 :=
      le_trans (sum_divK_div_le 5 M_y) (pow_le_pow_left₀ hlogM_nn hlogM 5)
    calc ∑ y ∈ boxY_act, |coeffY y| * (5 * N325 * L1 ^ 7 + 2 * ((B_y y - A_y y : ℕ) : ℝ) * Elog * L1 ^ 8)
        ≤ ∑ y ∈ boxY_act, L1 * (5 * N325 * L1 ^ 7 + 4 * (B : ℝ) * Elog * L1 ^ 8 / (prodY y : ℝ)) := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hp := hy_props y hy
          have hnn_in : 0 ≤ 5 * N325 * L1 ^ 7 + 2 * ((B_y y - A_y y : ℕ) : ℝ) * Elog * L1 ^ 8 :=
            add_nonneg htermA_nn (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hElog_nn) (pow_nonneg hL1_nn 8))
          refine mul_le_mul hp.2.2.1 (add_le_add le_rfl ?_) hnn_in hL1_nn
          have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp.2.2.2 (by norm_num : (0 : ℝ) ≤ 2))
            (mul_nonneg hElog_nn (pow_nonneg hL1_nn 8))
          linarith only [hm,
            show 2 * (2 * (B : ℝ) / (prodY y : ℝ)) * (Elog * L1 ^ 8) = 4 * (B : ℝ) * Elog * L1 ^ 8 / (prodY y : ℝ) by ring,
            show 2 * ((B_y y - A_y y : ℕ) : ℝ) * Elog * L1 ^ 8 = 2 * ((B_y y - A_y y : ℕ) : ℝ) * (Elog * L1 ^ 8) by ring]
      _ = L1 * ∑ k ∈ Finset.Icc 1 M_y, ∑ y ∈ boxY_act.filter (fun y => prodY y = k),
            (5 * N325 * L1 ^ 7 + 4 * (B : ℝ) * Elog * L1 ^ 8 / (k : ℝ)) := by
          rw [← Finset.mul_sum]
          congr 1
          rw [← Finset.sum_fiberwise_of_maps_to (g := prodY) hmaps]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Finset.sum_congr (by ext y; simp) fun y hy => ?_
          rw [(Finset.mem_filter.mp hy).2]
      _ ≤ L1 * ∑ k ∈ Finset.Icc 1 M_y, (divK 5 k : ℝ) *
            (5 * N325 * L1 ^ 7 + 4 * (B : ℝ) * Elog * L1 ^ 8 / (k : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) hL1_nn
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hfiber_card k hk) (add_nonneg htermA_nn (div_nonneg htermB_nn (Nat.cast_nonneg k)))
      _ = L1 * (5 * N325 * L1 ^ 7 * (∑ k ∈ Finset.Icc 1 M_y, (divK 5 k : ℝ)) +
            4 * (B : ℝ) * Elog * L1 ^ 8 * (∑ k ∈ Finset.Icc 1 M_y, (divK 5 k : ℝ) / (k : ℝ))) := by
          congr 1
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ L1 * (5 * N325 * L1 ^ 7 * ((M_y : ℝ) * L1 ^ 4) + 4 * (B : ℝ) * Elog * L1 ^ 8 * L1 ^ 5) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hS1 htermA_nn)
            (mul_le_mul_of_nonneg_left hS2 htermB_nn)) hL1_nn
  -- Combine over `m ∈ sM` and finish via `typeI_box_dom`
  have hMMy : (M : ℝ) * (M_y : ℝ) ≤ 2 * (N : ℝ) ^ (64 / 100 : ℝ) := by
    have h1 : (M_y : ℝ) ≤ (B : ℝ) / ((2 ^ (e r₀) : ℕ) : ℝ) := Nat.floor_le (by positivity)
    have h2 : (M : ℝ) * (M_y : ℝ) ≤ (M : ℝ) * (B : ℝ) / ((2 ^ (e r₀) : ℕ) : ℝ) := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg M)
    have h3 : (M : ℝ) * (B : ℝ) / ((2 ^ (e r₀) : ℕ) : ℝ) ≤ 2 * (N : ℝ) / (N : ℝ) ^ (36 / 100 : ℝ) :=
      div_le_div₀ (by positivity) hMB (Real.rpow_pos_of_pos hNpos _) hr₀_big
    have h4 : 2 * (N : ℝ) / (N : ℝ) ^ (36 / 100 : ℝ) = 2 * (N : ℝ) ^ (64 / 100 : ℝ) := by
      have hadd : (N : ℝ) ^ (64 / 100 : ℝ) * (N : ℝ) ^ (36 / 100 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      have hne : (N : ℝ) ^ (36 / 100 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
      rw [div_eq_iff hne]; linarith only [hadd]
    linarith only [h2, h3, h4]
  set Ybound : ℝ := L1 * (5 * N325 * L1 ^ 7 * ((M_y : ℝ) * L1 ^ 4) + 4 * (B : ℝ) * Elog * L1 ^ 8 * L1 ^ 5)
  have hYbound_nn : 0 ≤ Ybound :=
    mul_nonneg hL1_nn (add_nonneg (mul_nonneg htermA_nn (mul_nonneg (Nat.cast_nonneg M_y) (pow_nonneg hL1_nn 4)))
      (mul_nonneg htermB_nn (pow_nonneg hL1_nn 5)))
  have htri : |∑ m ∈ sM, β m * ∑ y ∈ boxY, coeffY y *
        ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
          ∑ n ∈ Finset.Ico (A_y y) (B_y y), hbFactor Z (wDeep N) j r₀ n * apDiscTerm N d (n * (m * prodY y))| ≤
      (2 * (M : ℝ)) * (2 * L1 * F0) * Ybound := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hm_le : ∀ m ∈ sM,
        |β m * ∑ y ∈ boxY, coeffY y *
          ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
            ∑ n ∈ Finset.Ico (A_y y) (B_y y), hbFactor Z (wDeep N) j r₀ n * apDiscTerm N d (n * (m * prodY y))| ≤
        |β m| * ((2 * L1 * F0) * Ybound) := by
      intro m hm
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hact : ∑ y ∈ boxY, coeffY y *
            ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
              ∑ n ∈ Finset.Ico (A_y y) (B_y y), hbFactor Z (wDeep N) j r₀ n * apDiscTerm N d (n * (m * prodY y)) =
          ∑ y ∈ boxY_act, coeffY y *
            ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
              ∑ n ∈ Finset.Ico (A_y y) (B_y y), hbFactor Z (wDeep N) j r₀ n * apDiscTerm N d (n * (m * prodY y)) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot => ?_
        have hge : ¬ A_y y < B_y y := fun hlt => hnot (Finset.mem_filter.mpr ⟨hy, hlt⟩)
        simp [Finset.Ico_eq_empty hge]
      rw [hact]
      calc |∑ y ∈ boxY_act, _|
          ≤ ∑ y ∈ boxY_act, |coeffY y| *
              |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
                ∑ n ∈ Finset.Ico (A_y y) (B_y y), hbFactor Z (wDeep N) j r₀ n * apDiscTerm N d (n * (m * prodY y))| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun y _ => by rw [abs_mul])
        _ ≤ ∑ y ∈ boxY_act, |coeffY y| * (2 * L1 * F0 *
              (5 * N325 * L1 ^ 7 + 2 * ((B_y y - A_y y : ℕ) : ℝ) * Elog * L1 ^ 8)) :=
            Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hsingle m hm y hy) (abs_nonneg _)
        _ = (2 * L1 * F0) * ∑ y ∈ boxY_act, |coeffY y| *
              (5 * N325 * L1 ^ 7 + 2 * ((B_y y - A_y y : ℕ) : ℝ) * Elog * L1 ^ 8) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        _ ≤ (2 * L1 * F0) * Ybound :=
            mul_le_mul_of_nonneg_left hsum_y (mul_nonneg (mul_nonneg (by norm_num) hL1_nn) hF0_nn)
    calc ∑ m ∈ sM, _
        ≤ ∑ m ∈ sM, |β m| * ((2 * L1 * F0) * Ybound) := Finset.sum_le_sum hm_le
      _ = (∑ m ∈ sM, |β m|) * ((2 * L1 * F0) * Ybound) := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * (M : ℝ)) * ((2 * L1 * F0) * Ybound) :=
          mul_le_mul_of_nonneg_right hβ_sum (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL1_nn) hF0_nn) hYbound_nn)
      _ = (2 * (M : ℝ)) * (2 * L1 * F0) * Ybound := by ring
  refine le_trans htri (le_trans ?_ (typeI_box_dom hN))
  rw [← hF0]
  have hpow965 : N325 * (N : ℝ) ^ (64 / 100 : ℝ) = (N : ℝ) ^ (965 / 1000 : ℝ) := by
    dsimp only [N325]; rw [← Real.rpow_add hNpos]; norm_num
  have hterm1 : (2 * (M : ℝ)) * (2 * L1 * F0) * (L1 * (5 * N325 * L1 ^ 7 * ((M_y : ℝ) * L1 ^ 4))) ≤
      40 * F0 * L1 ^ 13 * (N : ℝ) ^ (965 / 1000 : ℝ) := by
    have h1 : 20 * F0 * L1 ^ 13 * N325 * ((M : ℝ) * (M_y : ℝ)) ≤
        20 * F0 * L1 ^ 13 * N325 * (2 * (N : ℝ) ^ (64 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_left hMMy (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hF0_nn) (pow_nonneg hL1_nn 13)) hN325_nn)
    have h2 : 20 * F0 * L1 ^ 13 * N325 * (2 * (N : ℝ) ^ (64 / 100 : ℝ)) =
        40 * F0 * L1 ^ 13 * (N : ℝ) ^ (965 / 1000 : ℝ) := by
      rw [← hpow965]; ring
    have h3 : (2 * (M : ℝ)) * (2 * L1 * F0) * (L1 * (5 * N325 * L1 ^ 7 * ((M_y : ℝ) * L1 ^ 4))) =
        20 * F0 * L1 ^ 13 * N325 * ((M : ℝ) * (M_y : ℝ)) := by ring
    rw [h3]; exact le_trans h1 h2.le
  have hterm2 : (2 * (M : ℝ)) * (2 * L1 * F0) * (L1 * (4 * (B : ℝ) * Elog * L1 ^ 8 * L1 ^ 5)) ≤
      32 * F0 * L1 ^ 15 * (N : ℝ) * Elog := by
    have h1 : 16 * F0 * L1 ^ 15 * Elog * ((M : ℝ) * (B : ℝ)) ≤
        16 * F0 * L1 ^ 15 * Elog * (2 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hMB (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hF0_nn) (pow_nonneg hL1_nn 15)) hElog_nn)
    have h2 : (2 * (M : ℝ)) * (2 * L1 * F0) * (L1 * (4 * (B : ℝ) * Elog * L1 ^ 8 * L1 ^ 5)) =
        16 * F0 * L1 ^ 15 * Elog * ((M : ℝ) * (B : ℝ)) := by ring
    have h3 : 16 * F0 * L1 ^ 15 * Elog * (2 * (N : ℝ)) =
        32 * F0 * L1 ^ 15 * (N : ℝ) * Elog := by ring
    rw [h2]; exact le_trans h1 h3.le
  have hdist : (2 * (M : ℝ)) * (2 * L1 * F0) * Ybound =
      (2 * (M : ℝ)) * (2 * L1 * F0) * (L1 * (5 * N325 * L1 ^ 7 * ((M_y : ℝ) * L1 ^ 4))) +
      (2 * (M : ℝ)) * (2 * L1 * F0) * (L1 * (4 * (B : ℝ) * Elog * L1 ^ 8 * L1 ^ 5)) := by
    dsimp only [Ybound]; ring
  rw [hdist]
  exact add_le_add hterm1 hterm2

/-! ### Type II fine-grid boundary bound (`T_HB = ⌈L^{4_300_000}⌉₊`) -/

private theorem typeII_bdry_dom {N S_card : ℕ} (hN : deepColumn.N₀ ≤ N)
    (hScard : (S_card : ℝ) ≤ 161 * (N : ℝ) / (Real.log N) ^ (4_300_000 : ℝ)) :
    deepColumn.F * (Real.log N * (1 + Real.log N)) *
      (Real.sqrt (S_card : ℝ) *
        Real.sqrt (Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 2400) *
          Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 4095)) +
      Real.sqrt (S_card : ℝ) * Real.sqrt ((N : ℝ) * (1 + Real.log N) ^ 48) *
        (1 + Real.log N) ^ 8) ≤
    (N : ℝ) / (84 * (Real.log N) ^ (2_140_000 : ℝ)) := by
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  set L1 : ℝ := 1 + Real.log N with hL1_def
  have hL1_ge1 : (1 : ℝ) ≤ L1 := by rw [hL1_def]; linarith only [hL1000]
  have hL1_nn : 0 ≤ L1 := by linarith only [hL1_ge1]
  obtain ⟨m2400, hm2400⟩ : ∃ m : ℕ, m = 2400 := ⟨_, rfl⟩
  obtain ⟨m4095, hm4095⟩ : ∃ m : ℕ, m = 4095 := ⟨_, rfl⟩
  obtain ⟨m1625, hm1625⟩ : ∃ m : ℕ, m = 1625 := ⟨_, rfl⟩
  obtain ⟨m1628, hm1628⟩ : ∃ m : ℕ, m = 1628 := ⟨_, rfl⟩
  obtain ⟨m430, hm430⟩ : ∃ m : ℕ, m = 4_300_000 := ⟨_, rfl⟩
  obtain ⟨m215, hm215⟩ : ∃ m : ℕ, m = 2_150_000 := ⟨_, rfl⟩
  obtain ⟨m214, hm214⟩ : ∃ m : ℕ, m = 2_140_000 := ⟨_, rfl⟩
  obtain ⟨m10k, hm10k⟩ : ∃ m : ℕ, m = 10_000 := ⟨_, rfl⟩
  rw [← hm2400, ← hm4095]
  have hL430_eq : (Real.log N) ^ (4_300_000 : ℝ) = ((Real.log N) ^ m215) ^ 2 := by
    rw [← pow_mul, show m215 * 2 = m430 by rw [hm215, hm430], ← Real.rpow_natCast, hm430]; norm_num
  have hL214_eq : (Real.log N) ^ (2_140_000 : ℝ) = (Real.log N) ^ m214 := by
    rw [← Real.rpow_natCast, hm214]; norm_num
  have hsqrtS : Real.sqrt (S_card : ℝ) ≤ 13 * Real.sqrt (N : ℝ) / (Real.log N) ^ m215 := by
    rw [hL430_eq] at hScard
    calc Real.sqrt (S_card : ℝ)
        ≤ Real.sqrt ((13 : ℝ) ^ 2 * (N : ℝ) / ((Real.log N) ^ m215) ^ 2) := by
          apply Real.sqrt_le_sqrt
          have h169 : (161 : ℝ) * (N : ℝ) ≤ (13 : ℝ) ^ 2 * (N : ℝ) := by linarith only [hNpos]
          exact le_trans hScard (div_le_div_of_nonneg_right h169 (sq_nonneg _))
      _ = 13 * Real.sqrt (N : ℝ) / (Real.log N) ^ m215 := by
          rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
            Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13), Real.sqrt_sq (pow_nonneg hLpos.le m215)]
  have hfac1 : Real.sqrt (Real.sqrt ((N : ℝ) * L1 ^ m2400) * Real.sqrt ((N : ℝ) * L1 ^ m4095)) ≤
      Real.sqrt (N : ℝ) * L1 ^ m1625 := by
    have hLpow : L1 ^ m2400 * L1 ^ m4095 ≤ (L1 ^ m1625) ^ 4 := by
      rw [← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ hL1_ge1 (by rw [hm2400, hm4095, hm1625]; decide)
    have hmul_eq : (N : ℝ) * L1 ^ m2400 * ((N : ℝ) * L1 ^ m4095) = (N : ℝ) ^ 2 * (L1 ^ m2400 * L1 ^ m4095) := by
      rw [mul_mul_mul_comm, ← sq]
    have hpow4 : (L1 ^ m1625) ^ 4 = ((L1 ^ m1625) ^ 2) ^ 2 := by ring
    have hinner : Real.sqrt ((N : ℝ) * L1 ^ m2400) * Real.sqrt ((N : ℝ) * L1 ^ m4095) ≤
        (N : ℝ) * (L1 ^ m1625) ^ 2 := by
      rw [← Real.sqrt_mul (by positivity), hmul_eq]
      calc Real.sqrt ((N : ℝ) ^ 2 * (L1 ^ m2400 * L1 ^ m4095))
          ≤ Real.sqrt ((N : ℝ) ^ 2 * (L1 ^ m1625) ^ 4) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hLpow (sq_nonneg _))
        _ = (N : ℝ) * (L1 ^ m1625) ^ 2 := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hNpos.le, hpow4, Real.sqrt_sq (sq_nonneg _)]
    calc Real.sqrt (Real.sqrt ((N : ℝ) * L1 ^ m2400) * Real.sqrt ((N : ℝ) * L1 ^ m4095))
        ≤ Real.sqrt ((N : ℝ) * (L1 ^ m1625) ^ 2) := Real.sqrt_le_sqrt hinner
      _ = Real.sqrt (N : ℝ) * L1 ^ m1625 := by
          rw [Real.sqrt_mul hNpos.le, Real.sqrt_sq (pow_nonneg hL1_nn m1625)]
  have hfac2 : Real.sqrt ((N : ℝ) * L1 ^ 48) * L1 ^ 8 ≤ Real.sqrt (N : ℝ) * L1 ^ m1625 := by
    have h1 : Real.sqrt ((N : ℝ) * L1 ^ 48) = Real.sqrt (N : ℝ) * L1 ^ 24 := by
      rw [show (48 : ℕ) = 24 * 2 by decide, pow_mul, Real.sqrt_mul hNpos.le,
        Real.sqrt_sq (pow_nonneg hL1_nn 24)]
    rw [h1, mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1_ge1 (by rw [hm1625]; decide)) (Real.sqrt_nonneg _)
  have hF_le : deepColumn.F ≤ Real.log N := by
    obtain ⟨F0, hF0⟩ : ∃ F0 : ℝ, F0 = deepColumn.F := ⟨_, rfl⟩
    rw [← hF0]
    have hFpos : 0 < F0 := by
      rw [hF0, deepColumn_F_eq]; generalize ((10 : ℕ) ^ 13007) = k; exact ten_pow_pos k
    have hE : (E 2 13008 : ℝ) ≤ (E 2 13015 : ℝ) :=
      Nat.cast_le.mpr (E_strictMono 2 (by decide : 13008 < 13015)).le
    have hlogF : Real.log F0 ≤ (E 2 13015 : ℝ) := by
      rw [hF0]; exact le_trans log_deepF_le_E2_13008 hE
    exact deep_const_le_log hN hFpos hlogF
  have hFL2 : deepColumn.F * (Real.log N * L1) ≤ L1 ^ 3 := by
    have hL_le : Real.log N ≤ L1 := by rw [hL1_def]; linarith only [hLpos]
    have hF_le1 : deepColumn.F ≤ L1 := le_trans hF_le hL_le
    have h1 : Real.log N * L1 ≤ L1 ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hL_le hL1_nn
    rw [pow_succ']
    exact mul_le_mul hF_le1 h1 (mul_nonneg hLpos.le hL1_nn) hL1_nn
  set T_sum : ℝ := Real.sqrt (S_card : ℝ) *
        Real.sqrt (Real.sqrt ((N : ℝ) * L1 ^ m2400) * Real.sqrt ((N : ℝ) * L1 ^ m4095)) +
      Real.sqrt (S_card : ℝ) * Real.sqrt ((N : ℝ) * L1 ^ 48) * L1 ^ 8
  have hinner_sum : T_sum ≤ 26 * (N : ℝ) * L1 ^ m1625 / (Real.log N) ^ m215 := by
    dsimp only [T_sum]
    have h1 : Real.sqrt (S_card : ℝ) * (Real.sqrt (N : ℝ) * L1 ^ m1625) ≤
        13 * (N : ℝ) * L1 ^ m1625 / (Real.log N) ^ m215 := by
      have hm := mul_le_mul_of_nonneg_right hsqrtS (mul_nonneg (Real.sqrt_nonneg (N : ℝ)) (pow_nonneg hL1_nn m1625))
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      have heq : 13 * Real.sqrt (N : ℝ) / (Real.log N) ^ m215 * (Real.sqrt (N : ℝ) * L1 ^ m1625) =
          13 * (N : ℝ) * L1 ^ m1625 / (Real.log N) ^ m215 := by
        rw [div_mul_eq_mul_div]; congr 1
        calc 13 * Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) * L1 ^ m1625)
            = 13 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) * L1 ^ m1625 := by ring
          _ = 13 * (N : ℝ) * L1 ^ m1625 := by rw [hsq]
      linarith only [hm, heq]
    have h2 := le_trans (mul_le_mul_of_nonneg_left hfac1 (Real.sqrt_nonneg (S_card : ℝ))) h1
    have h3 : Real.sqrt (S_card : ℝ) * Real.sqrt ((N : ℝ) * L1 ^ 48) * L1 ^ 8 ≤
        13 * (N : ℝ) * L1 ^ m1625 / (Real.log N) ^ m215 := by
      rw [mul_assoc]; exact le_trans (mul_le_mul_of_nonneg_left hfac2 (Real.sqrt_nonneg (S_card : ℝ))) h1
    linarith only [h2, h3, show 13 * (N : ℝ) * L1 ^ m1625 / (Real.log N) ^ m215 +
      13 * (N : ℝ) * L1 ^ m1625 / (Real.log N) ^ m215 =
      26 * (N : ℝ) * L1 ^ m1625 / (Real.log N) ^ m215 by ring]
  have hsum_nn : 0 ≤ T_sum :=
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (pow_nonneg hL1_nn 8))
  have hcomb : deepColumn.F * (Real.log N * L1) * T_sum ≤
      26 * (N : ℝ) * L1 ^ m1628 / (Real.log N) ^ m215 := by
    calc deepColumn.F * (Real.log N * L1) * T_sum
        ≤ L1 ^ 3 * (26 * (N : ℝ) * L1 ^ m1625 / (Real.log N) ^ m215) :=
          mul_le_mul hFL2 hinner_sum hsum_nn (pow_nonneg hL1_nn 3)
      _ = 26 * (N : ℝ) * (L1 ^ 3 * L1 ^ m1625) / (Real.log N) ^ m215 := by ring
      _ = 26 * (N : ℝ) * L1 ^ m1628 / (Real.log N) ^ m215 := by
          rw [← pow_add, show 3 + m1625 = m1628 by rw [hm1625, hm1628]]
  refine le_trans hcomb ?_
  rw [hL214_eq, div_le_div_iff₀ (real_pow_pos hLpos m215) (mul_pos (by norm_num) (real_pow_pos hLpos m214))]
  have hdom : (84 * 26 : ℝ) * L1 ^ m1628 ≤ (Real.log N) ^ m10k := by
    rw [hL1_def]
    refine deep_log_dominates hN (by norm_num) ?_ (by rw [hm1628, hm10k]; decide) (by rw [hm1628]; decide)
    have hlog : Real.log (84 * 26) ≤ 84 * 26 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 84 * 26); linarith only [h1]
    have hE : (84 * 26 : ℝ) ≤ (E 2 13015 : ℝ) := by
      have : 84 * 26 ≤ E 2 13015 := le_trans (by rw [E_one]; norm_num : 84 * 26 ≤ E 1 4)
        (le_trans (E_mono_index (by decide) 4) (E_strictMono 2 (by decide)).le)
      exact_mod_cast this
    linarith only [hlog, hE]
  have h215_eq : (Real.log N) ^ m215 = (Real.log N) ^ m10k * (Real.log N) ^ m214 := by
    rw [← pow_add, show m10k + m214 = m215 by rw [hm10k, hm214, hm215]]
  rw [h215_eq]
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdom hNpos.le) (pow_nonneg hLpos.le m214)
  linarith only [hm, show 26 * (N : ℝ) * L1 ^ m1628 * (84 * (Real.log N) ^ m214) =
    84 * 26 * L1 ^ m1628 * (N : ℝ) * (Real.log N) ^ m214 by ring,
    show (N : ℝ) * ((Real.log N) ^ m10k * (Real.log N) ^ m214) =
    (Real.log N) ^ m10k * (N : ℝ) * (Real.log N) ^ m214 by ring]

open Classical in
/-- Type II fine-grid boundary bound: for `T_HB = ⌈(log N)^{4_300_000}⌉₊`, the contribution of
all tuples `x ∈ ∏_r fineCell (g r)` in boxes `g` straddling `A` or `t` is
`≤ N / (84 * L^{2_140_000})`. -/
theorem hb_typeII_bdry_bound {N D A B t M j T_HB : ℕ}
    (hN : deepColumn.N₀ ≤ N) (hD : D = ⌊(N : ℝ) ^ (32 / 100 : ℝ)⌋₊)
    (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
    (hTHB_lo : (Real.log N) ^ (4_300_000 : ℝ) ≤ (T_HB : ℝ))
    {lam β : ℕ → ℝ} (hlam : ∀ d, |lam d| ≤ deepColumn.F * tau d ^ 2)
    {sM : Finset ℕ} (hM1 : 1 ≤ M) (hM_ub : (M : ℝ) ≤ (N : ℝ) ^ (33 / 100 : ℝ))
    (hsM : ∀ m ∈ sM, M ≤ m ∧ m < 2 * M)
    (hβ_pt : ∀ m ∈ sM, |β m| ≤ Real.log N)
    (hAt : A ≤ t) (htB : t ≤ B) (hMB : (M : ℝ) * (B : ℝ) ≤ 2 * (N : ℝ))
    (hprod_lt : ∀ m ∈ sM, ∀ n ∈ Finset.Ico A B, m * n < N)
    (G_bdry : Finset (Fin (2 * j) → ℕ × ℕ))
    (hG_sub : ∀ g ∈ G_bdry, (∀ r, g r ∈ fineGrid N T_HB) ∧
      (∏ r, fineLo (g r).1 (g r).2 T_HB < A ∨ t ≤ ∏ r, (fineHi (g r).1 (g r).2 T_HB - 1))) :
    |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ m ∈ sM, β m *
          ∑ g ∈ G_bdry, ∑ x ∈ (Fintype.piFinset (fun r => fineCell (g r).1 (g r).2 T_HB)).filter
              (fun x => A ≤ ∏ r, x r ∧ ∏ r, x r < t),
            (∏ r, hbFactor ((2 * N : ℝ) ^ ((1 : ℝ) / 3)) (wDeep N) j r (x r)) *
              apDiscTerm N d (m * ∏ r, x r)| ≤
      (N : ℝ) / (84 * (Real.log N) ^ (2_140_000 : ℝ)) := by
  set Z : ℝ := (2 * N : ℝ) ^ ((1 : ℝ) / 3)
  have hN10 : 10 ≤ N := le_trans deepN0_ge_ten hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by clear hN; omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by clear hN; omega : 1 ≤ N)
  have hL1000 : (1000 : ℝ) < Real.log N := log_deep_gt_1000 hN
  have hLpos : 0 < Real.log N := by linarith only [hL1000]
  have hL1 : (1 : ℝ) ≤ Real.log N := by linarith only [hL1000]
  have hD_le_N : D ≤ N := by
    have h1 : (D : ℝ) ≤ (N : ℝ) ^ (32 / 100 : ℝ) := by rw [hD]; exact Nat.floor_le (by positivity)
    have h2 : (N : ℝ) ^ (32 / 100 : ℝ) ≤ (N : ℝ) := by
      calc (N : ℝ) ^ (32 / 100 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
        _ = (N : ℝ) := Real.rpow_one _
    exact_mod_cast le_trans h1 h2
  have hT_ge100 : (100 : ℝ) ≤ (T_HB : ℝ) := by
    have h1 : (Real.log N) ^ (1 : ℝ) ≤ (Real.log N) ^ (4_300_000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    rw [Real.rpow_one] at h1
    linarith only [h1, hTHB_lo, hL1000]
  have hT1 : 1 ≤ T_HB := by exact_mod_cast (by linarith only [hT_ge100] : (1 : ℝ) ≤ T_HB)
  -- Every `n = ∏ x` from a boundary box lies in `S_n = [A, A + ⌊20*B/T_HB⌋ + 2) ∪ [t - ⌊20*B/T_HB⌋ - 2, t)`
  set Δ_n := ⌊20 * (B : ℝ) / (T_HB : ℝ)⌋₊ + 2
  set S_n := (Finset.Ico A (A + Δ_n) ∪ Finset.Ico (t - Δ_n) t).filter (fun n => 1 ≤ n ∧ A ≤ n ∧ n < t)
  have hbox_in_Sn : ∀ g ∈ G_bdry, ∀ x ∈ (Fintype.piFinset (fun r => fineCell (g r).1 (g r).2 T_HB)).filter
      (fun x => A ≤ ∏ r, x r ∧ ∏ r, x r < t), (∏ r, x r) ∈ S_n := by
    intro g hg x hx
    obtain ⟨hxbox, hlo, hhi⟩ := Finset.mem_filter.mp hx
    have hprod1 : 1 ≤ ∏ r, x r := Finset.prod_pos fun r _ =>
      lt_of_lt_of_le (Nat.pow_pos (show (0 : ℕ) < 2 by decide))
        (le_trans (two_pow_le_fineLo _ _ _) (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxbox r)).1)
    refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_, hprod1, hlo, hhi⟩
    have hrat_prod : ∀ u v : Fin (2 * j) → ℕ,
        (∀ r, (v r : ℝ) ≤ (1 + 2 / (T_HB : ℝ)) * (u r : ℝ)) →
        ((∏ r, v r : ℕ) : ℝ) ≤ (1 + 20 / (T_HB : ℝ)) * ((∏ r, u r : ℕ) : ℝ) := by
      intro u v huv
      have h1 : ((∏ r, v r : ℕ) : ℝ) ≤ (1 + 2 / (T_HB : ℝ)) ^ (2 * j) * ((∏ r, u r : ℕ) : ℝ) := by
        have hpow_prod : (1 + 2 / (T_HB : ℝ)) ^ (2 * j) = ∏ _r : Fin (2 * j), (1 + 2 / (T_HB : ℝ)) := by simp
        rw [Nat.cast_prod, Nat.cast_prod, hpow_prod, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun r _ => huv r)
      have hpow6 : (1 + 2 / (T_HB : ℝ)) ^ (2 * j) ≤ (1 + 2 / (T_HB : ℝ)) ^ 6 :=
        pow_le_pow_right₀ (by
          have h0 : (0 : ℝ) ≤ 2 / (T_HB : ℝ) := by positivity
          linarith only [h0]) (by clear hN; omega)
      have hbin : (1 + 2 / (T_HB : ℝ)) ^ 6 ≤ 1 + 20 / (T_HB : ℝ) := by
        set δ : ℝ := 2 / (T_HB : ℝ)
        have hδ0 : 0 ≤ δ := by positivity
        have hδle : δ ≤ 1 / 50 := by
          dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hT_ge100]
        have hexp : (1 + δ) ^ 6 = 1 + 6 * δ + 15 * δ ^ 2 + 20 * δ ^ 3 + 15 * δ ^ 4 + 6 * δ ^ 5 + δ ^ 6 := by ring
        have h2 : δ ^ 2 ≤ δ / 50 := by nlinarith only [hδ0, hδle]
        have h3 : δ ^ 3 ≤ δ / 50 := by nlinarith only [hδ0, hδle, h2]
        have h4 : δ ^ 4 ≤ δ / 50 := by nlinarith only [hδ0, hδle, h3]
        have h5 : δ ^ 5 ≤ δ / 50 := by nlinarith only [hδ0, hδle, h4]
        have h6 : δ ^ 6 ≤ δ / 50 := by nlinarith only [hδ0, hδle, h5]
        have hsum : (1 + δ) ^ 6 ≤ 1 + 10 * δ := by linarith only [hexp, h2, h3, h4, h5, h6, hδ0]
        linarith only [hsum, show 10 * δ = 20 / (T_HB : ℝ) by dsimp only [δ]; ring]
      exact le_trans h1 (mul_le_mul_of_nonneg_right (le_trans hpow6 hbin) (Nat.cast_nonneg _))
    rcases (hG_sub g hg).2 with hstrA | hstrt
    · left
      refine Finset.mem_Ico.mpr ⟨hlo, ?_⟩
      have hlo_mem : ∀ r, fineLo (g r).1 (g r).2 T_HB ∈ fineCell (g r).1 (g r).2 T_HB := fun r =>
        Finset.mem_Ico.mpr ⟨le_rfl, lt_of_le_of_lt (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxbox r)).1
          (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxbox r)).2⟩
      have hprod_le := hrat_prod (fun r => fineLo (g r).1 (g r).2 T_HB) x
        (fun r => fineCell_ratio_le hT1 (hlo_mem r) (Fintype.mem_piFinset.mp hxbox r))
      have hstrA_R : ((∏ r, fineLo (g r).1 (g r).2 T_HB : ℕ) : ℝ) ≤ (A : ℝ) := by exact_mod_cast hstrA.le
      have hA_B : (A : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_trans hAt htB
      have hlt_R : ((∏ r, x r : ℕ) : ℝ) < ((A + Δ_n : ℕ) : ℝ) := by
        have hfl := Nat.lt_floor_add_one (20 * (B : ℝ) / (T_HB : ℝ))
        have h1 : ((∏ r, x r : ℕ) : ℝ) ≤ (A : ℝ) + 20 * (A : ℝ) / (T_HB : ℝ) := by
          have hm := mul_le_mul_of_nonneg_left hstrA_R (show 0 ≤ 1 + 20 / (T_HB : ℝ) by positivity)
          linarith only [hprod_le, hm, show (1 + 20 / (T_HB : ℝ)) * (A : ℝ) = (A : ℝ) + 20 * (A : ℝ) / (T_HB : ℝ) by ring]
        have h2 : 20 * (A : ℝ) / (T_HB : ℝ) ≤ 20 * (B : ℝ) / (T_HB : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hA_B]) (Nat.cast_nonneg _)
        have hcast : ((A + Δ_n : ℕ) : ℝ) = (A : ℝ) + (⌊20 * (B : ℝ) / (T_HB : ℝ)⌋₊ : ℝ) + 2 := by
          dsimp only [Δ_n]; push_cast; ring
        linarith only [h1, h2, hfl, hcast]
      exact_mod_cast hlt_R
    · right
      refine Finset.mem_Ico.mpr ⟨?_, hhi⟩
      have hhi_mem : ∀ r, fineHi (g r).1 (g r).2 T_HB - 1 ∈ fineCell (g r).1 (g r).2 T_HB := fun r => by
        have hxr := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxbox r)
        exact Finset.mem_Ico.mpr ⟨by clear hN; omega, by clear hN; omega⟩
      have hprod_le := hrat_prod x (fun r => fineHi (g r).1 (g r).2 T_HB - 1)
        (fun r => fineCell_ratio_le hT1 (Fintype.mem_piFinset.mp hxbox r) (hhi_mem r))
      have ht_le_R : (t : ℝ) ≤ ((∏ r, (fineHi (g r).1 (g r).2 T_HB - 1) : ℕ) : ℝ) := by exact_mod_cast hstrt
      have hprod_lt_B : ((∏ r, x r : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_trans hhi.le htB
      have hfl := Nat.lt_floor_add_one (20 * (B : ℝ) / (T_HB : ℝ))
      have hgap_R : (t : ℝ) ≤ ((∏ r, x r : ℕ) : ℝ) + (Δ_n : ℝ) := by
        have h1 : (t : ℝ) ≤ ((∏ r, x r : ℕ) : ℝ) + 20 * ((∏ r, x r : ℕ) : ℝ) / (T_HB : ℝ) := by
          linarith only [ht_le_R, hprod_le, show (1 + 20 / (T_HB : ℝ)) * ((∏ r, x r : ℕ) : ℝ) =
            ((∏ r, x r : ℕ) : ℝ) + 20 * ((∏ r, x r : ℕ) : ℝ) / (T_HB : ℝ) by ring]
        have h2 : 20 * ((∏ r, x r : ℕ) : ℝ) / (T_HB : ℝ) ≤ 20 * (B : ℝ) / (T_HB : ℝ) :=
          div_le_div_of_nonneg_right (by linarith only [hprod_lt_B]) (Nat.cast_nonneg _)
        have hcast : (Δ_n : ℝ) = (⌊20 * (B : ℝ) / (T_HB : ℝ)⌋₊ : ℝ) + 2 := by
          dsimp only [Δ_n]; push_cast; ring
        linarith only [h1, h2, hfl, hcast]
      have hnat : t ≤ ∏ r, x r + Δ_n := by exact_mod_cast hgap_R
      clear hN; omega
  -- Collapse into `S = (sM ×ˢ S_n).image (fun p => p.1 * p.2)`
  set X_all := G_bdry.biUnion (fun g =>
    (Fintype.piFinset (fun r => fineCell (g r).1 (g r).2 T_HB)).filter (fun x => A ≤ ∏ r, x r ∧ ∏ r, x r < t))
  have hG_disj : Set.PairwiseDisjoint (G_bdry : Set (Fin (2 * j) → ℕ × ℕ))
      (fun g => (Fintype.piFinset (fun r => fineCell (g r).1 (g r).2 T_HB)).filter
        (fun x => A ≤ ∏ r, x r ∧ ∏ r, x r < t)) := by
    intro g₁ hg₁ g₂ hg₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h1 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx₁).1
    have h2 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx₂).1
    have hex : ∃ r, g₁ r ≠ g₂ r := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨r, hr⟩ := hex
    have hdisj := fineCell_pairwiseDisjoint N T_HB ((hG_sub g₁ hg₁).1 r) ((hG_sub g₂ hg₂).1 r) hr
    exact Finset.disjoint_left.mp hdisj (h1 r) (h2 r)
  set S := (sM ×ˢ S_n).image (fun p => p.1 * p.2)
  let w : ℕ → ℝ := fun z =>
    ∑ p ∈ (sM ×ˢ X_all).filter (fun p => p.1 * (∏ r, p.2 r) = z),
      β p.1 * ∏ r, hbFactor Z (wDeep N) j r (p.2 r)
  have hmaps_S : ∀ p ∈ sM ×ˢ X_all, p.1 * (∏ r, p.2 r) ∈ S := by
    intro p hp
    obtain ⟨hm, hx⟩ := Finset.mem_product.mp hp
    obtain ⟨g, hg, hxg⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_image.mpr ⟨(p.1, ∏ r, p.2 r), Finset.mem_product.mpr ⟨hm, hbox_in_Sn g hg p.2 hxg⟩, rfl⟩
  have hrew : ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
        ∑ m ∈ sM, β m *
          ∑ g ∈ G_bdry, ∑ x ∈ (Fintype.piFinset (fun r => fineCell (g r).1 (g r).2 T_HB)).filter
              (fun x => A ≤ ∏ r, x r ∧ ∏ r, x r < t),
            (∏ r, hbFactor Z (wDeep N) j r (x r)) * apDiscTerm N d (m * ∏ r, x r) =
      ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d * ∑ z ∈ S, w z * apDiscTerm N d z := by
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    have h1 : ∀ m ∈ sM,
        β m * ∑ g ∈ G_bdry, ∑ x ∈ (Fintype.piFinset (fun r => fineCell (g r).1 (g r).2 T_HB)).filter
            (fun x => A ≤ ∏ r, x r ∧ ∏ r, x r < t),
          (∏ r, hbFactor Z (wDeep N) j r (x r)) * apDiscTerm N d (m * ∏ r, x r) =
        ∑ x ∈ X_all, β m * (∏ r, hbFactor Z (wDeep N) j r (x r)) * apDiscTerm N d (m * ∏ r, x r) := by
      intro m _
      rw [← Finset.sum_biUnion hG_disj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [Finset.sum_congr rfl h1, ← Finset.sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_S]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only [w]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [hrew]
  -- Bounds on `S` and `w`
  have hS_bounds : ∀ z ∈ S, 1 ≤ z ∧ z < N := by
    intro z hz
    obtain ⟨⟨m, n⟩, hmn, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hm, hn⟩ := Finset.mem_product.mp hmn
    have hn_filt := (Finset.mem_filter.mp hn).2
    have hm1 : 1 ≤ m := le_trans hM1 (hsM m hm).1
    have hprod_lt' := hprod_lt m hm n (Finset.mem_Ico.mpr ⟨hn_filt.2.1, lt_of_lt_of_le hn_filt.2.2 htB⟩)
    exact ⟨Nat.mul_pos hm1 hn_filt.1, hprod_lt'⟩
  have hw_bound : ∀ z ∈ S, |w z| ≤ Real.log N * (1 + Real.log N) * (divK 7 z : ℝ) := by
    intro z hz
    have hz1 := (hS_bounds z hz).1
    have hzN : z ≤ N := (hS_bounds z hz).2.le
    dsimp only [w]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hterm : ∀ p ∈ (sM ×ˢ X_all).filter (fun p => p.1 * (∏ r, p.2 r) = z),
        |β p.1 * ∏ r, hbFactor Z (wDeep N) j r (p.2 r)| ≤ Real.log N * (1 + Real.log N) := by
      intro p hp
      obtain ⟨hmx, hprod_z⟩ := Finset.mem_filter.mp hp
      obtain ⟨hm, hx⟩ := Finset.mem_product.mp hmx
      obtain ⟨g, _, hxg⟩ := Finset.mem_biUnion.mp hx
      have hxbox := (Finset.mem_filter.mp hxg).1
      have hx1 : ∀ r ∈ (Finset.univ : Finset (Fin (2 * j))), 1 ≤ p.2 r := fun r _ =>
        le_trans (Nat.one_le_pow _ 2 (by decide))
          (le_trans (two_pow_le_fineLo _ _ _) (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxbox r)).1)
      have hxN : ∀ r ∈ (Finset.univ : Finset (Fin (2 * j))), p.2 r ≤ N := fun r _ => by
        have hdvd : p.2 r ∣ z := by
          rw [← hprod_z]; exact dvd_trans (Finset.dvd_prod_of_mem p.2 (Finset.mem_univ r)) (dvd_mul_left _ _)
        exact le_trans (Nat.le_of_dvd hz1 hdvd) hzN
      rw [abs_mul]
      exact mul_le_mul (hβ_pt p.1 hm) (abs_prod_hbFactor_le Finset.univ hx1 hxN) (abs_nonneg _) hLpos.le
    have hcard_nat : ((sM ×ˢ X_all).filter (fun p => p.1 * (∏ r, p.2 r) = z)).card ≤ divK 7 z := by
      have hcard_eq : divK (2 * j + 1) z ≤ divK 7 z := divK_mono_left (by clear hN; omega) hz1
      refine le_trans ?_ hcard_eq
      rw [← card_tuples_prod_eq_divK (N := N) hz1 hzN]
      let emb : (ℕ × (Fin (2 * j) → ℕ)) → (Fin (2 * j + 1) → ℕ) :=
        fun p => Fin.cons p.1 p.2
      refine Finset.card_le_card_of_injOn emb ?_ ?_
      · intro p hp
        obtain ⟨hmx, hprod_z⟩ := Finset.mem_filter.mp hp
        obtain ⟨hm, hx⟩ := Finset.mem_product.mp hmx
        obtain ⟨g, _, hxg⟩ := Finset.mem_biUnion.mp hx
        have hxbox := (Finset.mem_filter.mp hxg).1
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩
        · refine Fin.cases ?_ ?_ i
          · dsimp only [emb]; rw [Fin.cons_zero]
            have hm1 : 1 ≤ p.1 := le_trans hM1 (hsM p.1 hm).1
            have hmN : p.1 ≤ N := le_trans (Nat.le_of_dvd hz1 ⟨∏ r, p.2 r, hprod_z.symm⟩) hzN
            exact Finset.mem_Icc.mpr ⟨hm1, hmN⟩
          · intro r; dsimp only [emb]; rw [Fin.cons_succ]
            have hr1 : 1 ≤ p.2 r := le_trans (Nat.one_le_pow _ 2 (by decide))
              (le_trans (two_pow_le_fineLo _ _ _) (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hxbox r)).1)
            have hdvd : p.2 r ∣ z := by
              rw [← hprod_z]; exact dvd_trans (Finset.dvd_prod_of_mem p.2 (Finset.mem_univ r)) (dvd_mul_left _ _)
            exact Finset.mem_Icc.mpr ⟨hr1, le_trans (Nat.le_of_dvd hz1 hdvd) hzN⟩
        · dsimp only [emb]; rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; exact hprod_z
      · intro p₁ _ p₂ _ heq
        apply Prod.ext
        · have := congrFun heq 0; simpa only [emb, Fin.cons_zero] using this
        · funext r; have := congrFun heq r.succ; simpa only [emb, Fin.cons_succ] using this
    calc ∑ p ∈ (sM ×ˢ X_all).filter (fun p => p.1 * (∏ r, p.2 r) = z), |β p.1 * ∏ r, hbFactor Z (wDeep N) j r (p.2 r)|
        ≤ ∑ _p ∈ (sM ×ˢ X_all).filter (fun p => p.1 * (∏ r, p.2 r) = z), (Real.log N * (1 + Real.log N)) :=
          Finset.sum_le_sum hterm
      _ = (((sM ×ˢ X_all).filter (fun p => p.1 * (∏ r, p.2 r) = z)).card : ℝ) * (Real.log N * (1 + Real.log N)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (divK 7 z : ℝ) * (Real.log N * (1 + Real.log N)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_nat) (by positivity)
      _ = Real.log N * (1 + Real.log N) * (divK 7 z : ℝ) := mul_comm _ _
  -- Bound `S.card ≤ 161 * N / L^{4_300_000}`
  have hScard : (S.card : ℝ) ≤ 161 * (N : ℝ) / (Real.log N) ^ (4_300_000 : ℝ) := by
    have hsM_card : (sM.card : ℝ) ≤ (M : ℝ) := by
      have hsub : sM ⊆ Finset.Ico M (2 * M) := fun m hm => Finset.mem_Ico.mpr (hsM m hm)
      have h1 : sM.card ≤ (Finset.Ico M (2 * M)).card := Finset.card_le_card hsub
      rw [Nat.card_Ico, show 2 * M - M = M by clear hN; omega] at h1
      exact_mod_cast h1
    have hSn_card : (S_n.card : ℝ) ≤ 2 * (Δ_n : ℝ) := by
      have h1 : S_n.card ≤ (Finset.Ico A (A + Δ_n) ∪ Finset.Ico (t - Δ_n) t).card := Finset.card_filter_le _ _
      have h2 := Finset.card_union_le (Finset.Ico A (A + Δ_n)) (Finset.Ico (t - Δ_n) t)
      have h3 : (Finset.Ico A (A + Δ_n)).card = Δ_n := by rw [Nat.card_Ico]; clear hN; omega
      have h4 : (Finset.Ico (t - Δ_n) t).card ≤ Δ_n := by rw [Nat.card_Ico]; clear hN; omega
      have h5 : S_n.card ≤ 2 * Δ_n := by clear hN; omega
      exact_mod_cast h5
    have hcard_prod : (S.card : ℝ) ≤ (sM.card : ℝ) * (S_n.card : ℝ) := by
      have h1 : S.card ≤ (sM ×ˢ S_n).card := Finset.card_image_le
      rw [Finset.card_product] at h1; exact_mod_cast h1
    have hMΔ : (M : ℝ) * (2 * (Δ_n : ℝ)) ≤ 80 * (N : ℝ) / (T_HB : ℝ) + 4 * (M : ℝ) := by
      have hfl : (⌊20 * (B : ℝ) / (T_HB : ℝ)⌋₊ : ℝ) ≤ 20 * (B : ℝ) / (T_HB : ℝ) := Nat.floor_le (by positivity)
      have hΔ : (Δ_n : ℝ) ≤ 20 * (B : ℝ) / (T_HB : ℝ) + 2 := by dsimp only [Δ_n]; push_cast; linarith only [hfl]
      have hmul := mul_le_mul_of_nonneg_left hΔ (show 0 ≤ 2 * (M : ℝ) by positivity)
      have hMB' : 40 * ((M : ℝ) * (B : ℝ)) / (T_HB : ℝ) ≤ 80 * (N : ℝ) / (T_HB : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hMB]) (Nat.cast_nonneg _)
      linarith only [hmul, hMB', show 2 * (M : ℝ) * (20 * (B : ℝ) / (T_HB : ℝ) + 2) =
        40 * ((M : ℝ) * (B : ℝ)) / (T_HB : ℝ) + 4 * (M : ℝ) by ring,
        show (M : ℝ) * (2 * (Δ_n : ℝ)) = 2 * (M : ℝ) * (Δ_n : ℝ) by ring]
    have h4M : 4 * (M : ℝ) ≤ (N : ℝ) / (Real.log N) ^ (4_300_000 : ℝ) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos _)]
      obtain ⟨m430, hm430⟩ : ∃ m : ℕ, m = 4_300_000 := ⟨_, rfl⟩
      have hLcast : (Real.log N) ^ (4_300_000 : ℝ) = (Real.log N) ^ m430 := by
        rw [← Real.rpow_natCast, hm430]; norm_num
      have hdom : (4 : ℝ) * (1 + Real.log N) ^ m430 ≤ (N : ℝ) ^ (67 / 100 : ℝ) := by
        refine deep_rpow_dominates hN (by norm_num) ?_ (by rw [hm430]; decide) ?_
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
      have hLle : (Real.log N) ^ m430 ≤ (1 + Real.log N) ^ m430 :=
        pow_le_pow_left₀ hLpos.le (by linarith only [hLpos]) m430
      have hN100 : (N : ℝ) ^ (33 / 100 : ℝ) * (N : ℝ) ^ (67 / 100 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNpos]; norm_num
      rw [hLcast]
      calc 4 * (M : ℝ) * (Real.log N) ^ m430
          = (M : ℝ) * (4 * (Real.log N) ^ m430) := by ring
        _ ≤ (N : ℝ) ^ (33 / 100 : ℝ) * (4 * (1 + Real.log N) ^ m430) :=
            mul_le_mul hM_ub (mul_le_mul_of_nonneg_left hLle (by norm_num)) (by positivity) (by positivity)
        _ ≤ (N : ℝ) ^ (33 / 100 : ℝ) * (N : ℝ) ^ (67 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_left hdom (by positivity)
        _ = (N : ℝ) := hN100
    have h80 : 80 * (N : ℝ) / (T_HB : ℝ) ≤ 80 * (N : ℝ) / (Real.log N) ^ (4_300_000 : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hLpos _) hTHB_lo
    have hstep1 : (S.card : ℝ) ≤ (M : ℝ) * (2 * (Δ_n : ℝ)) :=
      le_trans hcard_prod (mul_le_mul hsM_card hSn_card (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hpos : 0 ≤ (N : ℝ) / (Real.log N) ^ (4_300_000 : ℝ) := by positivity
    linarith only [hstep1, hMΔ, h80, h4M, hpos, show 161 * (N : ℝ) / (Real.log N) ^ (4_300_000 : ℝ) =
      80 * (N : ℝ) / (Real.log N) ^ (4_300_000 : ℝ) + (N : ℝ) / (Real.log N) ^ (4_300_000 : ℝ) +
      80 * ((N : ℝ) / (Real.log N) ^ (4_300_000 : ℝ)) by ring]
  have hdisc := sum_disc_divK7_subset_le (N := N) (D := D) (F := deepColumn.F)
    (M := Real.log N * (1 + Real.log N)) deepF_nonneg (by positivity) hD_le_N hlam hS_bounds hw_bound
  exact le_trans hdisc (typeII_bdry_dom hN hScard)

end GoldbachBelowTwo.Distribution.TransferPP
