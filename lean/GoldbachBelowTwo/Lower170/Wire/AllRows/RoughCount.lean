import GoldbachBelowTwo.Lower170.Wire.AllRows.PresieveLower

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Wiring `roughCount` via presieved linear lower sieve (`w₀ = 2^50`) on `shiftedCoprimePrimes N`

* `roughCount_eq_sieveCount`: exact identity
  `roughCount N = sieveCount (shiftedSet N) 1 (siftPrimes N) + excRough N - [N - 1 ∈ shiftedCoprimePrimes N]`
  where `shiftedSet N = (shiftedCoprimePrimes N).image (N - ·) = markedI N ∅`.
* `presieveRoughDecompLower` (generic `w₀`, `ε`, `D`) and `presieveRoughDecompLower'` (concrete
  `w₀ = 2^50`, `ε = 1/1000`, `D N = N ^ θ`): produces `SieveDecomp roughCount 1 Iint (η + ηx) δ`
  (with `roughPreAt` shifting `ηx` into `ηR`).
* `presieveRoughDecompUpper'`: presieved upper sieve for `roughCount` (sign `-1`), useful in its
  own right and for the roughness-difference row `[2001]`.
-/

namespace GoldbachBelowTwo.Lower170.Wire

open GoldbachBelowTwo SignedWeight Finset GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Bridge GoldbachBelowTwo.Lower170.Decomp
  GoldbachBelowTwo.Distribution.TransferEuler
  GoldbachBelowTwo.Distribution.TransferEuler.Inputs

theorem markedI_empty_eq_shiftedSet (N : ℕ) : markedI N ∅ = shiftedSet N := by
  unfold markedI shiftedSet
  simp

open Classical in
/-- Exceptional term for `roughCount`: primes `p < N` with `p ∣ N` and `N - p` rough. -/
noncomputable def excRough (N : ℕ) : ℝ :=
  ∑ p ∈ (range N).filter (fun p => p.Prime ∧ p ∣ N),
    if IsRough N (N - p) then (1 : ℝ) else 0

theorem excRough_nonneg (N : ℕ) : 0 ≤ excRough N := by
  classical
  unfold excRough
  refine Finset.sum_nonneg fun p _ => ?_
  split_ifs <;> norm_num

/-- `excRough N ≤ Real.log N / Real.log 2` for `1 < N`. -/
theorem excRough_le_log {N : ℕ} (hN : 1 < N) :
    excRough N ≤ Real.log N / Real.log 2 := by
  classical
  set s := (range N).filter (fun p => p.Prime ∧ p ∣ N)
  have hsum : excRough N ≤ (s.card : ℝ) := by
    unfold excRough
    have h1 : ∀ p ∈ s, (if IsRough N (N - p) then (1 : ℝ) else 0) ≤ 1 := by
      intro p _; split_ifs <;> norm_num
    simpa using Finset.sum_le_sum h1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (s.card : ℝ) * Real.log 2 ≤ Real.log N := by
    have hsd : (∏ ℓ ∈ s, ℓ) ∣ N := by
      refine (Finset.prod_dvd_prod_of_subset s N.primeFactors id ?_).trans
        (Nat.prod_primeFactors_dvd N)
      intro p hp
      have hp' := Finset.mem_filter.1 hp
      exact Nat.mem_primeFactors.2 ⟨hp'.2.1, hp'.2.2, by omega⟩
    refine card_mul_le_log (by omega) hsd (fun ℓ hℓ => ?_) (fun ℓ hℓ =>
      (Finset.mem_filter.1 hℓ).2.1.pos)
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (Finset.mem_filter.1 hℓ).2.1.two_le)
  have hdiv : (s.card : ℝ) ≤ Real.log N / Real.log 2 := by
    rw [le_div_iff₀ hlog2]; exact hcard
  linarith

/-- On `InRange N`, `excRough N ≤ ηx * H N`. -/
theorem excRough_le_ηx_H {N : ℕ} (hN : InRange N) : excRough N ≤ ηx * H N :=
  le_trans (excRough_le_log (lt_of_lt_of_le (by norm_num) (le_trans E7_ge hN.2)))
    (log_div_log2_le_ηx_H hN)

/-- Roughness of `N - p` (for `p ∈ shiftedCoprimePrimes N`, `1 < N - p`) is equivalent to
being sifted by `siftPrimes N`. -/
theorem rough_iff_siftPrimes {N p : ℕ} (hpN : p < N) (hp : p.Prime) (hpd : ¬ p ∣ N)
    (hgt1 : 1 < N - p) :
    IsRough N (N - p) ↔ ∀ q ∈ siftPrimes N, ¬ q ∣ N - p := by
  have hm0 : N - p ≠ 0 := by omega
  constructor
  · intro hr q hq hqd
    obtain ⟨-, hqP, -, hql⟩ := Finset.mem_filter.1 hq
    have := hr.2 q (Nat.mem_primeFactors.2 ⟨hqP, hqd, hm0⟩)
    linarith
  · intro hsift
    refine ⟨hgt1, fun ℓ hℓ => ?_⟩
    obtain ⟨hℓP, hℓm, -⟩ := Nat.mem_primeFactors.1 hℓ
    by_contra hlt
    push Not at hlt
    have hp2 := hp.two_le
    have hℓle : ℓ ≤ N - p := Nat.le_of_dvd (by omega) hℓm
    have hℓN : ℓ < N := by omega
    exact hsift ℓ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hℓN, hℓP,
      not_dvd_of_dvd_sub hpN hp hpd hℓP hℓm, hlt⟩) hℓm

open Classical in
/-- `sieveCount (shiftedSet N) 1 P` as a sum over `shiftedCoprimePrimes N`. -/
theorem sieveCount_shiftedSet (N : ℕ) (P : Finset ℕ) :
    sieveCount (shiftedSet N) (fun _ => 1) P =
      ∑ p ∈ shiftedCoprimePrimes N, if ∀ q ∈ P, ¬ q ∣ N - p then (1 : ℝ) else 0 := by
  have h := sieveCount_markedI N ∅ P
  rw [markedI_empty_eq_shiftedSet] at h
  simpa using h

open Classical in
/-- Exact identity relating `roughCount N` to `sieveCount (shiftedSet N) 1 (siftPrimes N)`. -/
theorem roughCount_eq_sieveCount (N : ℕ) :
    roughCount N =
      sieveCount (shiftedSet N) (fun _ => 1) (siftPrimes N)
      + excRough N
      - (if N - 1 ∈ shiftedCoprimePrimes N then (1 : ℝ) else 0) := by
  unfold roughCount excRough
  rw [← Finset.sum_filter_not_add_sum_filter _ (fun p => p ∣ N), Finset.filter_filter,
    Finset.filter_filter]
  have hcop : (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N) = shiftedCoprimePrimes N := rfl
  rw [hcop, sieveCount_shiftedSet]
  have hdiff :
      (∑ p ∈ shiftedCoprimePrimes N, if IsRough N (N - p) then (1 : ℝ) else 0) =
      (∑ p ∈ shiftedCoprimePrimes N, if ∀ q ∈ siftPrimes N, ¬ q ∣ N - p then (1 : ℝ) else 0)
        - (if N - 1 ∈ shiftedCoprimePrimes N then (1 : ℝ) else 0) := by
    have hsub :
        (∑ p ∈ shiftedCoprimePrimes N,
          ((if ∀ q ∈ siftPrimes N, ¬ q ∣ N - p then (1 : ℝ) else 0)
            - (if IsRough N (N - p) then (1 : ℝ) else 0))) =
        (if N - 1 ∈ shiftedCoprimePrimes N then (1 : ℝ) else 0) := by
      have hterm : ∀ p ∈ shiftedCoprimePrimes N,
          ((if ∀ q ∈ siftPrimes N, ¬ q ∣ N - p then (1 : ℝ) else 0)
            - (if IsRough N (N - p) then (1 : ℝ) else 0)) =
          if p = N - 1 then (1 : ℝ) else 0 := by
        intro p hp
        obtain ⟨hpr, hpP, hpd⟩ := Finset.mem_filter.1 hp
        have hpN : p < N := Finset.mem_range.1 hpr
        by_cases he : p = N - 1
        · subst he
          have hsub1 : N - (N - 1) = 1 := by omega
          rw [hsub1]
          have hnr : ¬ IsRough N 1 := fun h => by have := h.1; omega
          have h1 : 1 ∉ siftPrimes N := fun h => (Finset.mem_filter.1 h).2.1.ne_one rfl
          simp [hnr, h1]
        · have hgt1 : 1 < N - p := by omega
          have hiff := rough_iff_siftPrimes hpN hpP hpd hgt1
          simp only [he, ite_false]
          split_ifs with h1 h2 h2
          · norm_num
          · exact absurd (hiff.mpr h1) h2
          · exact absurd (hiff.mp h2) h1
          · norm_num
      rw [Finset.sum_congr rfl hterm]
      simp
    rw [Finset.sum_sub_distrib] at hsub
    linarith
  linarith

/-- Presieved lower weights for `roughCount` on `shiftedSet N`. -/
noncomputable def lamRoughLower (w₀ : ℕ) (D : ℕ → ℝ) (N : ℕ) : ℕ → ℝ :=
  lamPreLowerGen w₀ (zRough N) (siftPrimes N) (D N)

/-- Presieved upper weights for `roughCount` on `shiftedSet N`. -/
noncomputable def lamRoughUpper (w₀ : ℕ) (D : ℕ → ℝ) (N : ℕ) : ℕ → ℝ :=
  lamPreUpperGen w₀ (siftPrimes N) (D N)

/-- Presieved lower main term for `roughCount` on `shiftedSet N`. -/
noncomputable def mainRoughLower (ε : ℝ) (D : ℕ → ℝ) (N : ℕ) : ℝ :=
  mainPreLowerGen ε (zRough N) (D N) (shiftedSet N) (siftPrimes N)

/-- Presieved upper main term for `roughCount` on `shiftedSet N`. -/
noncomputable def mainRoughUpper (ε : ℝ) (D : ℕ → ℝ) (N : ℕ) : ℝ :=
  mainPreUpperGen ε (zRough N) (D N) (shiftedSet N) (siftPrimes N)

/-- Per-`N` presieved lower sieve inequality for `shiftedSet N` sifted by `siftPrimes N`. -/
theorem sieveCount_shiftedSet_ge_pre {N : ℕ} (hN : InRange N) (w₀ : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) (D : ℕ → ℝ) (hD0 : 0 < D N)
    (hM : AllLevelsMertensCond gShift (siftHigh N w₀) (1 + ε)) :
    mainRoughLower ε D N
      + wRem (shiftedSet N) (fun _ => 1) gShift (siftPrimes N) (lamRoughLower w₀ D N)
      ≤ sieveCount (shiftedSet N) (fun _ => 1) (siftPrimes N) := by
  have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
  have hz2 := two_le_zRough hN4
  exact sieveCount_ge_preGen w₀ (by linarith) hD0 hε0 hε
    (fun _ hq => siftPrimes_local hN.1 hq)
    (fun _ hq => siftPrimes_lt_zRough (by omega) hq) hM

/-- Per-`N` presieved upper sieve inequality for `shiftedSet N` sifted by `siftPrimes N`. -/
theorem sieveCount_shiftedSet_le_pre {N : ℕ} (hN : InRange N) (w₀ : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) (D : ℕ → ℝ) (hzD : zRough N ≤ D N)
    (hM : AllLevelsMertensCond gShift (siftHigh N w₀) (1 + ε)) :
    sieveCount (shiftedSet N) (fun _ => 1) (siftPrimes N) ≤
      mainRoughUpper ε D N
        + wRem (shiftedSet N) (fun _ => 1) gShift (siftPrimes N) (lamRoughUpper w₀ D N) := by
  have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
  have hz2 := two_le_zRough hN4
  exact sieveCount_le_preGen w₀ (by linarith) hzD hε0 hε
    (fun _ hq => siftPrimes_local hN.1 hq)
    (fun _ hq => siftPrimes_lt_zRough (by omega) hq) hM

/-- **Wire (`roughCount`, generic)**: presieved lower sieve on `shiftedSet N`, absorbing the
possible `-1` at `p = N - 1` into `ηx`. -/
noncomputable def presieveRoughDecompLower (w₀ : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000)
    (D : ℕ → ℝ) (hD0 : ∀ N, InRange N → 0 < D N)
    (hMertens : ∀ N, InRange N → AllLevelsMertensCond gShift (siftHigh N w₀) (1 + ε))
    {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |wRem (shiftedSet N) (fun _ => 1) gShift (siftPrimes N) (lamRoughLower w₀ D N)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N → (Iint - η) * H N ≤ mainRoughLower ε D N) :
    SieveDecomp roughCount 1 Iint (η + ηx) δ where
  fam _ := {∅}
  cnt N _ := roughCount N
  main N _ := mainRoughLower ε D N - 1
  rem N _ := wRem (shiftedSet N) (fun _ => 1) gShift (siftPrimes N) (lamRoughLower w₀ D N)
  decomp N _ := by simp
  sieve N hN S hS := by
    have h1 := sieveCount_shiftedSet_ge_pre hN w₀ hε0 hε D (hD0 N hN) (hMertens N hN)
    have h2 := roughCount_eq_sieveCount N
    have h3 := excRough_nonneg N
    have h4 : (if N - 1 ∈ shiftedCoprimePrimes N then (1 : ℝ) else 0) ≤ 1 := by
      split_ifs <;> norm_num
    simp only [one_mul]
    linarith
  remainder N hN := by simpa using remainder N hN
  mainTerm N hN := by
    have h1 := mainTerm N hN
    have h2 := one_le_ηx_H hN
    simp only [Finset.sum_singleton, one_mul]
    linarith
  sign := Or.inl rfl

/-- **Wire (`roughCount`, concrete)**: `w₀ = 2^50`, `ε = 1/1000`, `D N = N ^ θ`.
Works for ANY `θ : ℝ` (since `0 < N ^ θ` always holds and `lamRoughLower` switches to `0` if
`D < zRough^2`). -/
noncomputable def presieveRoughDecompLower' (hM : MertensRSPremise) (θ : ℝ)
    {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |wRem (shiftedSet N) (fun _ => 1) gShift (siftPrimes N)
        (lamRoughLower w₀ (fun n => (n : ℝ) ^ θ) N)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N →
      (Iint - η) * H N ≤ mainRoughLower (1 / 1000) (fun n => (n : ℝ) ^ θ) N) :
    SieveDecomp roughCount 1 Iint (η + ηx) δ :=
  presieveRoughDecompLower w₀ (by norm_num) le_rfl (fun n => (n : ℝ) ^ θ)
    (fun N hN => Real.rpow_pos_of_pos
      (by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 4096) (le_trans E7_ge hN.2)) θ)
    (fun N hN => mertens_siftHigh_w₀ hM hN)
    remainder mainTerm

/-- `roughCount` with `ηx` charged inside `ηR` (mirroring `rowPreAt`). -/
noncomputable def roughPreAt (hM : MertensRSPremise) (θ : ℝ) (roughIntegral ηR δR : ℝ)
    (remainder : ∀ N, InRange N →
      |wRem (shiftedSet N) (fun _ => 1) gShift (siftPrimes N)
        (lamRoughLower w₀ (fun n => (n : ℝ) ^ θ) N)| ≤ δR * H N)
    (mainTerm : ∀ N, InRange N →
      (roughIntegral - (ηR - ηx)) * H N ≤ mainRoughLower (1 / 1000) (fun n => (n : ℝ) ^ θ) N) :
    SieveDecomp roughCount 1 roughIntegral ηR δR :=
  SieveDecomp.ofSubAdd (presieveRoughDecompLower' hM θ remainder mainTerm)

/-- **Wire (`roughCount`, upper, concrete)**: `w₀ = 2^50`, `ε = 1/1000`, `D N = N ^ θ`
(`100 / 1149 ≤ θ`). -/
noncomputable def presieveRoughDecompUpper' (hM : MertensRSPremise) {θ : ℝ}
    (hθ : (100 : ℝ) / 1149 ≤ θ) {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |wRem (shiftedSet N) (fun _ => 1) gShift (siftPrimes N)
        (lamRoughUpper w₀ (fun n => (n : ℝ) ^ θ) N)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N →
      mainRoughUpper (1 / 1000) (fun n => (n : ℝ) ^ θ) N ≤ -((Iint - η) * H N)) :
    SieveDecomp roughCount (-1) Iint (η + ηx) δ where
  fam _ := {∅}
  cnt N _ := roughCount N
  main N _ := mainRoughUpper (1 / 1000) (fun n => (n : ℝ) ^ θ) N + excRough N
  rem N _ := wRem (shiftedSet N) (fun _ => 1) gShift (siftPrimes N)
    (lamRoughUpper w₀ (fun n => (n : ℝ) ^ θ) N)
  decomp N _ := by simp
  sieve N hN _ _ := by
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (by norm_num : 1 ≤ 4096) (le_trans E7_ge hN.2)
    have hzD : zRough N ≤ (N : ℝ) ^ θ := by
      unfold zRough; exact Real.rpow_le_rpow_of_exponent_le hN1 hθ
    have h1 := sieveCount_shiftedSet_le_pre hN w₀ (by norm_num) le_rfl (fun n => (n : ℝ) ^ θ)
      hzD (mertens_siftHigh_w₀ hM hN)
    have h2 := roughCount_eq_sieveCount N
    have h3 : (0 : ℝ) ≤ if N - 1 ∈ shiftedCoprimePrimes N then 1 else 0 := by
      split_ifs <;> norm_num
    linarith
  remainder N hN := by simpa using remainder N hN
  mainTerm N hN := by
    have h1 := mainTerm N hN
    have h2 := excRough_le_ηx_H hN
    simp only [Finset.sum_singleton]
    linarith
  sign := Or.inr rfl

end GoldbachBelowTwo.Lower170.Wire
