import GoldbachBelowTwo.Lower170.Wire.AllRows.RoughCount
import GoldbachBelowTwo.Lower170.Decomp.Buchstab

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Wiring row `[2001]` (the roughness-difference row)

In `Rows170.rows`, row `[2001]` has `sign = +1` and
`rowValueAt [2001] l = if 0 ∈ l then -1 else 0`.
On rough remainders `m = N - p`, `0 ∉ labels N m ↔ IsRoughBand1 N m` (all prime factors satisfy
`logRatio N ℓ ≥ bandStart 1 = 21 / 200`), giving the exact identity:

* `rowSum_2001_eq_roughCountBand1_sub_roughCount`:
  `rowSum [2001] N = roughCountBand1 N - roughCount N`;
* `rowSum_2001_eq_sieveCount_diff`: the `N - p = 1` terms cancel identically, leaving
  `rowSum [2001] N = sieveCount (shiftedSet N) 1 (siftPrimesBand1 N)
    - sieveCount (shiftedSet N) 1 (siftPrimes N) + excSum [2001] N`;
* `row2001Decomp_of_roughDecomps`: combines any `SieveDecomp roughCountBand1 1` and
  `SieveDecomp roughCount (-1)` directly into `SieveDecomp (rowSum [2001]) 1`;
* `presieveRow2001Decomp'` / `row2001PreAt`: presieved lower sieve on `siftPrimesBand1 N`
  minus presieved upper sieve on `siftPrimes N` (`w₀ = 2^50`, `ε = 1/1000`);
* `rowSum_2001_sieveCount_buchstab`: Buchstab-step identity expressing the sieve count difference
  as `- ∑_{q ∈ band0} sieveCount (markedI N {q}) 1 (P_{<q})`.
-/

namespace GoldbachBelowTwo.Lower170.Wire

open GoldbachBelowTwo SignedWeight Finset GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Bridge GoldbachBelowTwo.Lower170.Decomp
  GoldbachBelowTwo.Distribution.TransferEuler
  GoldbachBelowTwo.Distribution.TransferEuler.Inputs

/-- Cutoff `N ^ (21 / 200)` (lower endpoint `bandStart 1` of band 1). -/
noncomputable def zBand1 (N : ℕ) : ℝ := (N : ℝ) ^ ((21 : ℝ) / 200)

theorem bandStart_one : bandStart 1 = 21 / 200 := by decide +kernel

theorem bandStart_one_cast : ((bandStart 1 : ℚ) : ℝ) = (21 : ℝ) / 200 := by
  rw [bandStart_one]; norm_num

theorem roughExp_lt_bandStart_one : ((roughExp : ℚ) : ℝ) < ((bandStart 1 : ℚ) : ℝ) := by
  rw [roughExp_cast, bandStart_one_cast]; norm_num

theorem two_le_zBand1 {N : ℕ} (hN : 4096 ≤ N) : 2 ≤ zBand1 N := by
  have h1 : zRough N ≤ zBand1 N := by
    unfold zRough zBand1
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast le_trans (by norm_num : 1 ≤ 4096) hN)
      (by norm_num)
  exact le_trans (two_le_zRough hN) h1

/-- `m > 1` with all prime factors having `logRatio N ℓ ≥ bandStart 1 = 21 / 200`
(i.e. rough and free of band-0 prime factors). -/
def IsRoughBand1 (N m : ℕ) : Prop :=
  1 < m ∧ ∀ ℓ ∈ m.primeFactors, ((bandStart 1 : ℚ) : ℝ) ≤ logRatio N ℓ

theorem IsRoughBand1.isRough {N m : ℕ} (h : IsRoughBand1 N m) : IsRough N m :=
  ⟨h.1, fun ℓ hℓ => le_trans roughExp_lt_bandStart_one.le (h.2 ℓ hℓ)⟩

open Classical in
/-- `#{p < N prime : N - p is rough above band 0 (logRatio ≥ 21/200)}`. -/
noncomputable def roughCountBand1 (N : ℕ) : ℝ :=
  ∑ p ∈ (range N).filter Nat.Prime, if IsRoughBand1 N (N - p) then (1 : ℝ) else 0

/-- Sifting primes for `IsRoughBand1`: `q < N` prime, `q ∤ N`, `logRatio N q < bandStart 1`. -/
noncomputable def siftPrimesBand1 (N : ℕ) : Finset ℕ :=
  (range N).filter (fun q => q.Prime ∧ ¬ q ∣ N ∧ logRatio N q < ((bandStart 1 : ℚ) : ℝ))

theorem zBand1_le {N : ℕ} (hN : 1 ≤ N) : zBand1 N ≤ N := by
  unfold zBand1
  exact Real.rpow_le_self_of_one_le (by exact_mod_cast hN) (by norm_num)

theorem siftPrimesBand1_lt_zBand1 {N : ℕ} (hN : 1 < N) {q : ℕ} (hq : q ∈ siftPrimesBand1 N) :
    (q : ℝ) < zBand1 N := by
  obtain ⟨-, hqP, -, hql⟩ := Finset.mem_filter.1 hq
  rw [bandStart_one_cast] at hql
  unfold logRatio at hql
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqP.pos
  have hN0 : (0 : ℝ) < N := by positivity
  rw [div_lt_iff₀ hlN] at hql
  unfold zBand1
  rw [← Real.log_lt_log_iff hq0 (Real.rpow_pos_of_pos hN0 _), Real.log_rpow hN0]
  linarith

theorem siftPrimesBand1_eq_siftP {N : ℕ} (hN : 1 < N) :
    siftPrimesBand1 N = siftP 1 N (zBand1 N) := by
  ext q
  rw [mem_siftP, one_mul]
  constructor
  · intro hq
    obtain ⟨-, hqP, hqN, -⟩ := Finset.mem_filter.1 hq
    exact ⟨hqP, siftPrimesBand1_lt_zBand1 hN hq, hqN⟩
  · rintro ⟨hqP, hqz, hqN⟩
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hqP.pos
    have hqlt : (q : ℝ) < N := lt_of_lt_of_le hqz (zBand1_le hN.le)
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by exact_mod_cast hqlt), hqP, hqN, ?_⟩
    rw [bandStart_one_cast]
    unfold logRatio
    have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    rw [div_lt_iff₀ hlN]
    have hlog := Real.log_lt_log hq0 hqz
    unfold zBand1 at hlog
    rwa [Real.log_rpow hN0] at hlog

theorem siftPrimes_subset_siftPrimesBand1 (N : ℕ) : siftPrimes N ⊆ siftPrimesBand1 N := by
  intro q hq
  obtain ⟨h1, h2, h3, h4⟩ := Finset.mem_filter.1 hq
  exact Finset.mem_filter.2 ⟨h1, h2, h3, lt_trans h4 roughExp_lt_bandStart_one⟩

theorem siftPrimesBand1_local {N : ℕ} (hNe : Even N) {q : ℕ} (hq : q ∈ siftPrimesBand1 N) :
    q.Prime ∧ 0 ≤ gShift q ∧ gShift q < 1 := by
  obtain ⟨-, hqP, hqN, -⟩ := Finset.mem_filter.1 hq
  have hq2 : q ≠ 2 := by rintro rfl; exact hqN (even_iff_two_dvd.1 hNe)
  have hq3 : (3 : ℝ) ≤ q := by have := hqP.two_le; exact_mod_cast (by omega : 3 ≤ q)
  refine ⟨hqP, ?_, ?_⟩
  · unfold gShift; apply div_nonneg <;> linarith
  · unfold gShift; rw [div_lt_one (by linarith)]; linarith

/-- Exact value of `rowValueAt [2001] l` for every label list `l`. -/
theorem rowValueAt_2001 (l : List ℕ) :
    rowValueAt [2001] l = if 0 ∈ l then -1 else 0 := by
  have hperm : List.Perm (l.insertionSort (· ≤ ·)) l := List.perm_insertionSort _ _
  unfold rowValueAt
  dsimp only
  generalize l.insertionSort (· ≤ ·) = s at hperm
  have h1 : ∀ t : ℕ, ((s.filter (fun x => decide (x < 16))).sublistsLen t).count [2001] = 0 := by
    intro t
    rw [List.count_eq_zero]
    intro hm
    have hsub := (List.mem_sublistsLen.1 hm).1
    have hmem : 2001 ∈ s.filter (fun x => decide (x < 16)) := hsub.subset (by simp)
    have hlt := (List.mem_filter.1 hmem).2
    simp only [decide_eq_true_eq] at hlt
    omega
  have h2 : (((s.filter (fun x => decide (x < 16))).map coarseKey).sublistsLen 2).count [2001] = 0 := by
    rw [List.count_eq_zero]
    intro hm
    have hlen := (List.mem_sublistsLen.1 hm).2
    simp at hlen
  have h3 : ((s.filter (fun j => decide (16 ≤ j ∧ j < 24))).map fun j => [j]).count [2001] = 0 := by
    rw [List.count_eq_zero]
    intro hm
    obtain ⟨j, hj, hjk⟩ := List.mem_map.1 hm
    have hjlt := (List.mem_filter.1 hj).2
    simp only [decide_eq_true_eq] at hjlt
    have : j = 2001 := by simpa using hjk
    omega
  have h0iff : (0 ∈ s) ↔ (0 ∈ l) := hperm.mem_iff
  rw [h2, h3]
  simp [h1, h0iff]

theorem bandLabel_eq_zero_iff {N q : ℕ} :
    bandLabel N q = 0 ↔ logRatio N q < ((bandStart 1 : ℚ) : ℝ) := by
  classical
  unfold bandLabel
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    have h0 := h (Finset.mem_range.2 (by norm_num : 0 < 24))
    exact lt_of_not_ge h0
  · intro hlt k hk
    have hk24 := Finset.mem_range.1 hk
    have hmono : ((bandStart 1 : ℚ) : ℝ) ≤ ((bandStart (k + 1) : ℚ) : ℝ) := by
      exact_mod_cast bandStart_mono_24 0 (by norm_num) k hk24 (Nat.zero_le k)
    linarith

/-- On a rough `m`, `0 ∉ labels N m ↔ IsRoughBand1 N m`. -/
theorem zero_not_mem_labels_iff_isRoughBand1 {N m : ℕ} (hr : IsRough N m) :
    0 ∉ labels N m ↔ IsRoughBand1 N m := by
  unfold labels IsRoughBand1
  simp only [List.mem_map, List.mem_dedup, Nat.mem_primeFactorsList (by have := hr.1; omega : m ≠ 0),
    not_exists, not_and]
  constructor
  · intro h
    refine ⟨hr.1, fun ℓ hℓ => ?_⟩
    obtain ⟨hℓP, hℓm, -⟩ := Nat.mem_primeFactors.1 hℓ
    have hne : bandLabel N ℓ ≠ 0 := h ℓ ⟨hℓP, hℓm⟩
    exact not_lt.mp (fun hlt => hne (bandLabel_eq_zero_iff.mpr hlt))
  · rintro ⟨-, h⟩ ℓ ⟨hℓP, hℓm⟩ h0
    have hlt := bandLabel_eq_zero_iff.mp h0
    have hge := h ℓ (Nat.mem_primeFactors.2 ⟨hℓP, hℓm, by have := hr.1; omega⟩)
    linarith

/-- **Exact reduction of row `[2001]`**: difference of the band-0-sifted roughness count and
`roughCount`. -/
theorem rowSum_2001_eq_roughCountBand1_sub_roughCount (N : ℕ) :
    rowSum [2001] N = roughCountBand1 N - roughCount N := by
  classical
  unfold rowSum roughCountBand1 roughCount
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hr : IsRough N (N - p)
  · simp only [hr, ite_true, rowValueAt_2001]
    have hiff := zero_not_mem_labels_iff_isRoughBand1 hr
    by_cases h0 : 0 ∈ labels N (N - p)
    · have hnr1 : ¬ IsRoughBand1 N (N - p) := fun h1 => hiff.mpr h1 h0
      simp [h0, hnr1]
    · have hr1 : IsRoughBand1 N (N - p) := hiff.mp h0
      simp [h0, hr1]
  · have hnr1 : ¬ IsRoughBand1 N (N - p) := fun h1 => hr h1.isRough
    simp [hr, hnr1]

theorem roughBand1_iff_siftPrimesBand1 {N p : ℕ} (hpN : p < N) (hp : p.Prime) (hpd : ¬ p ∣ N)
    (hgt1 : 1 < N - p) :
    IsRoughBand1 N (N - p) ↔ ∀ q ∈ siftPrimesBand1 N, ¬ q ∣ N - p := by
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
/-- Exceptional term for `roughCountBand1`. -/
noncomputable def excRoughBand1 (N : ℕ) : ℝ :=
  ∑ p ∈ (range N).filter (fun p => p.Prime ∧ p ∣ N),
    if IsRoughBand1 N (N - p) then (1 : ℝ) else 0

open Classical in
theorem roughCountBand1_eq_sieveCount (N : ℕ) :
    roughCountBand1 N =
      sieveCount (shiftedSet N) (fun _ => 1) (siftPrimesBand1 N)
      + excRoughBand1 N
      - (if N - 1 ∈ shiftedCoprimePrimes N then (1 : ℝ) else 0) := by
  unfold roughCountBand1 excRoughBand1
  rw [← Finset.sum_filter_not_add_sum_filter _ (fun p => p ∣ N), Finset.filter_filter,
    Finset.filter_filter]
  have hcop : (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N) = shiftedCoprimePrimes N := rfl
  rw [hcop, sieveCount_shiftedSet]
  have hsub :
      (∑ p ∈ shiftedCoprimePrimes N,
        ((if ∀ q ∈ siftPrimesBand1 N, ¬ q ∣ N - p then (1 : ℝ) else 0)
          - (if IsRoughBand1 N (N - p) then (1 : ℝ) else 0))) =
      (if N - 1 ∈ shiftedCoprimePrimes N then (1 : ℝ) else 0) := by
    have hterm : ∀ p ∈ shiftedCoprimePrimes N,
        ((if ∀ q ∈ siftPrimesBand1 N, ¬ q ∣ N - p then (1 : ℝ) else 0)
          - (if IsRoughBand1 N (N - p) then (1 : ℝ) else 0)) =
        if p = N - 1 then (1 : ℝ) else 0 := by
      intro p hp
      obtain ⟨hpr, hpP, hpd⟩ := Finset.mem_filter.1 hp
      have hpN : p < N := Finset.mem_range.1 hpr
      by_cases he : p = N - 1
      · subst he
        have hsub1 : N - (N - 1) = 1 := by omega
        rw [hsub1]
        have hnr : ¬ IsRoughBand1 N 1 := fun h => by have := h.1; omega
        have h1 : 1 ∉ siftPrimesBand1 N := fun h => (Finset.mem_filter.1 h).2.1.ne_one rfl
        simp [hnr, h1]
      · have hgt1 : 1 < N - p := by omega
        have hiff := roughBand1_iff_siftPrimesBand1 hpN hpP hpd hgt1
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

theorem excSum_2001_eq (N : ℕ) : excSum [2001] N = excRoughBand1 N - excRough N := by
  classical
  unfold excSum excRoughBand1 excRough
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hr : IsRough N (N - p)
  · simp only [hr, ite_true, rowValueAt_2001]
    have hiff := zero_not_mem_labels_iff_isRoughBand1 hr
    by_cases h0 : 0 ∈ labels N (N - p)
    · have hnr1 : ¬ IsRoughBand1 N (N - p) := fun h1 => hiff.mpr h1 h0
      simp [h0, hnr1]
    · have hr1 : IsRoughBand1 N (N - p) := hiff.mp h0
      simp [h0, hr1]
  · have hnr1 : ¬ IsRoughBand1 N (N - p) := fun h1 => hr h1.isRough
    simp [hr, hnr1]

/-- Exact sieve-count difference identity for row `[2001]` (the `N - p = 1` terms cancel). -/
theorem rowSum_2001_eq_sieveCount_diff (N : ℕ) :
    rowSum [2001] N =
      sieveCount (shiftedSet N) (fun _ => 1) (siftPrimesBand1 N)
      - sieveCount (shiftedSet N) (fun _ => 1) (siftPrimes N)
      + excSum [2001] N := by
  rw [rowSum_2001_eq_roughCountBand1_sub_roughCount, roughCountBand1_eq_sieveCount,
    roughCount_eq_sieveCount, excSum_2001_eq]
  ring

theorem excRoughBand1_nonneg (N : ℕ) : 0 ≤ excRoughBand1 N := by
  classical
  unfold excRoughBand1
  refine Finset.sum_nonneg fun p _ => ?_
  split_ifs <;> norm_num

/-- On `InRange N`, `-(ηx * H N) ≤ excSum [2001] N`. -/
theorem neg_ηx_H_le_excSum_2001 {N : ℕ} (hN : InRange N) :
    -(ηx * H N) ≤ excSum [2001] N := by
  rw [excSum_2001_eq]
  have h1 := excRoughBand1_nonneg N
  have h2 := excRough_le_ηx_H hN
  linarith

/-- Combine any lower `SieveDecomp roughCountBand1 1` and upper `SieveDecomp roughCount (-1)`
directly into `SieveDecomp (rowSum [2001]) 1`. -/
noncomputable def row2001Decomp_of_roughDecomps {I1 η1 δ1 I0 η0 δ0 : ℝ}
    (D1 : SieveDecomp roughCountBand1 1 I1 η1 δ1)
    (D0 : SieveDecomp roughCount (-1) I0 η0 δ0) :
    SieveDecomp (rowSum [2001]) 1 (I1 + I0) (η1 + η0) (δ1 + δ0) where
  fam _ := {∅}
  cnt N _ := rowSum [2001] N
  main N _ := (∑ S ∈ D1.fam N, D1.main N S) - (∑ S ∈ D0.fam N, D0.main N S)
  rem N _ := (∑ S ∈ D1.fam N, D1.rem N S) - (∑ S ∈ D0.fam N, D0.rem N S)
  decomp N _ := by simp
  sieve N hN _ _ := by
    have h1 : ∑ S ∈ D1.fam N, (D1.main N S + D1.rem N S) ≤ roughCountBand1 N := by
      rw [D1.decomp N hN]
      exact Finset.sum_le_sum fun S hS => by simpa using D1.sieve N hN S hS
    have h0 : roughCount N ≤ ∑ S ∈ D0.fam N, (D0.main N S + D0.rem N S) := by
      rw [D0.decomp N hN]
      exact Finset.sum_le_sum fun S hS => by
        have := D0.sieve N hN S hS; linarith
    rw [Finset.sum_add_distrib] at h1 h0
    rw [rowSum_2001_eq_roughCountBand1_sub_roughCount]
    simp only [one_mul]
    linarith
  remainder N hN := by
    simp only [Finset.sum_singleton]
    have h1 := D1.remainder N hN
    have h0 := D0.remainder N hN
    have htri := abs_sub (∑ S ∈ D1.fam N, D1.rem N S) (∑ S ∈ D0.fam N, D0.rem N S)
    linarith
  mainTerm N hN := by
    simp only [Finset.sum_singleton, one_mul]
    have h1 := D1.mainTerm N hN
    have h0 := D0.mainTerm N hN
    linarith
  sign := Or.inl rfl

/-- Presieved lower weights for `siftPrimesBand1 N` on `shiftedSet N`. -/
noncomputable def lamBand1Lower (w₀ : ℕ) (D : ℕ → ℝ) (N : ℕ) : ℕ → ℝ :=
  lamPreLowerGen w₀ (zBand1 N) (siftPrimesBand1 N) (D N)

/-- Presieved lower main term for `siftPrimesBand1 N` on `shiftedSet N`. -/
noncomputable def mainBand1Lower (ε : ℝ) (D : ℕ → ℝ) (N : ℕ) : ℝ :=
  mainPreLowerGen ε (zBand1 N) (D N) (shiftedSet N) (siftPrimesBand1 N)

/-- Combined remainder of the presieved roughness-difference sieve for row `[2001]`. -/
noncomputable def rem2001Pre (w₀ : ℕ) (D1 D0 : ℕ → ℝ) (N : ℕ) : ℝ :=
  wRem (shiftedSet N) (fun _ => 1) gShift (siftPrimesBand1 N) (lamBand1Lower w₀ D1 N)
    - wRem (shiftedSet N) (fun _ => 1) gShift (siftPrimes N) (lamRoughUpper w₀ D0 N)

/-- Combined main term of the presieved roughness-difference sieve for row `[2001]`. -/
noncomputable def main2001Pre (ε : ℝ) (D1 D0 : ℕ → ℝ) (N : ℕ) : ℝ :=
  mainBand1Lower ε D1 N - mainRoughUpper ε D0 N

/-- **Wire (row `[2001]`, concrete)**: presieved lower sieve on `siftPrimesBand1 N` (`D1 = N^θ1`)
minus presieved upper sieve on `siftPrimes N` (`D0 = N^θ0`, `100/1149 ≤ θ0`). -/
noncomputable def presieveRow2001Decomp' (hM : MertensRSPremise) (θ1 : ℝ) {θ0 : ℝ}
    (hθ0 : (100 : ℝ) / 1149 ≤ θ0) {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |rem2001Pre w₀ (fun n => (n : ℝ) ^ θ1) (fun n => (n : ℝ) ^ θ0) N| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N →
      (Iint - η) * H N ≤ main2001Pre (1 / 1000) (fun n => (n : ℝ) ^ θ1) (fun n => (n : ℝ) ^ θ0) N) :
    SieveDecomp (rowSum [2001]) 1 Iint (η + ηx) δ where
  fam _ := {∅}
  cnt N _ := rowSum [2001] N
  main N _ := main2001Pre (1 / 1000) (fun n => (n : ℝ) ^ θ1) (fun n => (n : ℝ) ^ θ0) N
    + excSum [2001] N
  rem N _ := rem2001Pre w₀ (fun n => (n : ℝ) ^ θ1) (fun n => (n : ℝ) ^ θ0) N
  decomp N _ := by simp
  sieve N hN _ _ := by
    have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
    have hN1 : 1 < N := by omega
    have hN1R : (1 : ℝ) ≤ N := by exact_mod_cast hN1.le
    have hD1pos : 0 < (N : ℝ) ^ θ1 := Real.rpow_pos_of_pos (by positivity) θ1
    have hzD0 : zRough N ≤ (N : ℝ) ^ θ0 := by
      unfold zRough; exact Real.rpow_le_rpow_of_exponent_le hN1R hθ0
    have hM1 : AllLevelsMertensCond gShift ((siftPrimesBand1 N).filter (fun p => ¬ p < w₀))
        (1 + 1 / 1000) := by
      rw [siftPrimesBand1_eq_siftP hN1]
      exact mertens_siftP_high_w₀ hM hN (zBand1 N)
    have hlow : mainBand1Lower (1 / 1000) (fun n => (n : ℝ) ^ θ1) N
        + wRem (shiftedSet N) (fun _ => 1) gShift (siftPrimesBand1 N)
          (lamBand1Lower w₀ (fun n => (n : ℝ) ^ θ1) N)
        ≤ sieveCount (shiftedSet N) (fun _ => 1) (siftPrimesBand1 N) :=
      sieveCount_ge_preGen w₀ (by linarith [two_le_zBand1 hN4]) hD1pos (by norm_num) le_rfl
        (fun _ hq => siftPrimesBand1_local hN.1 hq)
        (fun _ hq => siftPrimesBand1_lt_zBand1 hN1 hq) hM1
    have hup := sieveCount_shiftedSet_le_pre hN w₀ (by norm_num) le_rfl
      (fun n => (n : ℝ) ^ θ0) hzD0 (mertens_siftHigh_w₀ hM hN)
    have hdiff := rowSum_2001_eq_sieveCount_diff N
    unfold main2001Pre rem2001Pre
    simp only [one_mul]
    linarith
  remainder N hN := by simpa using remainder N hN
  mainTerm N hN := by
    have h1 := mainTerm N hN
    have h2 := neg_ηx_H_le_excSum_2001 hN
    simp only [Finset.sum_singleton, one_mul]
    linarith
  sign := Or.inl rfl

/-- Row `[2001]` with `ηx` charged inside `η [2001]`. -/
noncomputable def row2001PreAt (hM : MertensRSPremise) (θ1 : ℝ) {θ0 : ℝ}
    (hθ0 : (100 : ℝ) / 1149 ≤ θ0) (rowIntegral η δ : List ℕ → ℝ)
    (remainder : ∀ N, InRange N →
      |rem2001Pre w₀ (fun n => (n : ℝ) ^ θ1) (fun n => (n : ℝ) ^ θ0) N| ≤ δ [2001] * H N)
    (mainTerm : ∀ N, InRange N →
      (rowIntegral [2001] - (η [2001] - ηx)) * H N ≤
        main2001Pre (1 / 1000) (fun n => (n : ℝ) ^ θ1) (fun n => (n : ℝ) ^ θ0) N) :
    SieveDecomp (rowSum [2001]) 1 (rowIntegral [2001]) (η [2001]) (δ [2001]) :=
  SieveDecomp.ofSubAdd (presieveRow2001Decomp' hM θ1 hθ0 remainder mainTerm)

/-- Buchstab-step identity for the sieve-count difference of row `[2001]`:
`S(shiftedSet N, P₁) - S(shiftedSet N, P₀) = - ∑_{q ∈ P₁ \ P₀} S(markedI N {q}, P₁_{<q})`. -/
theorem rowSum_2001_sieveCount_buchstab {N : ℕ} (hN : 1 < N) :
    sieveCount (shiftedSet N) (fun _ => 1) (siftPrimesBand1 N)
      - sieveCount (shiftedSet N) (fun _ => 1) (siftPrimes N) =
      - ∑ q ∈ siftPrimesBand1 N \ siftPrimes N,
          sieveCount (markedI N {q}) (fun _ => 1) ((siftPrimesBand1 N).filter (· < q)) := by
  have hsub := siftPrimes_subset_siftPrimesBand1 N
  have hgt : ∀ p ∈ siftPrimesBand1 N \ siftPrimes N, ∀ q ∈ siftPrimes N, q < p := by
    intro p hp q hq
    obtain ⟨hp1, hp0⟩ := Finset.mem_sdiff.1 hp
    obtain ⟨hpr, hpP, hpN, -⟩ := Finset.mem_filter.1 hp1
    have hpl : ((roughExp : ℚ) : ℝ) ≤ logRatio N p := by
      by_contra hlt
      push Not at hlt
      exact hp0 (Finset.mem_filter.2 ⟨hpr, hpP, hpN, hlt⟩)
    have hql : logRatio N q < ((roughExp : ℚ) : ℝ) := (Finset.mem_filter.1 hq).2.2.2
    have hqP := (Finset.mem_filter.1 hq).2.1
    have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    have hltlog : Real.log (q : ℝ) < Real.log (p : ℝ) := by
      unfold logRatio at hpl hql
      rw [div_lt_iff₀ hlN] at hql
      rw [le_div_iff₀ hlN] at hpl
      linarith
    exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast hqP.pos)
      (by exact_mod_cast hpP.pos)).mp hltlog
  have hbuch := buchstab_identity (shiftedSet N) (fun _ => 1) (siftPrimes N) (siftPrimesBand1 N)
    hsub hgt
  have hsum :
      ∑ q ∈ siftPrimesBand1 N \ siftPrimes N,
        sieveCount ((shiftedSet N).filter (fun n => q ∣ n)) (fun _ => 1)
          ((siftPrimesBand1 N).filter (· < q)) =
      ∑ q ∈ siftPrimesBand1 N \ siftPrimes N,
        sieveCount (markedI N {q}) (fun _ => 1) ((siftPrimesBand1 N).filter (· < q)) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqP : q.Prime := (Finset.mem_filter.1 (Finset.mem_sdiff.1 hq).1).2.1
    have hP : ∀ r ∈ (siftPrimesBand1 N).filter (· < q), r.Prime ∧ r ≠ q := fun r hr => by
      have hr' := Finset.mem_filter.1 hr
      exact ⟨(Finset.mem_filter.1 hr'.1).2.1, ne_of_lt hr'.2⟩
    rw [← markedI_empty_eq_shiftedSet]
    exact sieveCount_filter_dvd_eq N (Finset.notMem_empty q) hqP hP
  rw [hsum] at hbuch
  linarith

end GoldbachBelowTwo.Lower170.Wire
