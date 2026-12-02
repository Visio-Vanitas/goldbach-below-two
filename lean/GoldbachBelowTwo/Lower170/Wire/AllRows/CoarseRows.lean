import GoldbachBelowTwo.Lower170.Wire.AllRows.MarkedRows

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Wiring coarse-pair rows `[100 + c, 100 + d]` (both lower `sign = +1` and upper `sign = -1`)

In `Rows170.rows`, the three coarse-pair rows are `[100, 101]`, `[101, 101]`, `[101, 102]` (all
with `sign = +1`). Here we establish the exact combinatorial swap, sifting equivalence, and
presieved linear sieve decompositions for ANY `CoarsePairKey` (sorted length-2 key with entries in
`[100, 111]`):

* `rowValueAt_coarsePair` & `rowValueAt_coarsePair_labels`: exact multiset count of tagged pairs
  whose coarse keys `100 + par t` equal `key`;
* `coarseFam key N`: sets `S` of 2 distinct rough primes `< N` with `bandLabel N q < 16` whose
  multiset of `coarseKey (bandLabel N q)` equals `key`;
* `rowSum_coarse_eq_sieveCount`:
  `rowSum key N = ∑ S ∈ coarseFam key N, sieveCount (markedI N S) 1 (siftPrimes N) + excSum key N`;
* `presieveCoarseDecompLower'` / `coarseRowPreLowerAt` (`sign = +1`, zero exceptional cost);
* `presieveCoarseDecompUpper'` / `coarseRowPreUpperAt` (`sign = -1`, cost `ηx`).
-/

namespace GoldbachBelowTwo.Lower170.Wire

open GoldbachBelowTwo SignedWeight Finset GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Bridge GoldbachBelowTwo.Lower170.Decomp
  GoldbachBelowTwo.Distribution.TransferEuler.Inputs

/-- A coarse-pair key: sorted length-2 list of coarse keys in `[100, 111]`. -/
def CoarsePairKey (key : List ℕ) : Prop :=
  key.Pairwise (· ≤ ·) ∧ key.length = 2 ∧ ∀ x ∈ key, 100 ≤ x ∧ x ≤ 111

theorem coarseKey_mono : ∀ i < 16, ∀ j < 16, i ≤ j → coarseKey i ≤ coarseKey j := by
  decide +kernel

theorem coarseKey_le_111 : ∀ i < 16, coarseKey i ≤ 111 := by
  decide +kernel

theorem coarseKey_ge_100 (i : ℕ) : 100 ≤ coarseKey i := by
  unfold coarseKey; omega

/-- Exact value of `rowValueAt key l` for a coarse-pair key. -/
theorem rowValueAt_coarsePair {key : List ℕ} (hk : CoarsePairKey key) (l : List ℕ) :
    rowValueAt key l = (Multiset.count (key : Multiset ℕ)
      (Multiset.powersetCard 2 (((l : Multiset ℕ).filter (· < 16)).map coarseKey)) : ℤ) := by
  obtain ⟨hks, hlen, h100⟩ := hk
  have hss : (l.insertionSort (· ≤ ·)).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hperm : List.Perm (l.insertionSort (· ≤ ·)) l := List.perm_insertionSort _ _
  unfold rowValueAt
  dsimp only
  generalize l.insertionSort (· ≤ ·) = s at hss hperm
  have hts : (s.filter (fun x => decide (x < 16))).Pairwise (· ≤ ·) := hss.filter _
  have hcm : ((s.filter (fun x => decide (x < 16))).map coarseKey).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    refine hts.imp_of_mem fun {a b} ha hb hab => ?_
    have ha16 : a < 16 := by simpa using (List.mem_filter.1 ha).2
    have hb16 : b < 16 := by simpa using (List.mem_filter.1 hb).2
    exact coarseKey_mono a ha16 b hb16 hab
  have htag : (((s.filter (fun x => decide (x < 16))).map coarseKey : List ℕ) : Multiset ℕ) =
      ((l : Multiset ℕ).filter (· < 16)).map coarseKey := by
    rw [← Multiset.map_coe, ← Multiset.filter_coe]
    exact congrArg (Multiset.map coarseKey) (Multiset.coe_eq_coe.2 (hperm.filter _))
  have hm1 : ∀ t : ℕ, ((s.filter (fun x => decide (x < 16))).sublistsLen t).count key = 0 := by
    intro t
    rw [List.count_eq_zero]
    intro hm
    have hsub := (List.mem_sublistsLen.1 hm).1
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (by omega : 0 < key.length)
    have hmem : x ∈ s.filter (fun y => decide (y < 16)) := hsub.subset hx
    have hlt : x < 16 := by simpa using (List.mem_filter.1 hmem).2
    have hge : 100 ≤ x := (h100 x hx).1
    omega
  have hu : ((s.filter (fun j => decide (16 ≤ j ∧ j < 24))).map fun j => [j]).count key = 0 := by
    rw [List.count_eq_zero]
    intro hm
    obtain ⟨j, -, hjk⟩ := List.mem_map.1 hm
    have := congrArg List.length hjk
    simp at this
    omega
  have h2001 : ¬ (0 ∈ s ∧ key = [2001]) := fun h => by
    have := congrArg List.length h.2
    simp at this
    omega
  rw [hu, count_sublistsLen_sorted hcm hks, htag]
  simp [hm1, h2001]

/-- Coarse-pair row value on `labels N m` counts pairs of distinct prime factors with labels `< 16`
whose coarse keys equal `key`. -/
theorem rowValueAt_coarsePair_labels {key : List ℕ} (hk : CoarsePairKey key) (N m : ℕ) :
    rowValueAt key (labels N m) = (Multiset.card (Multiset.filter
      (fun S => (key : Multiset ℕ) = S.map (fun p => coarseKey (bandLabel N p)))
      (Multiset.powersetCard 2
        (m.primeFactors.val.filter (fun p => bandLabel N p < 16)))) : ℤ) := by
  rw [rowValueAt_coarsePair hk]
  unfold labels
  rw [← Multiset.map_coe, Multiset.filter_map, Multiset.map_map, Multiset.powersetCard_map,
    Multiset.count_map]
  rfl

open Classical in
/-- Marked prime pairs for a coarse-pair row `key` at `N`. -/
noncomputable def coarseFam (key : List ℕ) (N : ℕ) : Finset (Finset ℕ) :=
  ((roughPrimesBelow N).powersetCard 2).filter
    (fun S => (∀ q ∈ S, bandLabel N q < 16) ∧
      (key : Multiset ℕ) = S.val.map (fun q => coarseKey (bandLabel N q)))

theorem mem_coarseFam {key : List ℕ} {N : ℕ} {S : Finset ℕ} (hS : S ∈ coarseFam key N) :
    (∀ q ∈ S, q < N ∧ q.Prime ∧ ((roughExp : ℚ) : ℝ) ≤ logRatio N q ∧ bandLabel N q < 16) ∧
      S.card = 2 ∧ (key : Multiset ℕ) = S.val.map (fun q => coarseKey (bandLabel N q)) := by
  classical
  simp only [coarseFam, roughPrimesBelow, Finset.mem_filter, Finset.mem_powersetCard] at hS
  refine ⟨fun q hq => ?_, hS.1.2, hS.2.2⟩
  have h1 := Finset.mem_filter.1 (hS.1.1 hq)
  exact ⟨Finset.mem_range.1 h1.1, h1.2.1, h1.2.2, hS.2.1 q hq⟩

theorem coarseFam_nonempty {key : List ℕ} {N : ℕ} {S : Finset ℕ} (hS : S ∈ coarseFam key N) :
    S.Nonempty := by
  rw [← Finset.card_pos, (mem_coarseFam hS).2.1]; norm_num

theorem empty_not_mem_coarseFam (key : List ℕ) (N : ℕ) : ∅ ∉ coarseFam key N := fun h => by
  simpa using coarseFam_nonempty h

/-- Pointwise swap for a coarse-pair row on a rough `m < N`. -/
theorem rowValueAt_coarsePair_eq_card {key : List ℕ} (hk : CoarsePairKey key) {N m : ℕ}
    (hmN : m < N) (hm : IsRough N m) :
    (rowValueAt key (labels N m) : ℝ) =
      (((coarseFam key N).filter (fun S => (∏ q ∈ S, q) ∣ m)).card : ℝ) := by
  classical
  rw [rowValueAt_coarsePair_labels hk]
  have hm0 : m ≠ 0 := by have := hm.1; omega
  set A : Finset ℕ := m.primeFactors.filter (fun p => bandLabel N p < 16) with hA
  have hAval : m.primeFactors.val.filter (fun p => bandLabel N p < 16) = A.val := rfl
  rw [hAval, ← Finset.map_val_val_powersetCard, Multiset.filter_map, Multiset.card_map]
  have hcard : Multiset.card (Multiset.filter
      ((fun S => (key : Multiset ℕ) = Multiset.map (fun p => coarseKey (bandLabel N p)) S) ∘
        Finset.val)
      (A.powersetCard 2).val) =
      ((A.powersetCard 2).filter
        (fun S => (key : Multiset ℕ) = S.val.map (fun p => coarseKey (bandLabel N p)))).card := rfl
  push_cast
  rw [hcard]
  congr 1
  apply Finset.card_bij (fun S _ => S)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS
    obtain ⟨⟨hSA, hSc⟩, hSk⟩ := hS
    have hSpf : S ⊆ m.primeFactors := hSA.trans (Finset.filter_subset _ _)
    simp only [coarseFam, roughPrimesBelow, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨⟨fun q hq => ?_, hSc⟩, ⟨fun q hq => (Finset.mem_filter.1 (hSA hq)).2, hSk⟩⟩, ?_⟩
    · have hq' := hSpf hq
      have hqm : q ≤ m := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq')
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
        Nat.prime_of_mem_primeFactors hq', hm.2 q hq'⟩
    · exact (prod_dvd_iff_subset (fun q hq => Nat.prime_of_mem_primeFactors (hSpf hq)) hm0).2 hSpf
  · intro _ _ _ _ h; exact h
  · intro S hS
    simp only [coarseFam, roughPrimesBelow, Finset.mem_filter, Finset.mem_powersetCard] at hS
    obtain ⟨⟨⟨hSr, hSc⟩, ⟨hS16, hSk⟩⟩, hdvd⟩ := hS
    have hSP : ∀ q ∈ S, q.Prime := fun q hq => (Finset.mem_filter.1 (hSr hq)).2.1
    have hSpf := (prod_dvd_iff_subset hSP hm0).1 hdvd
    refine ⟨S, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨fun q hq => Finset.mem_filter.2 ⟨hSpf hq, hS16 q hq⟩, hSc⟩, hSk⟩

/-- Sifting equivalence for a coarse-pair marked set `S ∈ coarseFam key N`. -/
theorem coarse_rough_and_dvd_iff {key : List ℕ} {N : ℕ} {S : Finset ℕ} (hS : S ∈ coarseFam key N)
    {p : ℕ} (hpN : p < N) (hp : p.Prime) (hpd : ¬ p ∣ N) :
    (IsRough N (N - p) ∧ (∏ q ∈ S, q) ∣ N - p) ↔
      ((∏ q ∈ S, q) ∣ N - p ∧ ∀ q ∈ siftPrimes N, ¬ q ∣ (N - p) / ∏ q ∈ S, q) := by
  obtain ⟨hSq, -⟩ := mem_coarseFam hS
  set d := ∏ q ∈ S, q with hd
  have hp2 := hp.two_le
  have hm0 : N - p ≠ 0 := by omega
  constructor
  · rintro ⟨hr, hdv⟩
    refine ⟨hdv, fun q hq hqd => ?_⟩
    obtain ⟨-, hqP, -, hql⟩ := Finset.mem_filter.1 hq
    have hqm : q ∣ N - p := hqd.trans (Nat.div_dvd_of_dvd hdv)
    have := hr.2 q (Nat.mem_primeFactors.2 ⟨hqP, hqm, hm0⟩)
    linarith
  · rintro ⟨hdv, hsift⟩
    refine ⟨⟨?_, fun ℓ hℓ => ?_⟩, hdv⟩
    · obtain ⟨q, hq⟩ := coarseFam_nonempty hS
      have hq2 := (hSq q hq).2.1.two_le
      have hqd : q ≤ d := Nat.le_of_dvd (Finset.prod_pos fun r hr => (hSq r hr).2.1.pos)
        (Finset.dvd_prod_of_mem _ hq)
      have := Nat.le_of_dvd (by omega) hdv
      omega
    · obtain ⟨hℓP, hℓm, -⟩ := Nat.mem_primeFactors.1 hℓ
      by_cases hℓS : ℓ ∈ S
      · exact (hSq ℓ hℓS).2.2.1
      by_contra hlt
      push Not at hlt
      have hℓd : ¬ ℓ ∣ d := by
        intro h
        obtain ⟨r, hr, hℓr⟩ := (Prime.dvd_finsetProd_iff hℓP.prime _).1 h
        rw [(Nat.prime_dvd_prime_iff_eq hℓP (hSq r hr).2.1).1 hℓr] at hℓS
        exact hℓS hr
      have hcop : Nat.Coprime ℓ d := (Nat.Prime.coprime_iff_not_dvd hℓP).2 hℓd
      have hdiv : ℓ ∣ (N - p) / d := by
        have he : N - p = d * ((N - p) / d) := (Nat.mul_div_cancel' hdv).symm
        rw [he] at hℓm
        exact hcop.dvd_of_dvd_mul_left hℓm
      have hℓle : ℓ ≤ N - p := Nat.le_of_dvd (by omega) hℓm
      exact hsift ℓ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hℓP,
        not_dvd_of_dvd_sub hpN hp hpd hℓP hℓm, hlt⟩) hdiv

open Classical in
/-- Exact decomposition of a coarse-pair row into sifted counts plus `excSum`. -/
theorem rowSum_coarse_eq_sieveCount {key : List ℕ} (hk : CoarsePairKey key) (N : ℕ) :
    rowSum key N =
      ∑ S ∈ coarseFam key N, sieveCount (markedI N S) (fun _ => 1) (siftPrimes N)
      + excSum key N := by
  unfold rowSum excSum
  rw [← Finset.sum_filter_not_add_sum_filter _ (fun p => p ∣ N), Finset.filter_filter,
    Finset.filter_filter]
  have hcop : (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N) = shiftedCoprimePrimes N := rfl
  rw [hcop]
  congr 1
  have hpt : (∑ p ∈ shiftedCoprimePrimes N,
      if IsRough N (N - p) then (rowValueAt key (labels N (N - p)) : ℝ) else 0) =
      ∑ p ∈ shiftedCoprimePrimes N, ∑ S ∈ coarseFam key N,
        if IsRough N (N - p) ∧ (∏ q ∈ S, q) ∣ N - p then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpr, hpP, -⟩ := Finset.mem_filter.1 hp
    have hpN : p < N := Finset.mem_range.1 hpr
    have hp2 := hpP.two_le
    by_cases hr : IsRough N (N - p)
    · simp only [hr, ite_true]
      rw [rowValueAt_coarsePair_eq_card hk (by omega) hr, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hd : (∏ q ∈ S, q) ∣ N - p <;> simp [hd]
    · simp only [hr, ite_false]
      symm
      exact Finset.sum_eq_zero fun S _ => by simp
  rw [hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [sieveCount_markedI]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hpr, hpP, hpd⟩ := Finset.mem_filter.1 hp
  have h := coarse_rough_and_dvd_iff hS (Finset.mem_range.1 hpr) hpP hpd
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (h.1 h1) h2
  · exact absurd (h.2 h2) h1
  · rfl

theorem excSum_coarse_nonneg {key : List ℕ} (hk : CoarsePairKey key) (N : ℕ) :
    0 ≤ excSum key N := by
  classical
  unfold excSum
  refine Finset.sum_nonneg fun p _ => ?_
  split_ifs
  · rw [rowValueAt_coarsePair_labels hk]; exact_mod_cast Int.natCast_nonneg _
  · exact le_refl _

theorem rowValueAt_coarse_le_rough {key : List ℕ} (hk : CoarsePairKey key) {N m : ℕ} (hN : 1 < N)
    (hmN : m < N) (hr : IsRough N m) : (rowValueAt key (labels N m) : ℝ) ≤ 2048 := by
  rw [rowValueAt_coarsePair_labels hk]
  have h1 := Multiset.card_le_card (Multiset.filter_le
    (fun S => (key : Multiset ℕ) = S.map (fun p => coarseKey (bandLabel N p)))
    (Multiset.powersetCard 2 (m.primeFactors.val.filter (fun p => bandLabel N p < 16))))
  rw [Multiset.card_powersetCard] at h1
  have h2 := Nat.choose_le_two_pow (Multiset.card
    (m.primeFactors.val.filter (fun p => bandLabel N p < 16))) 2
  have h3 : Multiset.card (m.primeFactors.val.filter (fun p => bandLabel N p < 16))
      ≤ m.primeFactors.card := Multiset.card_le_card (Multiset.filter_le _ _)
  have h4 := card_primeFactors_rough hN hmN hr
  have h5 : 2 ^ Multiset.card (m.primeFactors.val.filter (fun p => bandLabel N p < 16))
      ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : Multiset.card (Multiset.filter
      (fun S => (key : Multiset ℕ) = S.map (fun p => coarseKey (bandLabel N p)))
      (Multiset.powersetCard 2 (m.primeFactors.val.filter (fun p => bandLabel N p < 16)))) ≤ 2048 := by
    have := le_trans h1 (le_trans h2 h5); simpa using this
  push_cast
  exact_mod_cast hle

set_option maxRecDepth 100000 in
/-- On `InRange N`, `excSum key N ≤ ηx * H N` for any coarse-pair key. -/
theorem excSum_coarse_le_ηx_H {key : List ℕ} (hk : CoarsePairKey key) {N : ℕ} (hN : InRange N) :
    excSum key N ≤ ηx * H N := by
  classical
  have hN1 : 1 < N := lt_of_lt_of_le (by norm_num) (le_trans E7_ge hN.2)
  set s := (range N).filter (fun p => p.Prime ∧ p ∣ N)
  have hterm : ∀ p ∈ s, (if IsRough N (N - p) then (rowValueAt key (labels N (N - p)) : ℝ)
      else 0) ≤ 2048 := by
    intro p hp
    have hp' := Finset.mem_filter.1 hp
    have hp2 := hp'.2.1.two_le
    split_ifs with hr
    · exact rowValueAt_coarse_le_rough hk hN1 (by omega) hr
    · norm_num
  have hsum : excSum key N ≤ (s.card : ℝ) * 2048 := by
    unfold excSum
    have := Finset.sum_le_sum hterm
    simpa [mul_comm] using this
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
  have hL := log_ge_of_range hN.2
  -- Reuse the same margin as `ExcBound`: `2048 * (log N / log 2) ≤ ηx * H N`
  have h0 := excSum_le_ηx_H markedKey_0 hN
  -- Direct bound via `L^4 / 24 ≤ N`
  set L := Real.log N with hLdef
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hexp : L ^ 4 / (Nat.factorial 4 : ℝ) ≤ N := by
    have := Real.pow_div_factorial_le_exp (x := L) hL0.le 4
    rwa [hLdef, Real.exp_log hN0] at this
  have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac, div_le_iff₀ (by norm_num)] at hexp
  have hC : (1 / 2 : ℝ) ≤ CN N := le_trans half_le_C2 (C2_le_CN N)
  have h2 : 2048 * (L / Real.log 2) ≤ 4096 * L := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  have hH : ηx * (N / (2 * L ^ 2)) ≤ ηx * H N := by
    unfold H
    apply mul_le_mul_of_nonneg_left _ (by unfold ηx; positivity)
    rw [← hLdef, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hC (by positivity : (0 : ℝ) ≤ N * L ^ 2)
    nlinarith
  have h3 : 4096 * L ≤ ηx * (N / (2 * L ^ 2)) := by
    unfold ηx
    rw [show (1 : ℝ) / 10 ^ 100 * (N / (2 * L ^ 2)) = N / (2 * 10 ^ 100 * L ^ 2) by ring,
      le_div_iff₀ (by positivity)]
    have hL3 : 0 < L ^ 3 := by positivity
    have h4 : 4096 * (2 * 10 ^ 100) * 24 * L ^ 3 ≤ L ^ 4 := by
      have : 4096 * (2 * 10 ^ 100) * 24 ≤ L := le_trans (by norm_num) hL
      nlinarith
    nlinarith
  have h4 : excSum key N ≤ 2048 * (L / Real.log 2) := by nlinarith
  clear h0
  linarith

/-- Upper band endpoint of a coarse key `c ∈ [100, 111]`. -/
def coarseBandUpper (c : ℕ) : ℚ :=
  if c = 100 then bandStart 3
  else if c = 101 then bandStart 5
  else if c = 102 then bandStart 7
  else bandStart (c - 100 + 5)

/-- Sum of coarse upper band endpoints for a coarse-pair key. -/
def coarseUpperExp (key : List ℕ) : ℚ :=
  (key.map coarseBandUpper).sum

theorem bandStart_le_coarseBandUpper :
    ∀ t < 16, bandStart (t + 1) ≤ coarseBandUpper (coarseKey t) := by
  decide +kernel

theorem prod_coarse_le {key : List ℕ} {N : ℕ} (hN : 1 < N) {S : Finset ℕ}
    (hS : S ∈ coarseFam key N) :
    ∏ q ∈ S, (q : ℝ) ≤ (N : ℝ) ^ ((coarseUpperExp key : ℚ) : ℝ) := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  obtain ⟨hSq, -, hSk⟩ := mem_coarseFam hS
  have hP0 : 0 < ∏ q ∈ S, (q : ℝ) :=
    Finset.prod_pos fun q hq => by exact_mod_cast (hSq q hq).2.1.pos
  rw [← Real.log_le_log_iff hP0 (Real.rpow_pos_of_pos hN0 _), Real.log_rpow hN0]
  rw [Real.log_prod (fun q hq => by exact_mod_cast (hSq q hq).2.1.ne_zero)]
  have hq : ∀ q ∈ S,
      Real.log (q : ℝ) ≤ ((coarseBandUpper (coarseKey (bandLabel N q)) : ℚ) : ℝ) * Real.log N := by
    intro q hqS
    have hlt16 : bandLabel N q < 16 := (hSq q hqS).2.2.2
    have hlr := logRatio_lt_bandStart_succ (by omega : bandLabel N q < 24)
    have hle : ((bandStart (bandLabel N q + 1) : ℚ) : ℝ) ≤
        ((coarseBandUpper (coarseKey (bandLabel N q)) : ℚ) : ℝ) := by
      exact_mod_cast bandStart_le_coarseBandUpper (bandLabel N q) hlt16
    unfold logRatio at hlr
    rw [div_lt_iff₀ hlN] at hlr
    have hmul := mul_le_mul_of_nonneg_right hle hlN.le
    linarith
  calc ∑ q ∈ S, Real.log (q : ℝ)
      ≤ ∑ q ∈ S, ((coarseBandUpper (coarseKey (bandLabel N q)) : ℚ) : ℝ) * Real.log N :=
        Finset.sum_le_sum hq
    _ = (∑ q ∈ S, ((coarseBandUpper (coarseKey (bandLabel N q)) : ℚ) : ℝ)) * Real.log N := by
        rw [← Finset.sum_mul]
    _ = ((coarseUpperExp key : ℚ) : ℝ) * Real.log N := by
        congr 1
        have hms : (S.val.map (fun q => ((coarseBandUpper (coarseKey (bandLabel N q)) : ℚ) : ℝ))).sum =
            ((key : Multiset ℕ).map (fun c => ((coarseBandUpper c : ℚ) : ℝ))).sum := by
          rw [hSk, Multiset.map_map]; rfl
        have hkey : ((key : Multiset ℕ).map (fun c => ((coarseBandUpper c : ℚ) : ℝ))).sum =
            ((coarseUpperExp key : ℚ) : ℝ) := by
          unfold coarseUpperExp
          rw [Multiset.map_coe, Multiset.sum_coe, Rat.cast_list_sum, List.map_map]
          rfl
        exact hms.trans hkey

theorem zRough_le_levelD_coarse {key : List ℕ} {θ : ℝ}
    (hθ : ((coarseUpperExp key : ℚ) : ℝ) + 100 / 1149 ≤ θ) {N : ℕ} (hN : 1 < N)
    {S : Finset ℕ} (hS : S ∈ coarseFam key N) : zRough N ≤ levelD θ N S := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hP := prod_coarse_le hN hS
  have hP0 : 0 < ∏ q ∈ S, (q : ℝ) :=
    Finset.prod_pos fun q hq => by exact_mod_cast ((mem_coarseFam hS).1 q hq).2.1.pos
  unfold levelD zRough
  rw [le_div_iff₀ hP0]
  calc (N : ℝ) ^ ((100 : ℝ) / 1149) * ∏ q ∈ S, (q : ℝ)
      ≤ (N : ℝ) ^ ((100 : ℝ) / 1149) * (N : ℝ) ^ ((coarseUpperExp key : ℚ) : ℝ) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
    _ = (N : ℝ) ^ ((100 : ℝ) / 1149 + ((coarseUpperExp key : ℚ) : ℝ)) := by
        rw [Real.rpow_add (by linarith)]
    _ ≤ (N : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

/-- Core lower coarse-pair row without the exceptional term. -/
noncomputable def presieveCoarseCoreLower (key : List ℕ) (hk : CoarsePairKey key) (w₀ : ℕ)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) (D : ℕ → Finset ℕ → ℝ)
    (hMertens : ∀ N, InRange N → AllLevelsMertensCond gShift (siftHigh N w₀) (1 + ε))
    (hD0 : ∀ N, InRange N → ∀ S ∈ coarseFam key N, 0 < D N S) {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |∑ S ∈ coarseFam key N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPreLower w₀ D N S)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N → (Iint - η) * H N ≤ ∑ S ∈ coarseFam key N, mainPreLower ε D N S) :
    SieveDecomp (fun N => rowSum key N - excSum key N) 1 Iint η δ where
  fam := coarseFam key
  cnt N S := sieveCount (markedI N S) (fun _ => 1) (siftPrimes N)
  main := mainPreLower ε D
  rem N S := wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N) (lamPreLower w₀ D N S)
  decomp N _ := by rw [rowSum_coarse_eq_sieveCount hk N]; ring
  sieve N hN S hS := by
    have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
    have h := sieveCount_ge_preGen (I := markedI N S) (P := siftPrimes N) w₀
      (by linarith [two_le_zRough hN4]) (hD0 N hN S hS) hε0 hε
      (fun _ hq => siftPrimes_local hN.1 hq)
      (fun _ hq => siftPrimes_lt_zRough (by omega) hq) (hMertens N hN)
    simpa [mainPreLower, lamPreLower] using h
  remainder := remainder
  mainTerm N hN := by simpa using mainTerm N hN
  sign := Or.inl rfl

/-- **Wire (coarse-pair row, lower `sign = +1`, generic)**: zero exceptional cost. -/
noncomputable def presieveCoarseDecompLower (key : List ℕ) (hk : CoarsePairKey key) (w₀ : ℕ)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) (D : ℕ → Finset ℕ → ℝ)
    (hMertens : ∀ N, InRange N → AllLevelsMertensCond gShift (siftHigh N w₀) (1 + ε))
    (hD0 : ∀ N, InRange N → ∀ S ∈ coarseFam key N, 0 < D N S) {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |∑ S ∈ coarseFam key N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPreLower w₀ D N S)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N → (Iint - η) * H N ≤ ∑ S ∈ coarseFam key N, mainPreLower ε D N S) :
    SieveDecomp (rowSum key) 1 Iint η δ := by
  have h := (presieveCoarseCoreLower key hk w₀ hε0 hε D hMertens hD0 remainder mainTerm).addExc
    (empty_not_mem_coarseFam key) (fun N _ => by
      show -(0 * H N) ≤ 1 * excSum key N
      simpa using excSum_coarse_nonneg hk N)
  rw [add_zero] at h
  exact h

/-- **Wire (coarse-pair row, lower `sign = +1`, concrete)**: `w₀ = 2^50`, `ε = 1/1000`, `D = levelD θ`. -/
noncomputable def presieveCoarseDecompLower' (key : List ℕ) (hk : CoarsePairKey key)
    (hM : MertensRSPremise) (θ : ℝ) {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |∑ S ∈ coarseFam key N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPreLower w₀ (levelD θ) N S)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N →
      (Iint - η) * H N ≤ ∑ S ∈ coarseFam key N, mainPreLower (1 / 1000) (levelD θ) N S) :
    SieveDecomp (rowSum key) 1 Iint η δ :=
  presieveCoarseDecompLower key hk w₀ (by norm_num) le_rfl (levelD θ)
    (fun N hN => mertens_siftHigh_w₀ hM hN)
    (fun N hN S hS => levelD_pos
      (lt_of_lt_of_le (by norm_num : 0 < 4096) (le_trans E7_ge hN.2))
      (fun q hq => ((mem_coarseFam hS).1 q hq).2.1.pos) θ)
    remainder mainTerm

/-- Lower coarse-pair row `key` (`[100,101]`, `[101,101]`, `[101,102]`). -/
noncomputable def coarseRowPreLowerAt (key : List ℕ) (hk : CoarsePairKey key)
    (hM : MertensRSPremise) (θ : ℝ) (rowIntegral η δ : List ℕ → ℝ)
    (remainder : ∀ N, InRange N →
      |∑ S ∈ coarseFam key N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPreLower w₀ (levelD θ) N S)| ≤ δ key * H N)
    (mainTerm : ∀ N, InRange N →
      (rowIntegral key - η key) * H N ≤
        ∑ S ∈ coarseFam key N, mainPreLower (1 / 1000) (levelD θ) N S) :
    SieveDecomp (rowSum key) 1 (rowIntegral key) (η key) (δ key) :=
  presieveCoarseDecompLower' key hk hM θ remainder mainTerm

/-- Core upper coarse-pair row without the exceptional term. -/
noncomputable def presieveCoarseCoreUpper (key : List ℕ) (hk : CoarsePairKey key) (w₀ : ℕ)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) (D : ℕ → Finset ℕ → ℝ)
    (hMertens : ∀ N, InRange N → AllLevelsMertensCond gShift (siftHigh N w₀) (1 + ε))
    (hzD : ∀ N, InRange N → ∀ S ∈ coarseFam key N, zRough N ≤ D N S) {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |∑ S ∈ coarseFam key N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPre w₀ D N S)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N → ∑ S ∈ coarseFam key N, mainPre ε D N S ≤ -((Iint - η) * H N)) :
    SieveDecomp (fun N => rowSum key N - excSum key N) (-1) Iint η δ where
  fam := coarseFam key
  cnt N S := sieveCount (markedI N S) (fun _ => 1) (siftPrimes N)
  main := mainPre ε D
  rem N S := wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N) (lamPre w₀ D N S)
  decomp N _ := by rw [rowSum_coarse_eq_sieveCount hk N]; ring
  sieve N hN S hS := by
    have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
    have h := sieveCount_le_preGen (I := markedI N S) (P := siftPrimes N) w₀
      (by linarith [two_le_zRough hN4]) (hzD N hN S hS) hε0 hε
      (fun _ hq => siftPrimes_local hN.1 hq)
      (fun _ hq => siftPrimes_lt_zRough (by omega) hq) (hMertens N hN)
    unfold mainPreUpperGen lamPreUpperGen at h
    unfold mainPre lamPre siftLow siftHigh
    linarith
  remainder := remainder
  mainTerm N hN := by have := mainTerm N hN; linarith
  sign := Or.inr rfl

/-- **Wire (coarse-pair row, upper `sign = -1`, concrete)**: `w₀ = 2^50`, `ε = 1/1000`, `D = levelD θ`. -/
noncomputable def presieveCoarseDecompUpper' (key : List ℕ) (hk : CoarsePairKey key)
    (hM : MertensRSPremise) {θ : ℝ} (hθ : ((coarseUpperExp key : ℚ) : ℝ) + 100 / 1149 ≤ θ)
    {Iint η δ : ℝ}
    (remainder : ∀ N, InRange N →
      |∑ S ∈ coarseFam key N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPre w₀ (levelD θ) N S)| ≤ δ * H N)
    (mainTerm : ∀ N, InRange N →
      ∑ S ∈ coarseFam key N, mainPre (1 / 1000) (levelD θ) N S ≤ -((Iint - η) * H N)) :
    SieveDecomp (rowSum key) (-1) Iint (η + ηx) δ :=
  (presieveCoarseCoreUpper key hk w₀ (by norm_num) le_rfl (levelD θ)
    (fun N hN => mertens_siftHigh_w₀ hM hN)
    (fun N hN S hS => zRough_le_levelD_coarse hθ
      (lt_of_lt_of_le (by norm_num) (le_trans E7_ge hN.2)) hS)
    remainder mainTerm).addExc (empty_not_mem_coarseFam key)
    (fun N hN => by have := excSum_coarse_le_ηx_H hk hN; linarith)

/-- Upper coarse-pair row `key` with `ηx` shifted into `η key`. -/
noncomputable def coarseRowPreUpperAt (key : List ℕ) (hk : CoarsePairKey key)
    (hM : MertensRSPremise) {θ : ℝ} (hθ : ((coarseUpperExp key : ℚ) : ℝ) + 100 / 1149 ≤ θ)
    (rowIntegral η δ : List ℕ → ℝ)
    (remainder : ∀ N, InRange N →
      |∑ S ∈ coarseFam key N, wRem (markedI N S) (fun _ => 1) gShift (siftPrimes N)
        (lamPre w₀ (levelD θ) N S)| ≤ δ key * H N)
    (mainTerm : ∀ N, InRange N →
      ∑ S ∈ coarseFam key N, mainPre (1 / 1000) (levelD θ) N S
        ≤ -((rowIntegral key - (η key - ηx)) * H N)) :
    SieveDecomp (rowSum key) (-1) (rowIntegral key) (η key) (δ key) :=
  SieveDecomp.ofSubAdd (presieveCoarseDecompUpper' key hk hM hθ remainder mainTerm)

end GoldbachBelowTwo.Lower170.Wire
