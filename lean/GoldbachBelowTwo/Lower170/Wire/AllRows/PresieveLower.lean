import GoldbachBelowTwo.Lower170.Wire.PresieveRow
import GoldbachBelowTwo.Lower170.Wire.Rows170Three

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Presieved linear lower sieve, general-cutoff presieved sieves, and exact band-sum levels

Extends `Wire/PresieveWeights.lean` and `Wire/Level.lean` to:
* `lowerWeights_riLam_split` & `wDensity_lower_split`: presieved Rosser–Iwaniec lower weights
  `riLam Q P' (DMinus D)` on `P = Q ∪ P'`;
* `sieveCount_le_preGen` & `sieveCount_ge_preGen`: presieved upper/lower sieve inequalities for
  arbitrary sifting sets `P = siftP 1 N z` (covering `siftPrimes N`, `siftPrimesBand1 N`, and
  Buchstab-truncated prime sets `P_{<w}`, `P_{<ℓ}`), using `0` weights automatically whenever
  `D < z^2` in the lower sieve;
* `keyUpperExp` & `zRough_le_levelD_exact`: exact per-key band upper-endpoint sum
  `∑_{i ∈ key} bandStart (i + 1)` giving `zRough N ≤ levelD θ N S` for all marked rows of
  lengths `1..4` without the coarse uniform `|key| · 589/2000` overcount;
* `one_le_ηx_H` & `log_div_log2_le_ηx_H`: reusable exceptional-term bounds on `InRange N`.
-/

namespace GoldbachBelowTwo.Lower170.Wire

open GoldbachBelowTwo SignedWeight Finset GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
  GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Bridge GoldbachBelowTwo.Lower170.Decomp
  GoldbachBelowTwo.Distribution.TransferEuler
  GoldbachBelowTwo.Distribution.TransferEuler.Inputs

section PresieveLowerWeights

variable {Q P' P : Finset ℕ}

theorem lowerWeights_riLam_split (h : PrimeSplit Q P') (hQP : Q ∪ P' = P) {D : ℝ} (hD : 1 < D)
    (hPD : ∀ p ∈ P', (p : ℝ) < D) :
    LowerWeights P ((∏ p ∈ Q, (p : ℝ)) * D) (riLam Q P' (DMinus D)) where
  bound d := riLam_abs_le_one h d
  level d _ hd := by
    obtain ⟨S, hS, T, hT, he⟩ := riLam_support hd
    have hSQ := Finset.mem_powerset.mp hS
    have hTP := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hlt := riLam_lower_prod_lt (Q := Q) (P' := P') D hD hSQ
      (fun p hp => (h.primeQ p hp).one_le) (h.disj.mono hSQ hTP) hTP hPD
      (Finset.mem_filter.mp hT).2
    rw [he] at hlt
    exact hlt
  lower n := by
    have hP : ∀ p ∈ P, p.Prime := fun p hp => by
      rw [← hQP] at hp
      rcases Finset.mem_union.1 hp with h1 | h1
      · exact h.primeQ p h1
      · exact h.primeP p h1
    rw [wSum_eq_sum_divisors_gcd hP, siftInd_eq_coprimeInd_split hP hQP]
    exact riLam_lower_pointwise h D hD.le (Nat.gcd_ne_zero_right (prodP_ne_zero hP))

/-- **Presieved linear lower sieve (density)**. -/
theorem wDensity_lower_split (h : PrimeSplit Q P') (hQP : Q ∪ P' = P) (g : ℕ → ℝ)
    {z D ε : ℝ} (hz : 1 < z) (hz2D : z ^ 2 ≤ D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000)
    (hPz : ∀ p ∈ P', (p : ℝ) < z) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1)
    (hCond : AllLevelsMertensCond g P' (1 + ε)) :
    eulerProd g P * (buchstabf cBuchstab (Real.log D / Real.log z) - 25000 * ε) ≤
      wDensity P g (riLam Q P' (DMinus D)) := by
  have hP : ∀ p ∈ P, p.Prime := fun p hp => by
    rw [← hQP] at hp
    rcases Finset.mem_union.1 hp with h1 | h1
    · exact h.primeQ p h1
    · exact h.primeP p h1
  have hsub : ∀ p ∈ Q, p ∈ P := fun p hp => hQP ▸ Finset.mem_union_left _ hp
  have hsub' : ∀ p ∈ P', p ∈ P := fun p hp => hQP ▸ Finset.mem_union_right _ hp
  have hX : ∀ S ⊆ Q, ∀ T ⊆ P', DMinus D T → ∏ p ∈ S ∪ T, p < ∏ p ∈ P, p + 1 :=
    fun S hS T hT _ => Nat.lt_succ_of_le (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (prodP_ne_zero hP)) (prod_union_dvd hQP hS hT))
  have hmain := linear_sieve_lower h g (gMul g) (∏ p ∈ P, p + 1) hz hz2D hε0 hε hPz
    (fun p hp => hg p (hsub' p hp)) (fun p hp => (hg p (hsub p hp)).2) hCond hX (gMul_prod g)
  rw [hQP] at hmain
  rw [wDensity_riLam_split hP hQP]
  exact hmain

end PresieveLowerWeights

section GeneralPresieve

/-- Presieved upper weights on an arbitrary prime set `P`, split at `w₀`, level `D`. -/
noncomputable def lamPreUpperGen (w₀ : ℕ) (P : Finset ℕ) (D : ℝ) : ℕ → ℝ :=
  riLam (P.filter (fun p => p < w₀)) (P.filter (fun p => ¬ p < w₀)) (DPlus D)

open Classical in
/-- Presieved lower weights on an arbitrary prime set `P` with cutoff `z` and level `D`:
uses `riLam Q P' (DMinus D)` when `z^2 ≤ D`, and `0` when `D < z^2` (where `f(s) = 0`). -/
noncomputable def lamPreLowerGen (w₀ : ℕ) (z : ℝ) (P : Finset ℕ) (D : ℝ) : ℕ → ℝ :=
  if z ^ 2 ≤ D then
    riLam (P.filter (fun p => p < w₀)) (P.filter (fun p => ¬ p < w₀)) (DMinus D)
  else 0

/-- General presieved upper main term for sifting `I` by `P` (below `z`) at level `D`. -/
noncomputable def mainPreUpperGen (ε z D : ℝ) (I P : Finset ℕ) : ℝ :=
  sieveMass I (fun _ => 1) *
    (eulerProd gShift P * (buchstabF cBuchstab (Real.log D / Real.log z) + 25000 * ε))

/-- General presieved lower main term for sifting `I` by `P` (below `z`) at level `D`. -/
noncomputable def mainPreLowerGen (ε z D : ℝ) (I P : Finset ℕ) : ℝ :=
  sieveMass I (fun _ => 1) *
    (eulerProd gShift P * (buchstabf cBuchstab (Real.log D / Real.log z) - 25000 * ε))

/-- Local properties of `gShift` on `siftP 1 N z` for even `N`. -/
theorem siftP_local {N : ℕ} (hNe : Even N) {z : ℝ} {q : ℕ} (hq : q ∈ siftP 1 N z) :
    q.Prime ∧ 0 ≤ gShift q ∧ gShift q < 1 := by
  obtain ⟨hqP, -, hqN⟩ := mem_siftP.mp hq
  rw [one_mul] at hqN
  have hq2 : q ≠ 2 := by rintro rfl; exact hqN (even_iff_two_dvd.1 hNe)
  have hq3 : (3 : ℝ) ≤ q := by have := hqP.two_le; exact_mod_cast (by omega : 3 ≤ q)
  refine ⟨hqP, ?_, ?_⟩
  · unfold gShift; apply div_nonneg <;> linarith
  · unfold gShift; rw [div_lt_one (by linarith)]; linarith

/-- All-levels Mertens condition on the high part `≥ w₀` of `siftP 1 N z`, for ANY cutoff `z`. -/
theorem mertens_siftP_high_w₀ (hM : MertensRSPremise) {N : ℕ} (hN : InRange N) (z : ℝ) :
    AllLevelsMertensCond gShift ((siftP 1 N z).filter (fun p => ¬ p < w₀)) (1 + 1 / 1000) := by
  have hR : (siftP 1 N z).filter (fun p => ¬ p < w₀) = siftR 1 N z w₀ := rfl
  rw [hR, gShift_eq_gT]
  refine mertens_mono (fun p hp => ?_) mertensK_w₀_le
    (allLevelsMertensCond_siftR hM (by rw [one_mul]; exact even_iff_two_dvd.1 hN.1) z
      (by unfold w₀; norm_num))
  have hloc := siftP_local hN.1 (Finset.mem_filter.1 hp).1
  exact hloc.2.2.le

/-- Filtering `siftPrimes N` by `(q : ℝ) < w` gives `siftP 1 N (min w (zRough N))`. -/
theorem siftPrimes_filter_lt_eq_siftP {N : ℕ} (hN : 1 < N) (w : ℝ) :
    (siftPrimes N).filter (fun q : ℕ => (q : ℝ) < w) = siftP 1 N (min w (zRough N)) := by
  rw [siftPrimes_eq_siftP hN]
  ext q
  simp only [Finset.mem_filter, mem_siftP, lt_min_iff]
  tauto

/-- Filtering `siftPrimes N` by `q < ℓ` (with `ℓ ∈ siftPrimes N`) gives `siftP 1 N (ℓ : ℝ)`. -/
theorem siftPrimes_filter_nat_lt_eq_siftP {N : ℕ} (hN : 1 < N) {ℓ : ℕ} (hℓ : ℓ ∈ siftPrimes N) :
    (siftPrimes N).filter (fun q => q < ℓ) = siftP 1 N (ℓ : ℝ) := by
  have hℓz : (ℓ : ℝ) < zRough N := siftPrimes_lt_zRough hN hℓ
  have hmin : min (ℓ : ℝ) (zRough N) = (ℓ : ℝ) := min_eq_left hℓz.le
  rw [← hmin, ← siftPrimes_filter_lt_eq_siftP hN (ℓ : ℝ)]
  ext q
  simp only [Finset.mem_filter, Nat.cast_lt]

/-- General presieved upper sieve inequality on `(I, P, z, D)`. -/
theorem sieveCount_le_preGen {I P : Finset ℕ} (w₀ : ℕ) {z D ε : ℝ}
    (hz : 1 < z) (hzD : z ≤ D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000)
    (hP : ∀ p ∈ P, p.Prime ∧ 0 ≤ gShift p ∧ gShift p < 1)
    (hPz : ∀ p ∈ P, (p : ℝ) < z)
    (hM : AllLevelsMertensCond gShift (P.filter (fun p => ¬ p < w₀)) (1 + ε)) :
    sieveCount I (fun _ => 1) P ≤
      mainPreUpperGen ε z D I P + wRem I (fun _ => 1) gShift P (lamPreUpperGen w₀ P D) := by
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hsplit := primeSplit_filter hPprime w₀
  have hQP := filter_union_split (P := P) w₀
  have hD1 : 1 < D := lt_of_lt_of_le hz hzD
  have hw := upperWeights_riLam_split hsplit hQP hD1
  have h1 := sieveCount_le_of_upperWeights I (fun _ => 1) gShift P (fun _ => zero_le_one) hw
  have hd := wDensity_upper_split hsplit hQP gShift hz hzD hε0 hε
    (fun p hp => hPz p (Finset.mem_filter.1 hp).1)
    (fun p hp => ⟨(hP p hp).2.1, (hP p hp).2.2.le⟩) hM
  have hX : 0 ≤ sieveMass I (fun _ => (1 : ℝ)) := Finset.sum_nonneg fun _ _ => zero_le_one
  have hmul := mul_le_mul_of_nonneg_left hd hX
  unfold mainPreUpperGen lamPreUpperGen
  linarith

/-- General presieved lower sieve inequality on `(I, P, z, D)` (works for ALL `0 < D`,
switching to `0` weights automatically when `D < z^2`). -/
theorem sieveCount_ge_preGen {I P : Finset ℕ} (w₀ : ℕ) {z D ε : ℝ}
    (hz : 1 < z) (hD0 : 0 < D) (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000)
    (hP : ∀ p ∈ P, p.Prime ∧ 0 ≤ gShift p ∧ gShift p < 1)
    (hPz : ∀ p ∈ P, (p : ℝ) < z)
    (hM : AllLevelsMertensCond gShift (P.filter (fun p => ¬ p < w₀)) (1 + ε)) :
    mainPreLowerGen ε z D I P + wRem I (fun _ => 1) gShift P (lamPreLowerGen w₀ z P D) ≤
      sieveCount I (fun _ => 1) P := by
  classical
  have hPprime : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  have hX : 0 ≤ sieveMass I (fun _ => (1 : ℝ)) := Finset.sum_nonneg fun _ _ => zero_le_one
  by_cases hz2 : z ^ 2 ≤ D
  · have hsplit := primeSplit_filter hPprime w₀
    have hQP := filter_union_split (P := P) w₀
    have hzD : z ≤ D := by nlinarith
    have hD1 : 1 < D := lt_of_lt_of_le hz hzD
    have hPD : ∀ p ∈ P.filter (fun p => ¬ p < w₀), (p : ℝ) < D := fun p hp =>
      lt_of_lt_of_le (hPz p (Finset.mem_filter.1 hp).1) hzD
    have hw := lowerWeights_riLam_split hsplit hQP hD1 hPD
    have h1 := sieveCount_ge_of_lowerWeights I (fun _ => 1) gShift P (fun _ => zero_le_one) hw
    have hd := wDensity_lower_split hsplit hQP gShift hz hz2 hε0 hε
      (fun p hp => hPz p (Finset.mem_filter.1 hp).1)
      (fun p hp => ⟨(hP p hp).2.1, (hP p hp).2.2.le⟩) hM
    have hmul := mul_le_mul_of_nonneg_left hd hX
    unfold mainPreLowerGen lamPreLowerGen
    simp only [hz2, ite_true]
    linarith
  · have hlam0 : lamPreLowerGen w₀ z P D = 0 := by
      unfold lamPreLowerGen; simp only [hz2, ite_false]
    have hrem0 : wRem I (fun _ => 1) gShift P 0 = 0 := by
      simp [wRem]
    have hcnt0 : 0 ≤ sieveCount I (fun _ => 1) P := by
      rw [sieveCount_eq_sum_siftInd]
      refine Finset.sum_nonneg fun n _ => ?_
      unfold siftInd; split_ifs <;> norm_num
    have hlz : 0 < Real.log z := Real.log_pos hz
    have hlt : Real.log D < 2 * Real.log z := by
      have hl2 : Real.log (z ^ 2) = 2 * Real.log z := by rw [Real.log_pow]; norm_num
      rw [← hl2]
      exact Real.log_lt_log hD0 (lt_of_not_ge hz2)
    have hs : Real.log D / Real.log z ≤ 2 := by
      rw [div_le_iff₀ hlz]; linarith
    have hf0 : buchstabf cBuchstab (Real.log D / Real.log z) = 0 := buchstabf_le_two cBuchstab hs
    have hV0 : 0 ≤ eulerProd gShift P :=
      Finset.prod_nonneg fun p hp => by linarith [(hP p hp).2.2]
    rw [hlam0, hrem0, add_zero]
    unfold mainPreLowerGen
    rw [hf0]
    have hprod : eulerProd gShift P * (0 - 25000 * ε) ≤ 0 := by nlinarith
    have hmain_le : sieveMass I (fun _ => 1) * (eulerProd gShift P * (0 - 25000 * ε)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hX hprod
    linarith

end GeneralPresieve

section ExactBandLevels

/-- Exact sum of band upper endpoints `∑_{i ∈ key} bandStart (i + 1)` for a marked key. -/
def keyUpperExp (key : List ℕ) : ℚ :=
  (key.map fun i => bandStart (i + 1)).sum

theorem bandStart_mono_24 :
    ∀ j < 24, ∀ k < 24, j ≤ k → bandStart (j + 1) ≤ bandStart (k + 1) := by
  decide +kernel

/-- Every prime with `bandLabel N q < 24` satisfies `logRatio N q < bandStart (bandLabel N q + 1)`. -/
theorem logRatio_lt_bandStart_succ {N q : ℕ} (h : bandLabel N q < 24) :
    logRatio N q < ((bandStart (bandLabel N q + 1) : ℚ) : ℝ) := by
  classical
  set k := bandLabel N q
  by_contra hc
  push Not at hc
  have hsub : Finset.range (k + 1) ⊆ (Finset.range 24).filter
      (fun j => ((bandStart (j + 1) : ℚ) : ℝ) ≤ logRatio N q) := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), ?_⟩
    have hmono : ((bandStart (j + 1) : ℚ) : ℝ) ≤ ((bandStart (k + 1) : ℚ) : ℝ) := by
      exact_mod_cast bandStart_mono_24 j (by omega) k h hjk
    linarith
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have hkdef : ((Finset.range 24).filter
      (fun j => ((bandStart (j + 1) : ℚ) : ℝ) ≤ logRatio N q)).card = k := rfl
  omega

/-- Exact upper bound `∏_{q ∈ S} q ≤ N ^ (keyUpperExp key)` for any `S ∈ markedFam key N`. -/
theorem prod_marked_le_exact {key : List ℕ} (hk : MarkedKey key) {N : ℕ} (hN : 1 < N)
    {S : Finset ℕ} (hS : S ∈ markedFam key N) :
    ∏ q ∈ S, (q : ℝ) ≤ (N : ℝ) ^ ((keyUpperExp key : ℚ) : ℝ) := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hS' := hS
  simp only [markedFam, roughPrimesBelow, Finset.mem_filter, Finset.mem_powersetCard] at hS'
  obtain ⟨⟨hSr, -⟩, hSk⟩ := hS'
  have hP0 : 0 < ∏ q ∈ S, (q : ℝ) :=
    Finset.prod_pos fun q hq => by exact_mod_cast (Finset.mem_filter.1 (hSr hq)).2.1.pos
  rw [← Real.log_le_log_iff hP0 (Real.rpow_pos_of_pos hN0 _), Real.log_rpow hN0]
  rw [Real.log_prod (fun q hq => by exact_mod_cast (Finset.mem_filter.1 (hSr hq)).2.1.ne_zero)]
  have hq : ∀ q ∈ S, Real.log (q : ℝ) ≤ ((bandStart (bandLabel N q + 1) : ℚ) : ℝ) * Real.log N := by
    intro q hqS
    have hmem : bandLabel N q ∈ (key : Multiset ℕ) := by
      rw [hSk]; exact Multiset.mem_map_of_mem _ hqS
    have hlt16 : bandLabel N q < 16 := hk.2.2.2 _ (by simpa using hmem)
    have hlr := logRatio_lt_bandStart_succ (by omega : bandLabel N q < 24)
    unfold logRatio at hlr
    rw [div_lt_iff₀ hlN] at hlr
    linarith
  calc ∑ q ∈ S, Real.log (q : ℝ)
      ≤ ∑ q ∈ S, ((bandStart (bandLabel N q + 1) : ℚ) : ℝ) * Real.log N :=
        Finset.sum_le_sum hq
    _ = (∑ q ∈ S, ((bandStart (bandLabel N q + 1) : ℚ) : ℝ)) * Real.log N := by
        rw [← Finset.sum_mul]
    _ = ((keyUpperExp key : ℚ) : ℝ) * Real.log N := by
        congr 1
        have hms : (S.val.map (fun q => ((bandStart (bandLabel N q + 1) : ℚ) : ℝ))).sum =
            ((key : Multiset ℕ).map (fun i => ((bandStart (i + 1) : ℚ) : ℝ))).sum := by
          rw [hSk, Multiset.map_map]; rfl
        have hkey : ((key : Multiset ℕ).map (fun i => ((bandStart (i + 1) : ℚ) : ℝ))).sum =
            ((keyUpperExp key : ℚ) : ℝ) := by
          unfold keyUpperExp
          rw [Multiset.map_coe, Multiset.sum_coe, Rat.cast_list_sum, List.map_map]
          rfl
        exact hms.trans hkey

/-- Exact version of `zRough_le_levelD`: `zRough N ≤ levelD θ N S` whenever
`(keyUpperExp key : ℝ) + 100 / 1149 ≤ θ`. -/
theorem zRough_le_levelD_exact {key : List ℕ} (hk : MarkedKey key) {θ : ℝ}
    (hθ : ((keyUpperExp key : ℚ) : ℝ) + 100 / 1149 ≤ θ) {N : ℕ} (hN : 1 < N)
    {S : Finset ℕ} (hS : S ∈ markedFam key N) : zRough N ≤ levelD θ N S := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hP := prod_marked_le_exact hk hN hS
  have hP0 := prod_marked_pos hk hS
  unfold levelD zRough
  rw [le_div_iff₀ hP0]
  calc (N : ℝ) ^ ((100 : ℝ) / 1149) * ∏ q ∈ S, (q : ℝ)
      ≤ (N : ℝ) ^ ((100 : ℝ) / 1149) * (N : ℝ) ^ ((keyUpperExp key : ℚ) : ℝ) :=
        mul_le_mul_of_nonneg_left hP (by positivity)
    _ = (N : ℝ) ^ ((100 : ℝ) / 1149 + ((keyUpperExp key : ℚ) : ℝ)) := by
        rw [Real.rpow_add (by linarith)]
    _ ≤ (N : ℝ) ^ θ := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

theorem levelD_pos {N : ℕ} (hN : 0 < N) {S : Finset ℕ} (hS : ∀ q ∈ S, 0 < q) (θ : ℝ) :
    0 < levelD θ N S := by
  unfold levelD
  exact div_pos (Real.rpow_pos_of_pos (by exact_mod_cast hN) θ)
    (Finset.prod_pos fun q hq => by exact_mod_cast hS q hq)

end ExactBandLevels

section ExceptionalBounds

set_option maxRecDepth 100000 in
/-- On `InRange N`, `Real.log N / Real.log 2 ≤ ηx * H N`. -/
theorem log_div_log2_le_ηx_H {N : ℕ} (hN : InRange N) :
    Real.log N / Real.log 2 ≤ ηx * H N := by
  have hN1 : 1 < N := lt_of_lt_of_le (by norm_num) (le_trans E7_ge hN.2)
  have hL := log_ge_of_range hN.2
  set L := Real.log N with hLdef
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hexp : L ^ 4 / (Nat.factorial 4 : ℝ) ≤ N := by
    have := Real.pow_div_factorial_le_exp (x := L) hL0.le 4
    rwa [hLdef, Real.exp_log hN0] at this
  have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hfac, div_le_iff₀ (by norm_num)] at hexp
  have hC : (1 / 2 : ℝ) ≤ CN N := le_trans half_le_C2 (C2_le_CN N)
  have h2 : L / Real.log 2 ≤ 2 * L := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hH : ηx * (N / (2 * L ^ 2)) ≤ ηx * H N := by
    unfold H
    apply mul_le_mul_of_nonneg_left _ (by unfold ηx; positivity)
    rw [← hLdef, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right hC (by positivity : (0 : ℝ) ≤ N * L ^ 2)
    nlinarith
  have h3 : 2 * L ≤ ηx * (N / (2 * L ^ 2)) := by
    unfold ηx
    rw [show (1 : ℝ) / 10 ^ 100 * (N / (2 * L ^ 2)) = N / (2 * 10 ^ 100 * L ^ 2) by ring,
      le_div_iff₀ (by positivity)]
    have hL3 : 0 < L ^ 3 := by positivity
    have h4 : 2 * (2 * 10 ^ 100) * 24 * L ^ 3 ≤ L ^ 4 := by
      have : 2 * (2 * 10 ^ 100) * 24 ≤ L := le_trans (by norm_num) hL
      nlinarith
    nlinarith
  linarith

/-- On `InRange N`, `1 ≤ ηx * H N`. -/
theorem one_le_ηx_H {N : ℕ} (hN : InRange N) : 1 ≤ ηx * H N := by
  have hL := log_ge_of_range hN.2
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : 1 ≤ Real.log N / Real.log 2 := by
    rw [one_le_div hlog2pos]; linarith [show (1 : ℝ) ≤ (10 : ℝ) ^ 200 by norm_num]
  exact le_trans h1 (log_div_log2_le_ηx_H hN)

end ExceptionalBounds

end GoldbachBelowTwo.Lower170.Wire
