import GoldbachBelowTwo.Upper170.ExcludedUpper
import GoldbachBelowTwo.Upper170.AngleSum.Final
import GoldbachBelowTwo.Distribution.Statements
import GoldbachBelowTwo.Distribution.Elementary
import GoldbachBelowTwo.Sieve.Linear.Weights
import GoldbachBelowTwo.Lower170.Wire.ExcBound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Excluded-pair upper sieve (`ExcludedSieveInputs` / `excluded_upper`, paper §3.5 & `upper.tex`)

Connects the excluded-semiprime count `B b170 N` to:
* **Ordered upper sieve combinatorics** (`OrderedUpperTree`, `paper/upper.tex` lines 79–85):
  for any prefix-closed descending prime tree whose first rejections occur only at odd rank
  (subsuming both Rosser–Iwaniec `DPlus` and Chan's 8-layer ordered upper sieve), we prove the
  exact first-rejection identity on `Finset ℕ`:
  `∑_{T ⊆ R, Φ T} (-1)^{|T|} = [R = ∅] + #{S ⊆ R \ {min R} : Φ S ∧ ¬ Φ (insert (min R) S)}`,
  yielding `coprimeInd Q P' n ≤ divSumOn Ds (riLam Q P' Φ) n` and `0 ≤ divSumOn Ds (riLam Q P' Φ) n`
  with `|riLam Q P' Φ d| ≤ 1`.
* **Angle error bound** (`eAng170_le`): `eAng170 ≤ 1 / 10 ^ 100` (from `AngleSum/Final.lean`).
* **Small-`r` and diagonal cutoff** (`B_le_strictLarge_add_exc`, zero premises):
  splitting `excludedPairs b170 N` at `r < q` and `N^{39/100} < r` (`strictLargeExcludedPairs`)
  costs at most `10⁻¹⁰⁰ · H_N`.
* **Small complements** (`upper_of_orderedUpperTree`, `sum_smallCompCorr_le`, zero premises):
  complements `N - rq < N^{1/5}` or dividing `N` are injective by unique prime factorization
  (`sub_mul_injOn_excludedPairs`) and sum to at most `10⁻¹⁰⁰ · H_N`.
* **Coprime-to-unrestricted density replacement** (`mainDensity_le_unrestricted_add`, zero
  premises, `paper/upper.tex` lines 153–159): via `Distribution.Elementary.sum_inv_totient_not_coprime_le`,
  replacing `1_{(rq,d)=1}` by `1` on `strictLargeExcludedPairs` costs at most `10⁻¹⁰⁰ · (C_N / log N)`.
* **Exact `TransferPPStatement deepColumn` bridge** (`familyRem_strictLarge_eq_PPChart_error`,
  `familyRem_strictLarge_le_of_transferPP`): `familyRem` on `strictLargeExcludedPairs b170 N`
  is identically equal to `PPChart.error` for the 2-prime, 3-wall region `excludedLogRegion`,
  discharging the progression remainder by `≤ N / (log N)^10 ≤ 10⁻¹⁰⁰ · H_N`.
* **Final assembly** (`excluded_upper_of_ordered_sieve`, `excludedSieveInputs_of_ordered_sieve`):
  produces `SignedFinePremises.excluded_upper_angle` (used in `signed_pointwise_pos`) from
  `DusartBounds`, `TransferPPStatement deepColumn`, and an `OrderedExcludedSieve` certificate.
-/

open Real Finset

namespace GoldbachBelowTwo.Upper170

open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
open GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.Elementary
open GoldbachBelowTwo.Lower170.Wire

/-! ### Section 1: General Ordered Upper Sieve Combinatorics (`paper/upper.tex`) -/

/-- An ordered upper sieve tree on finite sets of primes (ordered descending):
`∅` is accepted, removing the smallest element preserves acceptance (prefix-closed),
and every odd-cardinality accepted set accepts any strictly smaller element
(so first rejections occur exclusively at odd rank). -/
structure OrderedUpperTree (Φ : Finset ℕ → Prop) : Prop where
  empty_mem : Φ ∅
  prefix_closed : ∀ (S : Finset ℕ) (m : ℕ), (∀ q ∈ S, m < q) → Φ (insert m S) → Φ S
  even_ext : ∀ (S : Finset ℕ) (m : ℕ), (∀ q ∈ S, m < q) → Φ S → Odd S.card → Φ (insert m S)

/-- Exact first-rejection identity for an `OrderedUpperTree` on any nonempty `R : Finset ℕ`:
`∑_{T ⊆ R, Φ T} (-1)^{|T|} = #{S ⊆ R \ {min R} : Φ S ∧ ¬ Φ (insert (min R) S)}`. -/
theorem orderedUpperTree_sum_nonempty {Φ : Finset ℕ → Prop} [DecidablePred Φ]
    (hΦ : OrderedUpperTree Φ) {R : Finset ℕ} (hR : R.Nonempty) :
    ∑ T ∈ R.powerset.filter Φ, (-1 : ℝ) ^ T.card =
      (((R.erase (R.min' hR)).powerset.filter
        (fun S => Φ S ∧ ¬ Φ (insert (R.min' hR) S))).card : ℝ) := by
  classical
  set m := R.min' hR
  set R' := R.erase m
  have hmR : m ∈ R := R.min'_mem hR
  have hmR' : m ∉ R' := Finset.notMem_erase m R
  have hR_eq : insert m R' = R := Finset.insert_erase hmR
  have hlt : ∀ S ⊆ R', ∀ q ∈ S, m < q := by
    intro S hS q hq
    have hqR' := hS hq
    have hne : q ≠ m := (Finset.mem_erase.1 hqR').1
    have hle : m ≤ q := R.min'_le q (Finset.mem_erase.1 hqR').2
    omega
  have hsplit : ∑ T ∈ R.powerset.filter Φ, (-1 : ℝ) ^ T.card
      = (∑ S ∈ R'.powerset, if Φ S then (-1 : ℝ) ^ S.card else 0)
        + ∑ S ∈ R'.powerset, if Φ (insert m S) then (-1 : ℝ) ^ (S.card + 1) else 0 := by
    rw [Finset.sum_filter, ← hR_eq, Finset.powerset_insert, Finset.sum_union]
    · congr 1
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun S hS => ?_
        have hmS : m ∉ S := fun h => hmR' (Finset.mem_powerset.1 hS h)
        rw [Finset.card_insert_of_notMem hmS]
      · intro S₁ hS₁ S₂ hS₂ heq
        have hm₁ : m ∉ S₁ := fun h => hmR' (Finset.mem_powerset.1 hS₁ h)
        have hm₂ : m ∉ S₂ := fun h => hmR' (Finset.mem_powerset.1 hS₂ h)
        have := congrArg (fun t => t.erase m) heq
        simpa [Finset.erase_insert hm₁, Finset.erase_insert hm₂] using this
    · rw [Finset.disjoint_left]
      intro T hT hTim
      rw [Finset.mem_image] at hTim
      obtain ⟨S, _, rfl⟩ := hTim
      exact hmR' (Finset.mem_powerset.1 hT (Finset.mem_insert_self m S))
  rw [hsplit, ← Finset.sum_add_distrib, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSR' : S ⊆ R' := Finset.mem_powerset.1 hS
  have hSlt : ∀ q ∈ S, m < q := hlt S hSR'
  by_cases h1 : Φ S
  · by_cases h2 : Φ (insert m S)
    · simp only [h1, h2, not_true_eq_false, and_false, ite_true, ite_false, Nat.cast_zero,
        pow_succ]
      ring
    · have heven : Even S.card := by
        rcases Nat.even_or_odd S.card with he | ho
        · exact he
        · exact absurd (hΦ.even_ext S m hSlt h1 ho) h2
      simp only [h1, h2, not_false_eq_true, and_self, ite_true, ite_false, add_zero, Nat.cast_one]
      exact Even.neg_one_pow heven
  · have h2 : ¬ Φ (insert m S) := fun h => h1 (hΦ.prefix_closed S m hSlt h)
    simp [h1, h2]

/-- Pointwise upper sieve inequality for an `OrderedUpperTree`:
`[R = ∅] ≤ ∑_{T ⊆ R, Φ T} (-1)^{|T|}` for every finite set `R`. -/
theorem orderedUpperTree_sum_ge_ind {Φ : Finset ℕ → Prop} [DecidablePred Φ]
    (hΦ : OrderedUpperTree Φ) (R : Finset ℕ) :
    (if R = ∅ then (1 : ℝ) else 0) ≤ ∑ T ∈ R.powerset.filter Φ, (-1 : ℝ) ^ T.card := by
  rcases R.eq_empty_or_nonempty with rfl | hR
  · simp [Finset.sum_filter, hΦ.empty_mem]
  · rw [ite_eq_right hR.ne_empty, orderedUpperTree_sum_nonempty hΦ hR]
    exact Nat.cast_nonneg _

/-- Nonnegativity of the ordered upper sieve sum on every `R`. -/
theorem orderedUpperTree_sum_nonneg {Φ : Finset ℕ → Prop} [DecidablePred Φ]
    (hΦ : OrderedUpperTree Φ) (R : Finset ℕ) :
    0 ≤ ∑ T ∈ R.powerset.filter Φ, (-1 : ℝ) ^ T.card := by
  refine le_trans ?_ (orderedUpperTree_sum_ge_ind hΦ R)
  split_ifs <;> norm_num

/-- `divSumOn Ds lam n = ∑_{d ∣ n} lam d` when `Ds` contains all nonzero divisors of `lam`
that divide `n`. -/
theorem divSumOn_eq_sum_divisors {Ds : Finset ℕ} {lam : ℕ → ℝ} {n : ℕ} (hn : n ≠ 0)
    (hsupp : ∀ d, lam d ≠ 0 → d ∈ Ds) :
    divSumOn Ds lam n = ∑ d ∈ n.divisors, lam d := by
  classical
  unfold divSumOn
  rw [← Finset.sum_filter]
  refine Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    have hd' := Finset.mem_filter.1 hd
    exact Nat.mem_divisors.2 ⟨hd'.2, hn⟩
  · intro d hd
    rw [Finset.mem_sdiff, Nat.mem_divisors] at hd
    by_contra hne
    exact hd.2 (Finset.mem_filter.2 ⟨hsupp d hne, hd.1.1⟩)

/-- **Upper sieve inequality for presieved ordered upper weights `riLam Q P' Φ`**. -/
theorem orderedLam_upper_pointwise {Q P' Ds : Finset ℕ} {Φ : Finset ℕ → Prop} [DecidablePred Φ]
    (h : PrimeSplit Q P') (hΦ : OrderedUpperTree Φ)
    (hsupp : ∀ d, riLam Q P' Φ d ≠ 0 → d ∈ Ds) {n : ℕ} (hn : n ≠ 0) :
    coprimeInd Q P' n ≤ divSumOn Ds (riLam Q P' Φ) n := by
  rw [divSumOn_eq_sum_divisors hn hsupp, riLam_divSum h hn, sum_powerset_neg_one_real]
  unfold coprimeInd
  by_cases hQR : Q ∩ n.primeFactors = ∅
  · rw [ite_eq_left hQR, one_mul]
    have hEq : (Q ∪ P') ∩ n.primeFactors = P' ∩ n.primeFactors := by
      rw [Finset.union_inter_distrib_right, hQR, Finset.empty_union]
    rw [hEq]
    exact orderedUpperTree_sum_ge_ind hΦ (P' ∩ n.primeFactors)
  · rw [ite_eq_right hQR, zero_mul]
    have hne : (Q ∪ P') ∩ n.primeFactors ≠ ∅ := by
      intro h0; apply hQR
      apply Finset.subset_empty.1
      rw [← h0]
      exact Finset.inter_subset_inter_right Finset.subset_union_left
    rw [ite_eq_right hne]

/-- **Nonnegativity of `divSumOn Ds (riLam Q P' Φ) n`** for every `n ≠ 0`
(`paper/upper.tex`: "In particular the divisor sum is nonnegative"). -/
theorem orderedLam_divSum_nonneg {Q P' Ds : Finset ℕ} {Φ : Finset ℕ → Prop} [DecidablePred Φ]
    (h : PrimeSplit Q P') (hΦ : OrderedUpperTree Φ)
    (hsupp : ∀ d, riLam Q P' Φ d ≠ 0 → d ∈ Ds) {n : ℕ} (hn : n ≠ 0) :
    0 ≤ divSumOn Ds (riLam Q P' Φ) n := by
  refine le_trans ?_ (orderedLam_upper_pointwise h hΦ hsupp hn)
  unfold coprimeInd; split_ifs <;> norm_num

/-! ### Section 2: Explicit numeric bound on `eAng170` (`AngleSum/Final.lean`) -/

theorem eAng170_nonneg : 0 ≤ eAng170 := by
  unfold eAng170 angleES angleEL angleE1 angleEps abEps
  have hL0 : 0 < angleL0 := by have := angleL0_ge; linarith
  have hk : 0 < angleKappa := angleKappa_pos
  have hL1 : 0 < angleL1 := angleL1_pos
  positivity

/-- Symbolic core of `eAng170_le` (keeps large powers of 10 opaque to `linarith`). -/
private theorem eAng170_le_aux {M K : ℝ} (hM : 100 ≤ M) (hK : 0 < K) (h25K : 25 * K ≤ M)
    (hL0_10 : 10 * M ≤ angleL0) (hL0_15 : (10 : ℝ) ^ 15 * M ≤ angleL0)
    (hk_le : angleKappa ≤ 1 / M) (hden_ge : 12 * M ≤ angleKappa ^ 3 * angleL0 ^ 2) :
    eAng170 ≤ 1 / K := by
  have hM_pos : 0 < M := by linarith only [hM]
  have hL0_pos : 0 < angleL0 := by linarith only [hM_pos, hL0_10]
  have hL1_ge : M ≤ angleL1 := by
    unfold angleL1
    have hth : (2 / 5 : ℝ) ≤ thetaC := thetaC_ge
    have h2 : (2 / 5 : ℝ) * (10 * M) ≤ thetaC * angleL0 :=
      mul_le_mul hth hL0_10 (by linarith only [hM_pos]) (by linarith only [hth])
    linarith only [h2, hM_pos]
  have hL1_pos : 0 < angleL1 := angleL1_pos
  have hL1_ge1 : (1 : ℝ) ≤ angleL1 := by linarith only [hM, hL1_ge]
  have hES : angleES 88790 ≤ 1 / M := by
    unfold angleES
    have hnum : ((88790 : ℝ) + 1) * (88790 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 15 := by norm_num
    rw [div_le_div_iff₀ hL0_pos hM_pos, one_mul]
    push_cast
    nlinarith only [hnum, hL0_15, hM_pos]
  have hE1 : angleE1 ≤ 1 / M := by
    unfold angleE1
    rw [div_le_div_iff₀ (by linarith only [hM_pos, hden_ge]) hM_pos, one_mul]
    exact hden_ge
  have hab : abEps angleL1 ≤ 4 / M := by
    unfold abEps
    have hsq : angleL1 ≤ angleL1 ^ 2 := by nlinarith only [hL1_ge1]
    have h1 : 1 / angleL1 ≤ 1 / M := one_div_le_one_div_of_le hM_pos hL1_ge
    have h2 : 2.53816 / angleL1 ^ 2 ≤ 3 / M := by
      have ha : 2.53816 / angleL1 ^ 2 ≤ 2.53816 / angleL1 :=
        div_le_div_of_nonneg_left (by norm_num) hL1_pos hsq
      have hb : 2.53816 / angleL1 ≤ 3 / M := by
        rw [div_le_div_iff₀ hL1_pos hM_pos]
        nlinarith only [hL1_ge, hM_pos]
      linarith only [ha, hb]
    have h13 : 1 / M + 3 / M = 4 / M := by ring
    linarith only [h1, h2, h13]
  have hab0 : 0 ≤ abEps angleL1 := by unfold abEps; positivity
  have hEps_eq : angleEps = abEps angleL1 := rfl
  have hinv_le1 : 1 / M ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hM
  have hbracket : 1 + 3 * angleKappa + 3 * abEps angleL1 ≤ 2 := by
    have h4 : 4 / M = 4 * (1 / M) := by ring
    linarith only [hk_le, hab, h4, hinv_le1]
  have hprod : angleEps * (1 + 3 * angleKappa + 3 * abEps angleL1) ≤ 8 / M := by
    rw [hEps_eq]
    have h1 : abEps angleL1 * (1 + 3 * angleKappa + 3 * abEps angleL1) ≤ abEps angleL1 * 2 :=
      mul_le_mul_of_nonneg_left hbracket hab0
    have h8 : 4 / M * 2 = 8 / M := by ring
    linarith only [h1, hab, h8]
  have hsum : eAng170 ≤ 25 / M := by
    unfold eAng170 angleEL
    have h4 : 4 / M = 4 * (1 / M) := by ring
    have h8 : 8 / M = 8 * (1 / M) := by ring
    have h25 : 25 / M = 25 * (1 / M) := by ring
    linarith only [hES, hE1, hk_le, hab, hprod, h4, h8, h25]
  refine le_trans hsum ?_
  rw [div_le_div_iff₀ hM_pos hK, one_mul]
  exact h25K

private theorem angle_den_eq : angleKappa ^ 3 * angleL0 ^ 2 = (10 : ℝ) ^ 19000 := by
  rw [angleKappa_def, angleL0_def, one_div, inv_pow, ← pow_mul, ← pow_mul,
    inv_mul_eq_div, div_eq_iff (by positivity : ((10 : ℝ) ^ (3000 * 3)) ≠ 0), ← pow_add]

/-- Concrete upper bound `eAng170 ≤ 1 / 10 ^ 100` (avoiding unfolding `10 ^ 14000`). -/
theorem eAng170_le : eAng170 ≤ 1 / 10 ^ 100 := by
  refine eAng170_le_aux (M := (10 : ℝ) ^ 1000) (K := (10 : ℝ) ^ 100) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact le_trans (by norm_num : (100 : ℝ) ≤ (10 : ℝ) ^ 2)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  · positivity
  · exact (mul_le_mul_of_nonneg_right (by norm_num : (25 : ℝ) ≤ (10 : ℝ) ^ 2)
      (by positivity)).trans (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega))
  · rw [angleL0_def, mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · rw [angleL0_def, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · rw [angleKappa_def]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  · rw [angle_den_eq]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (12 : ℝ) ≤ (10 : ℝ) ^ 2)
      (by positivity)).trans (by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega))

/-! ### Section 3: Strict large excluded pairs & zero-premise exceptional bounds -/

open Classical in
/-- Strictly ordered large excluded prime pairs: `N^{39/100} < r < q`, `q^b < r`, `rq < N`. -/
noncomputable def strictLargeExcludedPairs (b : ℝ) (N : ℕ) : Finset (ℕ × ℕ) :=
  (excludedPairs b N).filter fun x => x.1 < x.2 ∧ (N : ℝ) ^ (39 / 100 : ℝ) < (x.1 : ℝ)

theorem strictLargeExcludedPairs_subset (b : ℝ) (N : ℕ) :
    strictLargeExcludedPairs b N ⊆ excludedPairs b N :=
  Finset.filter_subset _ _

/-- Utility: `(10 : ℝ) ^ 100 * (c * L ^ 2) ≤ (N : ℝ) ^ α` for `L ≥ 10 ^ 200`, `α ≥ 1/20`, `c ≤ 10^10`. -/
private theorem const_mul_log_sq_le_rpow {N : ℕ} (hN : E 7 14000 ≤ N) {α c : ℝ}
    (hα : (1 / 20 : ℝ) ≤ α) (hc : c ≤ (10 : ℝ) ^ 10) :
    c * (10 : ℝ) ^ 100 * Real.log N ^ 2 ≤ (N : ℝ) ^ α := by
  have hN0 : 0 < N := N_pos_of_E hN
  have hL := log_ge_of_range hN
  clear hN
  set L := Real.log N with hLdef
  have hL0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have h1 : (L / 20) ^ 3 / 6 ≤ Real.exp (L / 20) := cube_div_six_le_exp (by positivity)
  have h2 : Real.exp (L / 20) ≤ (N : ℝ) ^ α := by
    rw [Real.rpow_def_of_pos hNr]
    apply Real.exp_le_exp.2
    rw [← hLdef]
    nlinarith only [hα, hL0]
  have hcoeff : c * (10 : ℝ) ^ 100 * 48000 ≤ L := by
    have hKnn : (0 : ℝ) ≤ (10 : ℝ) ^ 100 := pow_nonneg (by norm_num) 100
    have h48 : (48000 : ℝ) ≤ (10 : ℝ) ^ 5 := by norm_num
    have hpow : (10 : ℝ) ^ 10 * (10 : ℝ) ^ 100 * (10 : ℝ) ^ 5 ≤ (10 : ℝ) ^ 200 := by
      rw [← pow_add, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    have hstep1 : c * (10 : ℝ) ^ 100 * 48000 ≤ (10 : ℝ) ^ 10 * (10 : ℝ) ^ 100 * 48000 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hKnn) (by norm_num)
    have hstep2 : (10 : ℝ) ^ 10 * (10 : ℝ) ^ 100 * 48000 ≤ (10 : ℝ) ^ 10 * (10 : ℝ) ^ 100 * (10 : ℝ) ^ 5 :=
      mul_le_mul_of_nonneg_left h48 (mul_nonneg (pow_nonneg (by norm_num) 10) hKnn)
    exact le_trans (le_trans (le_trans hstep1 hstep2) hpow) hL
  have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
  have h3 : c * (10 : ℝ) ^ 100 * L ^ 2 ≤ L ^ 3 / 48000 := by
    have hmul := mul_le_mul_of_nonneg_right hcoeff hL2
    have hdiv : c * (10 : ℝ) ^ 100 * 48000 * L ^ 2 / 48000 ≤ L * L ^ 2 / 48000 :=
      div_le_div_of_nonneg_right hmul (by norm_num)
    have hl : c * (10 : ℝ) ^ 100 * 48000 * L ^ 2 / 48000 = c * (10 : ℝ) ^ 100 * L ^ 2 := by ring
    have hr : L * L ^ 2 / 48000 = L ^ 3 / 48000 := by ring
    linarith only [hdiv, hl, hr]
  have heq : (L / 20) ^ 3 / 6 = L ^ 3 / 48000 := by ring
  linarith only [h1, h2, h3, heq]

/-- **Splitting out `r = q` and `r ≤ N^{39/100}` from `excludedPairs b170 N`** costs at most
`10⁻¹⁰⁰ · H_N` (zero external premises). -/
theorem B_le_strictLarge_add_exc {N : ℕ} (hN : E 7 14000 ≤ N) :
    (B b170 N : ℝ) ≤
      (∑ x ∈ strictLargeExcludedPairs b170 N, if (N - x.1 * x.2).Prime then (1 : ℝ) else 0)
        + (1 / 10 ^ 100 : ℝ) * H N := by
  classical
  have hN0 : 0 < N := N_pos_of_E hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hL := log_ge_of_range hN
  have hL0 : 0 < Real.log N := lt_of_lt_of_le (by positivity) hL
  have hB := B_le_pairs b170 N
  set P : ℕ × ℕ → Prop := fun x => x.1 < x.2 ∧ (N : ℝ) ^ (39 / 100 : ℝ) < (x.1 : ℝ)
  have hsplit : ∑ x ∈ excludedPairs b170 N, (if (N - x.1 * x.2).Prime then (1 : ℝ) else 0)
      = (∑ x ∈ strictLargeExcludedPairs b170 N, if (N - x.1 * x.2).Prime then (1 : ℝ) else 0)
        + ∑ x ∈ (excludedPairs b170 N).filter (fun x => ¬ P x),
            if (N - x.1 * x.2).Prime then (1 : ℝ) else 0 := by
    unfold strictLargeExcludedPairs
    exact (Finset.sum_filter_add_sum_filter_not (excludedPairs b170 N) P _).symm
  -- Bound the exceptional set by diagonal (`r = q`) + small (`r ≤ N^{39/100}`)
  set diagSet := (excludedPairs b170 N).filter (fun x => x.1 = x.2)
  set smallSet := (excludedPairs b170 N).filter (fun x => (x.1 : ℝ) ≤ (N : ℝ) ^ (39 / 100 : ℝ))
  have hex_sub : (excludedPairs b170 N).filter (fun x => ¬ P x) ⊆ diagSet ∪ smallSet := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_union, diagSet, smallSet, P] at hx ⊢
    have hle : x.1 ≤ x.2 := by
      simp only [excludedPairs, Finset.mem_filter] at hx
      exact hx.1.2.2.2.1
    by_cases hlt : x.1 < x.2
    · right
      refine ⟨hx.1, ?_⟩
      by_contra hgt
      push Not at hgt
      exact hx.2 ⟨hlt, hgt⟩
    · left
      exact ⟨hx.1, by omega⟩
  have hex_sum : (∑ x ∈ (excludedPairs b170 N).filter (fun x => ¬ P x),
      if (N - x.1 * x.2).Prime then (1 : ℝ) else 0) ≤ (diagSet.card : ℝ) + (smallSet.card : ℝ) := by
    have h1 : (∑ x ∈ (excludedPairs b170 N).filter (fun x => ¬ P x),
        if (N - x.1 * x.2).Prime then (1 : ℝ) else 0)
        ≤ (((excludedPairs b170 N).filter (fun x => ¬ P x)).card : ℝ) := by
      calc _ ≤ ∑ _ ∈ (excludedPairs b170 N).filter (fun x => ¬ P x), (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => by split_ifs <;> norm_num
        _ = _ := by simp
    have h2 : ((excludedPairs b170 N).filter (fun x => ¬ P x)).card ≤ diagSet.card + smallSet.card :=
      (Finset.card_le_card hex_sub).trans (Finset.card_union_le _ _)
    exact h1.trans (by exact_mod_cast h2)
  -- Bound `diagSet.card ≤ N^{1/2} + 1`
  have hdiag : (diagSet.card : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) + 1 := by
    have hinj : diagSet.card ≤ (Finset.range (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ + 1)).card := by
      refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, diagSet, excludedPairs, Finset.mem_filter, Finset.mem_range] at hx ⊢
        apply Nat.lt_succ_of_le
        apply Nat.le_floor
        have hmul : ((x.1 : ℝ)) ^ 2 ≤ (N : ℝ) := by
          have : x.1 * x.1 < N := by
            have hlt := hx.1.2.2.2.2.1
            rwa [← hx.2] at hlt
          have : ((x.1 * x.1 : ℕ) : ℝ) ≤ N := by exact_mod_cast this.le
          push_cast at this; nlinarith only [this]
        have hsqrt : (x.1 : ℝ) ≤ Real.sqrt N := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg x.1)]
          exact Real.sqrt_le_sqrt hmul
        rwa [Real.sqrt_eq_rpow] at hsqrt
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, diagSet, Finset.mem_filter] at hx hy
        exact Prod.ext hxy (by rw [← hx.2, ← hy.2]; exact hxy)
    rw [Finset.card_range] at hinj
    have hcast : (diagSet.card : ℝ) ≤ (⌊(N : ℝ) ^ (1 / 2 : ℝ)⌋₊ : ℝ) + 1 := by exact_mod_cast hinj
    have hfl := Nat.floor_le (Real.rpow_nonneg hNr.le (1 / 2 : ℝ))
    linarith only [hcast, hfl]
  -- Bound `smallSet.card ≤ (N^{39/100} + 1) * (N^{56/100} + 1) ≤ 4 * N^{95/100}`
  have hsmall : (smallSet.card : ℝ) ≤ 4 * (N : ℝ) ^ (95 / 100 : ℝ) := by
    have hsub : smallSet ⊆
        Finset.range (⌊(N : ℝ) ^ (39 / 100 : ℝ)⌋₊ + 1) ×ˢ
        Finset.range (⌊(N : ℝ) ^ (56 / 100 : ℝ)⌋₊ + 1) := by
      intro x hx
      simp only [smallSet, excludedPairs, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range] at hx ⊢
      refine ⟨Nat.lt_succ_of_le (Nat.le_floor hx.2), Nat.lt_succ_of_le (Nat.le_floor ?_)⟩
      have hbpos : (0 : ℝ) < b170 := by unfold b170; norm_num
      have hq1 : (1 : ℝ) ≤ x.2 := by exact_mod_cast hx.1.2.2.1.one_le
      have hqb : (x.2 : ℝ) ^ b170 ≤ (N : ℝ) ^ (39 / 100 : ℝ) :=
        le_trans hx.1.2.2.2.2.2.le hx.2
      have hq_le : (x.2 : ℝ) ≤ ((N : ℝ) ^ (39 / 100 : ℝ)) ^ b170⁻¹ := by
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hqb
          (inv_nonneg.2 hbpos.le)
        rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hbpos.ne', Real.rpow_one] at hpow
      rw [← Real.rpow_mul hNr.le] at hq_le
      have hexp : (39 / 100 : ℝ) * b170⁻¹ ≤ 56 / 100 := by unfold b170; norm_num
      exact le_trans hq_le (Real.rpow_le_rpow_of_exponent_le hN1 hexp)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_product, Finset.card_range, Finset.card_range] at hcard
    have hcast : (smallSet.card : ℝ) ≤
        ((⌊(N : ℝ) ^ (39 / 100 : ℝ)⌋₊ : ℝ) + 1) * ((⌊(N : ℝ) ^ (56 / 100 : ℝ)⌋₊ : ℝ) + 1) := by
      exact_mod_cast hcard
    have ha1 : (1 : ℝ) ≤ (N : ℝ) ^ (39 / 100 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have hb1 : (1 : ℝ) ≤ (N : ℝ) ^ (56 / 100 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have hfa := Nat.floor_le (by linarith only [ha1] : 0 ≤ (N : ℝ) ^ (39 / 100 : ℝ))
    have hfb := Nat.floor_le (by linarith only [hb1] : 0 ≤ (N : ℝ) ^ (56 / 100 : ℝ))
    have hmul : ((⌊(N : ℝ) ^ (39 / 100 : ℝ)⌋₊ : ℝ) + 1) * ((⌊(N : ℝ) ^ (56 / 100 : ℝ)⌋₊ : ℝ) + 1)
        ≤ (2 * (N : ℝ) ^ (39 / 100 : ℝ)) * (2 * (N : ℝ) ^ (56 / 100 : ℝ)) :=
      mul_le_mul (by linarith only [hfa, ha1]) (by linarith only [hfb, hb1]) (by positivity)
        (by positivity)
    have hadd : (2 * (N : ℝ) ^ (39 / 100 : ℝ)) * (2 * (N : ℝ) ^ (56 / 100 : ℝ))
        = 4 * (N : ℝ) ^ (95 / 100 : ℝ) := by
      have : (N : ℝ) ^ (39 / 100 : ℝ) * (N : ℝ) ^ (56 / 100 : ℝ) = (N : ℝ) ^ (95 / 100 : ℝ) := by
        rw [← Real.rpow_add hNr]; norm_num
      linarith only [this]
    linarith only [hcast, hmul, hadd]
  -- Total exceptional count `≤ 6 * N^{95/100} ≤ 10⁻¹⁰⁰ * H N`
  have htot : (diagSet.card : ℝ) + (smallSet.card : ℝ) ≤ 6 * (N : ℝ) ^ (95 / 100 : ℝ) := by
    have h50 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (95 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    have h95 : (1 : ℝ) ≤ (N : ℝ) ^ (95 / 100 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    linarith only [hdiag, hsmall, h50, h95]
  have hvsH : 6 * (N : ℝ) ^ (95 / 100 : ℝ) ≤ (1 / 10 ^ 100 : ℝ) * H N := by
    have hkey := const_mul_log_sq_le_rpow hN (α := 5 / 100) (c := 12) (by norm_num) (by norm_num)
    have hH := H_ge N
    have hNsplit : (N : ℝ) ^ (95 / 100 : ℝ) * (N : ℝ) ^ (5 / 100 : ℝ) = (N : ℝ) := by
      rw [← Real.rpow_add hNr]; norm_num
    have h95pos : 0 ≤ (N : ℝ) ^ (95 / 100 : ℝ) := Real.rpow_nonneg hNr.le _
    have hstep : 6 * (N : ℝ) ^ (95 / 100 : ℝ) ≤ (1 / 10 ^ 100 : ℝ) * ((N : ℝ) / (2 * Real.log N ^ 2)) := by
      rw [show (1 / 10 ^ 100 : ℝ) * ((N : ℝ) / (2 * Real.log N ^ 2))
          = (N : ℝ) / (2 * 10 ^ 100 * Real.log N ^ 2) by ring,
        le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_left hkey h95pos
      have heq : 6 * (N : ℝ) ^ (95 / 100 : ℝ) * (2 * 10 ^ 100 * Real.log N ^ 2)
          = (N : ℝ) ^ (95 / 100 : ℝ) * (12 * 10 ^ 100 * Real.log N ^ 2) := by ring
      linarith only [hmul, heq, hNsplit]
    have hHmul := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 100)
    linarith only [hstep, hHmul]
  linarith only [hB, hsplit, hex_sum, htot, hvsH]

/-- **Unique prime factorization**: the map `(r, q) ↦ N - r * q` is injective on `excludedPairs b N`. -/
theorem sub_mul_injOn_excludedPairs (b : ℝ) (N : ℕ) :
    Set.InjOn (fun x : ℕ × ℕ => N - x.1 * x.2) (excludedPairs b N : Set (ℕ × ℕ)) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, excludedPairs, Finset.mem_filter] at hx hy
  obtain ⟨-, hr₁, hq₁, hle₁, hlt₁, -⟩ := hx
  obtain ⟨-, hr₂, hq₂, hle₂, hlt₂, -⟩ := hy
  dsimp only at hxy
  have hprod : x.1 * x.2 = y.1 * y.2 := by omega
  have hdvd : x.1 ∣ y.1 * y.2 := by rw [← hprod]; exact dvd_mul_right x.1 x.2
  rcases hr₁.dvd_mul.1 hdvd with h1 | h1
  · have hreq : x.1 = y.1 := (Nat.prime_dvd_prime_iff_eq hr₁ hr₂).1 h1
    have hqeq : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hr₁.pos (by rw [hprod, hreq])
    exact Prod.ext hreq hqeq
  · have hreq : x.1 = y.2 := (Nat.prime_dvd_prime_iff_eq hr₁ hq₂).1 h1
    have hqeq : x.2 = y.1 := Nat.eq_of_mul_eq_mul_left hr₁.pos (by rw [hprod, hreq, mul_comm])
    exact Prod.ext (by omega) (by omega)

open Classical in
/-- Small-complement correction `s x` (`N - r*q < N^{1/5}` or `N - r*q ∣ N`, `paper/upper.tex`
line 75: "Complements at most `N^{.2}` contribute at most `N^{.2}`"). -/
noncomputable def smallCompCorr (N : ℕ) (x : ℕ × ℕ) : ℝ :=
  if (N - x.1 * x.2).Prime ∧
      (((N - x.1 * x.2 : ℕ) : ℝ) < (N : ℝ) ^ (1 / 5 : ℝ) ∨ (N - x.1 * x.2) ∣ N)
  then 1 else 0

/-- Unconditional bound `∑_{x ∈ excludedPairs b N} smallCompCorr N x ≤ 10⁻¹⁰⁰ · H_N`. -/
theorem sum_smallCompCorr_le (b : ℝ) {N : ℕ} (hN : E 7 14000 ≤ N) :
    ∑ x ∈ excludedPairs b N, smallCompCorr N x ≤ (1 / 10 ^ 100 : ℝ) * H N := by
  classical
  have hN0 : 0 < N := N_pos_of_E hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hL := log_ge_of_range hN
  have hL0 : 0 < Real.log N := lt_of_lt_of_le (by positivity) hL
  set A := (excludedPairs b N).filter fun x =>
    (N - x.1 * x.2).Prime ∧
      (((N - x.1 * x.2 : ℕ) : ℝ) < (N : ℝ) ^ (1 / 5 : ℝ) ∨ (N - x.1 * x.2) ∣ N)
  have hsum_eq : ∑ x ∈ excludedPairs b N, smallCompCorr N x = (A.card : ℝ) := by
    unfold smallCompCorr; rw [← Finset.sum_filter]; simp [A]
  rw [hsum_eq]
  set B₁ := Finset.range (⌊(N : ℝ) ^ (1 / 5 : ℝ)⌋₊ + 1)
  set B₂ := (Finset.range N).filter (fun p => p.Prime ∧ p ∣ N)
  have hcard : A.card ≤ (B₁ ∪ B₂).card := by
    refine Finset.card_le_card_of_injOn (fun x => N - x.1 * x.2) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, A, Finset.mem_filter, Finset.mem_union, B₁, B₂,
        Finset.mem_range] at hx ⊢
      obtain ⟨hxE, hpP, hlt | hdvd⟩ := hx
      · left
        exact Nat.lt_succ_of_le (Nat.le_floor hlt.le)
      · right
        have hpos : 0 < x.1 * x.2 := by
          simp only [excludedPairs, Finset.mem_filter] at hxE
          exact mul_pos hxE.2.1.pos hxE.2.2.1.pos
        exact ⟨by omega, hpP, hdvd⟩
    · intro x hx y hy hxy
      exact sub_mul_injOn_excludedPairs b N (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hy).1 hxy
  have hB₁ : (B₁.card : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) + 1 := by
    rw [Finset.card_range]
    have hfl := Nat.floor_le (Real.rpow_nonneg hNr.le (1 / 5 : ℝ))
    push_cast; linarith only [hfl]
  have hB₂ : (B₂.card : ℝ) ≤ 2 * Real.log N := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hsd : (∏ ℓ ∈ B₂, ℓ) ∣ N := by
      refine (Finset.prod_dvd_prod_of_subset B₂ N.primeFactors id ?_).trans
        (Nat.prod_primeFactors_dvd N)
      intro p hp
      have hp' := Finset.mem_filter.1 hp
      exact Nat.mem_primeFactors.2 ⟨hp'.2.1, hp'.2.2, hN0.ne'⟩
    have hmul := card_mul_le_log hN0.ne' hsd
      (fun ℓ hℓ => Real.log_le_log (by norm_num : (0 : ℝ) < 2)
        (by exact_mod_cast (Finset.mem_filter.1 hℓ).2.1.two_le))
      (fun ℓ hℓ => (Finset.mem_filter.1 hℓ).2.1.pos)
    have hnn : (0 : ℝ) ≤ B₂.card := Nat.cast_nonneg _
    nlinarith only [hmul, hlog2, hnn]
  have htot : (A.card : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) + 1 + 2 * Real.log N := by
    have h1 : (A.card : ℝ) ≤ (B₁.card : ℝ) + (B₂.card : ℝ) := by
      exact_mod_cast hcard.trans (Finset.card_union_le B₁ B₂)
    linarith only [h1, hB₁, hB₂]
  have hL_le : Real.log N ≤ (N : ℝ) ^ (1 / 5 : ℝ) := by
    have h1 := cube_div_six_le_exp (x := Real.log N / 5) (by positivity)
    have h2 : Real.exp (Real.log N / 5) = (N : ℝ) ^ (1 / 5 : ℝ) := by
      rw [Real.rpow_def_of_pos hNr]; ring_nf
    have hL750 : (750 : ℝ) ≤ Real.log N :=
      le_trans (le_trans (by norm_num : (750 : ℝ) ≤ (10 : ℝ) ^ 3)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 3 ≤ 200))) hL
    have h3 : Real.log N ≤ (Real.log N / 5) ^ 3 / 6 := by
      have hsq : 750 ≤ Real.log N ^ 2 := by nlinarith only [hL750]
      nlinarith only [hsq, hL0]
    linarith only [h1, h2, h3]
  have h15 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 5 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hA4 : (A.card : ℝ) ≤ 4 * (N : ℝ) ^ (1 / 5 : ℝ) := by linarith only [htot, hL_le, h15]
  have hkey := const_mul_log_sq_le_rpow hN (α := 4 / 5) (c := 8) (by norm_num) (by norm_num)
  have hH := H_ge N
  have hNsplit : (N : ℝ) ^ (1 / 5 : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) = (N : ℝ) := by
    rw [← Real.rpow_add hNr]; norm_num
  have hstep : 4 * (N : ℝ) ^ (1 / 5 : ℝ) ≤ (1 / 10 ^ 100 : ℝ) * ((N : ℝ) / (2 * Real.log N ^ 2)) := by
    rw [show (1 / 10 ^ 100 : ℝ) * ((N : ℝ) / (2 * Real.log N ^ 2))
        = (N : ℝ) / (2 * 10 ^ 100 * Real.log N ^ 2) by ring,
      le_div_iff₀ (by positivity)]
    have hpos : 0 ≤ (N : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_nonneg hNr.le _
    have hmul := mul_le_mul_of_nonneg_left hkey hpos
    have heq : 4 * (N : ℝ) ^ (1 / 5 : ℝ) * (2 * 10 ^ 100 * Real.log N ^ 2)
        = (N : ℝ) ^ (1 / 5 : ℝ) * (8 * 10 ^ 100 * Real.log N ^ 2) := by ring
    linarith only [hmul, heq, hNsplit]
  have hHmul := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 100)
  linarith only [hA4, hstep, hHmul]

/-- The small-complement correction on `strictLargeExcludedPairs b170 N` is at most `10⁻¹⁰⁰ · H_N`. -/
theorem sum_smallCompCorr_strictLarge_le {N : ℕ} (hN : E 7 14000 ≤ N) :
    ∑ x ∈ strictLargeExcludedPairs b170 N, smallCompCorr N x ≤ (1 / 10 ^ 100 : ℝ) * H N := by
  refine le_trans ?_ (sum_smallCompCorr_le b170 hN)
  refine Finset.sum_le_sum_of_subset_of_nonneg (strictLargeExcludedPairs_subset b170 N) fun x _ _ => ?_
  unfold smallCompCorr; split_ifs <;> norm_num

/-- **Pointwise `upper` bound from any `OrderedUpperTree` sifting primes `< N^{1/5}` coprime to `N`**:
for every `x ∈ excludedPairs b N`, `1_{N - x.1*x.2 prime} ≤ divSumOn Ds (riLam Q P' Φ) (N - x.1*x.2) + smallCompCorr N x`. -/
theorem upper_of_orderedUpperTree {b : ℝ} {N : ℕ} {Q P' Ds : Finset ℕ}
    {Φ : Finset ℕ → Prop} [DecidablePred Φ]
    (hsplit : PrimeSplit Q P') (hΦ : OrderedUpperTree Φ)
    (hQP : Q ∪ P' = shiftedPrimesBelow N ⌈(N : ℝ) ^ (1 / 5 : ℝ)⌉₊)
    (hsupp : ∀ d, riLam Q P' Φ d ≠ 0 → d ∈ Ds)
    {x : ℕ × ℕ} (hx : x ∈ excludedPairs b N) :
    (if (N - x.1 * x.2).Prime then (1 : ℝ) else 0)
      ≤ divSumOn Ds (riLam Q P' Φ) (N - x.1 * x.2) + smallCompCorr N x := by
  classical
  simp only [excludedPairs, Finset.mem_filter] at hx
  have hlt : x.1 * x.2 < N := hx.2.2.2.2.1
  set p := N - x.1 * x.2
  have hp0 : p ≠ 0 := by omega
  have hnn := orderedLam_divSum_nonneg hsplit hΦ hsupp hp0
  by_cases hpP : p.Prime
  · rw [ite_eq_left hpP]
    by_cases hsm : (p : ℝ) < (N : ℝ) ^ (1 / 5 : ℝ) ∨ p ∣ N
    · unfold smallCompCorr
      rw [ite_eq_left ⟨hpP, hsm⟩]
      linarith only [hnn]
    · push Not at hsm
      unfold smallCompCorr
      rw [ite_eq_right (fun h => by
        rcases h.2 with h1 | h2
        · exact not_lt.2 hsm.1 h1
        · exact hsm.2 h2)]
      rw [add_zero]
      have hcop : coprimeInd Q P' p = 1 := by
        unfold coprimeInd
        rw [ite_eq_left]
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        rw [Finset.mem_inter, hQP, shiftedPrimesBelow, Finset.mem_filter, Finset.mem_range,
          Nat.mem_primeFactors] at hq
        obtain ⟨⟨hqlt, hqP, hqN⟩, ⟨_, hqp, _⟩⟩ := hq
        have hEq : q = p := (Nat.prime_dvd_prime_iff_eq hqP hpP).1 hqp
        subst hEq
        have hlt_real : (p : ℝ) < (N : ℝ) ^ (1 / 5 : ℝ) := (Nat.lt_ceil).1 hqlt
        linarith only [hlt_real, hsm.1]
      rw [← hcop]
      exact orderedLam_upper_pointwise hsplit hΦ hsupp hp0
  · rw [ite_eq_right hpP]
    have hs0 : 0 ≤ smallCompCorr N x := by unfold smallCompCorr; split_ifs <;> norm_num
    linarith only [hnn, hs0]

/-! ### Section 4: Coprime-to-unrestricted density replacement (`paper/upper.tex` lines 153–159) -/

/-- Unrestricted sieve density `∑_{d ∈ Ds} λ_d / φ(d)` (without the `(m, d) = 1` factor). -/
noncomputable def unrestrictedDensity (Ds : Finset ℕ) (lam : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Ds, lam d / (Nat.totient d : ℝ)

/-- **Coprime-to-unrestricted density replacement on `strictLargeExcludedPairs b170 N`**:
for any `Ds ⊆ [1, N]` and `|λ_d| ≤ 1`,
`mainDensity Ds lam (r * q) ≤ unrestrictedDensity Ds lam + 10⁻¹⁰⁰ · (C_N / log N)`. -/
theorem mainDensity_le_unrestricted_add {N : ℕ} (hN : E 7 14000 ≤ N)
    {Ds : Finset ℕ} (hDs : ∀ d ∈ Ds, 1 ≤ d ∧ d ≤ N)
    {lam : ℕ → ℝ} (hlam : ∀ d ∈ Ds, |lam d| ≤ 1)
    {x : ℕ × ℕ} (hx : x ∈ strictLargeExcludedPairs b170 N) :
    mainDensity Ds lam (x.1 * x.2)
      ≤ unrestrictedDensity Ds lam + (1 / 10 ^ 100 : ℝ) * (CN N / Real.log N) := by
  classical
  have hN0 : 0 < N := N_pos_of_E hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hL := log_ge_of_range hN
  have hL0 : 0 < Real.log N := lt_of_lt_of_le (by positivity) hL
  simp only [strictLargeExcludedPairs, excludedPairs, Finset.mem_filter] at hx
  obtain ⟨⟨-, hrP, hqP, hle, -, -⟩, -, hrLarge⟩ := hx
  set m := x.1 * x.2
  have hm0 : m ≠ 0 := mul_ne_zero hrP.ne_zero hqP.ne_zero
  -- Difference bounded by `∑_{d ∈ Icc 1 N, ¬ d.Coprime m} 1 / φ(d)`
  have hdiff : mainDensity Ds lam m - unrestrictedDensity Ds lam
      ≤ ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Coprime m), (Nat.totient d : ℝ)⁻¹ := by
    unfold mainDensity unrestrictedDensity
    rw [← Finset.sum_sub_distrib]
    calc ∑ d ∈ Ds, (lam d * (if m.Coprime d then 1 else 0) / (Nat.totient d : ℝ)
            - lam d / (Nat.totient d : ℝ))
        ≤ ∑ d ∈ Ds, if ¬ d.Coprime m then (Nat.totient d : ℝ)⁻¹ else 0 := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hφ : (0 : ℝ) ≤ (Nat.totient d : ℝ) := Nat.cast_nonneg _
          by_cases hcop : d.Coprime m
          · rw [ite_eq_left hcop.symm, ite_eq_right (not_not.2 hcop)]; ring_nf; exact le_rfl
          · rw [ite_eq_right (fun h => hcop h.symm), ite_eq_left hcop]
            have h1 := (abs_le.1 (hlam d hd)).1
            have : -(lam d / (Nat.totient d : ℝ)) = (-lam d) * (Nat.totient d : ℝ)⁻¹ := by
              rw [div_eq_mul_inv]; ring
            rw [mul_zero, zero_div, zero_sub, this]
            exact mul_le_of_le_one_left (inv_nonneg.2 hφ) (by linarith only [h1])
      _ ≤ ∑ d ∈ Finset.Icc 1 N, if ¬ d.Coprime m then (Nat.totient d : ℝ)⁻¹ else 0 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => Finset.mem_Icc.2 (hDs d hd))
            fun d _ _ => by split_ifs <;> positivity
      _ = ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ d.Coprime m), (Nat.totient d : ℝ)⁻¹ := by
          rw [Finset.sum_filter]
  -- Apply `Elementary.sum_inv_totient_not_coprime_le` with `k = 2`, `α = 39/100`
  have hN39 : (2 : ℝ) ≤ (N : ℝ) ^ (39 / 100 : ℝ) := by
    have h1 := cube_div_six_le_exp (x := 39 / 100 * Real.log N) (by positivity)
    have h2 : Real.exp (39 / 100 * Real.log N) = (N : ℝ) ^ (39 / 100 : ℝ) := by
      rw [Real.rpow_def_of_pos hNr]; ring_nf
    have hL10 : (10 : ℝ) ≤ Real.log N :=
      le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 200) |>.trans_eq' (by norm_num)) hL
    have h39 : (39 / 10 : ℝ) ≤ 39 / 100 * Real.log N := by linarith only [hL10]
    have hsq : (39 / 10 : ℝ) ^ 2 ≤ (39 / 100 * Real.log N) ^ 2 := by nlinarith only [h39]
    have h3 : (2 : ℝ) ≤ (39 / 100 * Real.log N) ^ 3 / 6 := by nlinarith only [h39, hsq]
    linarith only [h1, h2, h3]
  have hpf_sub : m.primeFactors ⊆ {x.1, x.2} := by
    intro p hp
    obtain ⟨hpP, hpm, -⟩ := Nat.mem_primeFactors.1 hp
    rcases hpP.dvd_mul.1 hpm with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hpP hrP).1 h1; simp [this]
    · have := (Nat.prime_dvd_prime_iff_eq hpP hqP).1 h1; simp [this]
  have hpf_card : m.primeFactors.card ≤ 2 :=
    (Finset.card_le_card hpf_sub).trans (Finset.card_le_two)
  have hpf_ge : ∀ p ∈ m.primeFactors, (N : ℝ) ^ (39 / 100 : ℝ) ≤ (p : ℝ) := by
    intro p hp
    have hmem := hpf_sub hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact hrLarge.le
    · exact le_trans hrLarge.le (by exact_mod_cast hle)
  have hT1c := sum_inv_totient_not_coprime_le N m 2 hm0 (by linarith only [hN39]) hpf_ge hpf_card
  -- Compare `e * 2 * (1 + L) / (N^{39/100} - 1)` with `10⁻¹⁰⁰ * (CN N / L)`
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have h1L : 1 + Real.log N ≤ 2 * Real.log N := by
    have : (1 : ℝ) ≤ Real.log N := le_trans (one_le_pow₀ (by norm_num)) hL
    linarith only [this]
  have hnum : Real.exp 1 * (2 : ℕ) * (1 + Real.log N) ≤ 12 * Real.log N := by
    push_cast
    have h1 : Real.exp 1 * 2 ≤ 6 := by linarith only [he3]
    have h2 : 0 ≤ 1 + Real.log N := by linarith only [hL0]
    nlinarith only [h1, h2, h1L]
  have hden_ge : (N : ℝ) ^ (39 / 100 : ℝ) / 2 ≤ (N : ℝ) ^ (39 / 100 : ℝ) - 1 := by
    linarith only [hN39]
  have hden_pos : 0 < (N : ℝ) ^ (39 / 100 : ℝ) - 1 := by linarith only [hN39]
  have hfrac : Real.exp 1 * (2 : ℕ) * (1 + Real.log N) / ((N : ℝ) ^ (39 / 100 : ℝ) - 1)
      ≤ 24 * Real.log N / (N : ℝ) ^ (39 / 100 : ℝ) := by
    have h1 : Real.exp 1 * (2 : ℕ) * (1 + Real.log N) / ((N : ℝ) ^ (39 / 100 : ℝ) - 1)
        ≤ 12 * Real.log N / ((N : ℝ) ^ (39 / 100 : ℝ) - 1) :=
      div_le_div_of_nonneg_right hnum hden_pos.le
    have h2 : 12 * Real.log N / ((N : ℝ) ^ (39 / 100 : ℝ) - 1)
        ≤ 12 * Real.log N / ((N : ℝ) ^ (39 / 100 : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by linarith only [hN39]) hden_ge
    have h3 : 12 * Real.log N / ((N : ℝ) ^ (39 / 100 : ℝ) / 2)
        = 24 * Real.log N / (N : ℝ) ^ (39 / 100 : ℝ) := by ring
    linarith only [h1, h2, h3]
  have hCN : (1 / 2 : ℝ) ≤ CN N := le_trans half_le_C2 (C2_le_CN N)
  have hkey := const_mul_log_sq_le_rpow hN (α := 39 / 100) (c := 48) (by norm_num) (by norm_num)
  have hfinal : 24 * Real.log N / (N : ℝ) ^ (39 / 100 : ℝ) ≤ (1 / 10 ^ 100 : ℝ) * (CN N / Real.log N) := by
    have hstep1 : 24 * Real.log N / (N : ℝ) ^ (39 / 100 : ℝ)
        ≤ (1 / 10 ^ 100 : ℝ) * ((1 / 2 : ℝ) / Real.log N) := by
      rw [show (1 / 10 ^ 100 : ℝ) * ((1 / 2 : ℝ) / Real.log N)
          = 1 / (2 * 10 ^ 100 * Real.log N) by ring,
        div_le_div_iff₀ (by linarith only [hN39]) (by positivity), one_mul]
      have heq : 24 * Real.log N * (2 * 10 ^ 100 * Real.log N)
          = 48 * 10 ^ 100 * Real.log N ^ 2 := by ring
      linarith only [hkey, heq]
    have hstep2 : (1 / 10 ^ 100 : ℝ) * ((1 / 2 : ℝ) / Real.log N)
        ≤ (1 / 10 ^ 100 : ℝ) * (CN N / Real.log N) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hCN hL0.le) (by positivity)
    linarith only [hstep1, hstep2]
  linarith only [hdiff, hT1c, hfrac, hfinal]

/-! ### Section 5: Exact `TransferPPStatement deepColumn` bridge for `familyRem` -/

/-- The 2-prime, 3-wall logarithmic region of `strictLargeExcludedPairs b170 N`:
1. `-log r < -(39/100) log N` (`r > N^{39/100}`);
2. `log r - log q < 0` (`r < q`);
3. `-log r + b170 log q < 0` (`q^{b170} < r`). -/
noncomputable def excludedLogRegion : LogRegion 2 where
  walls := [
    (fun i => if i = 0 then (-1 : ℝ) else 0, -(39 / 100 : ℝ)),
    (fun i => if i = 0 then (1 : ℝ) else -1, 0),
    (fun i => if i = 0 then (-1 : ℝ) else b170, 0)
  ]

/-- The `PPChart` for `strictLargeExcludedPairs b170 N` with modulus atoms `atoms`. -/
noncomputable def excludedPPChart (atoms : List ModAtom) : PPChart where
  k := 2
  region := excludedLogRegion
  atoms := atoms

/-- Exact characterization of `excludedLogRegion.mem N t` on primes `t 0, t 1`. -/
theorem excludedLogRegion_mem_iff {N : ℕ} (hN : 1 < N) {t : Fin 2 → ℕ}
    (ht0 : (t 0).Prime) (ht1 : (t 1).Prime) :
    excludedLogRegion.mem N t ↔
      (N : ℝ) ^ (39 / 100 : ℝ) < (t 0 : ℝ) ∧ t 0 < t 1 ∧ (t 1 : ℝ) ^ b170 < (t 0 : ℝ) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h0pos : (0 : ℝ) < t 0 := by exact_mod_cast ht0.pos
  have h1pos : (0 : ℝ) < t 1 := by exact_mod_cast ht1.pos
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  unfold LogRegion.mem excludedLogRegion
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Fin.sum_univ_two, ↓reduceIte, h10, neg_mul, one_mul, zero_mul, add_zero]
  have h1 : -Real.log (t 0) < -(39 / 100 * Real.log N) ↔ (N : ℝ) ^ (39 / 100 : ℝ) < (t 0 : ℝ) := by
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hNr _) h0pos, Real.log_rpow hNr]
    constructor <;> intro h <;> linarith only [h]
  have h2 : Real.log (t 0) + -Real.log (t 1) < 0 ↔ t 0 < t 1 := by
    constructor
    · intro h
      have hlt : (t 0 : ℝ) < (t 1 : ℝ) := (Real.log_lt_log_iff h0pos h1pos).1 (by linarith only [h])
      exact_mod_cast hlt
    · intro h
      have hlt : (t 0 : ℝ) < (t 1 : ℝ) := by exact_mod_cast h
      have := (Real.log_lt_log_iff h0pos h1pos).2 hlt
      linarith only [this]
  have h3 : -Real.log (t 0) + b170 * Real.log (t 1) < 0 ↔
      (t 1 : ℝ) ^ b170 < (t 0 : ℝ) := by
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos h1pos _) h0pos, Real.log_rpow h1pos]
    constructor <;> intro h <;> linarith only [h]
  rw [h1, h2, h3]

/-- Every tuple in `excludedLogRegion` satisfies `(N : ℝ) ^ deepColumn.α ≤ t i`
(note: Wall 1 & Wall 2 automatically exclude `t i = 0` since `Real.log 0 = 0`!). -/
theorem excludedLogRegion_lower {N : ℕ} (hN : E 7 14000 ≤ N) (t : Fin 2 → ℕ)
    (ht : excludedLogRegion.mem N t) (i : Fin 2) :
    (N : ℝ) ^ deepColumn.α ≤ (t i : ℝ) := by
  have hN0 : 0 < N := N_pos_of_E hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN0
  have hL := log_ge_of_range hN
  have hL0 : 0 < Real.log N := lt_of_lt_of_le (by positivity) hL
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  unfold LogRegion.mem excludedLogRegion at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Fin.sum_univ_two, ↓reduceIte, h10, neg_mul, one_mul, zero_mul, add_zero] at ht
  have hw1 : (39 / 100 : ℝ) * Real.log N < Real.log (t 0) := by linarith only [ht.1]
  have hw2 : Real.log (t 0) < Real.log (t 1) := by linarith only [ht.2.1]
  have hlogi : (39 / 100 : ℝ) * Real.log N < Real.log (t i) := by
    fin_cases i
    · exact hw1
    · change (39 / 100 : ℝ) * Real.log N < Real.log (t 1)
      linarith only [hw1, hw2]
  have htip : (0 : ℝ) < (t i : ℝ) := by
    rcases Nat.eq_zero_or_pos (t i) with h0 | hp
    · exfalso
      rw [h0, Nat.cast_zero, Real.log_zero] at hlogi
      linarith only [hlogi, hL0]
    · exact_mod_cast hp
  have h39 : (N : ℝ) ^ (39 / 100 : ℝ) < (t i : ℝ) := by
    rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hNr _) htip, Real.log_rpow hNr]
    exact hlogi
  have hα : deepColumn.α ≤ 39 / 100 := by
    unfold deepColumn
    dsimp only
    have h1 : (10 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 320 :=
      pow_le_pow_right₀ (by norm_num) (by norm_num : 2 ≤ 320)
    have h2 : 1 / (10 : ℝ) ^ 320 ≤ 1 / (10 : ℝ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) h1
    exact le_trans h2 (by norm_num)
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hN1 hα) h39.le

/-- All wall slopes of `excludedLogRegion` have absolute value `≤ 1`. -/
theorem excludedLogRegion_slopes :
    ∀ w ∈ excludedLogRegion.walls, ∀ i : Fin 2, |w.1 i| ≤ 1 := by
  intro w hw i
  unfold excludedLogRegion at hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> fin_cases i <;> norm_num [b170]

/-- **Exact identity**: `familyRem` on `strictLargeExcludedPairs b170 N` equals
`(excludedPPChart atoms).error N` whenever `lam` agrees with `(excludedPPChart atoms).lam`
on `Ds = (range N).filter (·.Coprime N)`. -/
theorem familyRem_strictLarge_eq_PPChart_error {N : ℕ} (hN : 1 < N)
    (atoms : List ModAtom) (lam : ℕ → ℝ)
    (hlam : ∀ d ∈ (Finset.range N).filter (fun d => d.Coprime N),
      lam d = (excludedPPChart atoms).lam d) :
    familyRem N (strictLargeExcludedPairs b170 N) (fun x => x.1 * x.2) (fun _ => 1)
        ((Finset.range N).filter (fun d => d.Coprime N)) lam
      = (excludedPPChart atoms).error N := by
  classical
  set Ds := (Finset.range N).filter (fun d => d.Coprime N)
  unfold familyRem PPChart.error
  change (∑ d ∈ Ds, lam d * ∑ x ∈ strictLargeExcludedPairs b170 N, (1 : ℝ) *
      ((if d ∣ N - x.1 * x.2 then 1 else 0)
        - (if (x.1 * x.2).Coprime d then 1 else 0) / (Nat.totient d : ℝ)))
    = ∑ t ∈ (Fintype.piFinset (fun _ : Fin 2 => (Finset.range N).filter Nat.Prime)).filter
        (fun t => excludedLogRegion.mem N t ∧ ∏ i : Fin 2, t i < N),
      ∑ d ∈ Ds, (excludedPPChart atoms).lam d *
        ((if (∏ i : Fin 2, t i) ≡ N [MOD d] then 1 else 0)
          - (if (∏ i : Fin 2, t i).Coprime d then 1 else 0) / (Nat.totient d : ℝ))
  simp only [one_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_nbij' (fun x : ℕ × ℕ => ![x.1, x.2]) (fun t : Fin 2 → ℕ => (t 0, t 1))
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [strictLargeExcludedPairs, excludedPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hx
    obtain ⟨⟨⟨hrN, hqN⟩, hrP, hqP, -, hmul, hbq⟩, hlt, hrL⟩ := hx
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [hrN, hrP, hqN, hqP]
    · rw [excludedLogRegion_mem_iff hN (by simpa using hrP) (by simpa using hqP)]
      simpa using ⟨hrL, hlt, hbq⟩
    · simpa [Fin.prod_univ_two] using hmul
  · intro t ht
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at ht
    obtain ⟨hpi, hmem, hprod⟩ := ht
    have h0 := hpi 0
    have h1 := hpi 1
    rw [excludedLogRegion_mem_iff hN h0.2 h1.2] at hmem
    simp only [strictLargeExcludedPairs, excludedPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range]
    refine ⟨⟨⟨h0.1, h1.1⟩, h0.2, h1.2, hmem.2.1.le, ?_, hmem.2.2⟩, hmem.2.1, hmem.1⟩
    simpa [Fin.prod_univ_two] using hprod
  · intro x _; simp
  · intro t _; ext i; fin_cases i <;> rfl
  · intro x hx
    have hlt : x.1 * x.2 < N := by
      simp only [strictLargeExcludedPairs, excludedPairs, Finset.mem_filter] at hx
      exact hx.1.2.2.2.2.1
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hlam d hd]
    have hprod : (∏ i : Fin 2, (![x.1, x.2] : Fin 2 → ℕ) i) = x.1 * x.2 := by
      simp [Fin.prod_univ_two]
    rw [hprod]
    have hdvd : (d ∣ N - x.1 * x.2) ↔ (x.1 * x.2 ≡ N [MOD d]) := by
      rw [Nat.modEq_iff_dvd' hlt.le]
    by_cases h : x.1 * x.2 ≡ N [MOD d]
    · rw [ite_eq_left (hdvd.2 h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (hdvd.1 h')), ite_eq_right h]

/-- **Progression remainder bound from `TransferPPStatement deepColumn`**:
if `lam` agrees on `d < N, (d, N) = 1` with an admissible tensor-atom decomposition `atoms`
with `norm ≤ deepColumn.F`, then
`|familyRem ...| ≤ N / (log N)^10 ≤ 10⁻¹⁰⁰ · H_N`. -/
theorem familyRem_strictLarge_le_of_transferPP (hPP : TransferPPStatement deepColumn)
    {N : ℕ} (hN : Even N) (hN0 : E 7 14000 ≤ N)
    (atoms : List ModAtom) (lam : ℕ → ℝ)
    (hlam : ∀ d ∈ (Finset.range N).filter (fun d => d.Coprime N),
      lam d = (excludedPPChart atoms).lam d)
    (hadm : ∀ a ∈ atoms, a.Admissible N deepColumn.ζ deepColumn.K)
    (hnorm : (excludedPPChart atoms).norm ≤ deepColumn.F) :
    |familyRem N (strictLargeExcludedPairs b170 N) (fun x => x.1 * x.2) (fun _ => 1)
        ((Finset.range N).filter (fun d => d.Coprime N)) lam|
      ≤ (1 / 10 ^ 100 : ℝ) * H N := by
  have hN1 : 1 < N := lt_of_lt_of_le (by norm_num) (le_trans Lower170.Decomp.E7_ge hN0)
  rw [familyRem_strictLarge_eq_PPChart_error hN1 atoms lam hlam]
  have hErr := hPP N (excludedPPChart atoms) hN hN0
    (by change 1 ≤ 2; norm_num)
    (by change 2 ≤ 20900; norm_num)
    (fun t ht i => excludedLogRegion_lower hN0 t ht i)
    (by change 3 ≤ 10 ^ 10; norm_num)
    (fun w hw i => excludedLogRegion_slopes w hw i)
    hadm hnorm
  refine le_trans hErr ?_
  have hL := log_ge_of_range hN0
  clear hN0
  have hL0 : 0 < Real.log N := lt_of_lt_of_le (by positivity) hL
  have hH := H_ge N
  have hL8 : 2 * (10 : ℝ) ^ 100 ≤ Real.log N ^ 8 := by
    have h1 : 2 * (10 : ℝ) ^ 100 ≤ (10 : ℝ) ^ 200 := by
      have h2 : (2 : ℝ) ≤ (10 : ℝ) ^ 100 :=
        le_trans (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ 1)
          (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 100))
      have hadd : (10 : ℝ) ^ 100 * (10 : ℝ) ^ 100 = (10 : ℝ) ^ 200 := by rw [← pow_add]
      exact (mul_le_mul_of_nonneg_right h2 (pow_nonneg (by norm_num) 100)).trans_eq hadd
    have hL1 : (1 : ℝ) ≤ Real.log N := le_trans (one_le_pow₀ (by norm_num)) hL
    have hpow : Real.log N ≤ Real.log N ^ 8 := le_self_pow₀ hL1 (by norm_num)
    exact le_trans h1 (le_trans hL hpow)
  have hstep : (N : ℝ) / Real.log N ^ 10 ≤ (1 / 10 ^ 100 : ℝ) * ((N : ℝ) / (2 * Real.log N ^ 2)) := by
    rw [show (1 / 10 ^ 100 : ℝ) * ((N : ℝ) / (2 * Real.log N ^ 2))
        = (N : ℝ) / (2 * 10 ^ 100 * Real.log N ^ 2) by ring]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity)
    have hL2 : 0 ≤ Real.log N ^ 2 := sq_nonneg _
    have h10 : Real.log N ^ 10 = Real.log N ^ 8 * Real.log N ^ 2 := by ring
    rw [h10]
    exact mul_le_mul_of_nonneg_right hL8 hL2
  have hHmul := mul_le_mul_of_nonneg_left hH (by positivity : (0 : ℝ) ≤ 1 / 10 ^ 100)
  linarith only [hstep, hHmul]

/-! ### Section 6: Final assembly (`excluded_upper_of_ordered_sieve` & `ExcludedSieveInputs`) -/

/-- Certificate of an ordered upper sieve (Chan's 8-layer sieve, `paper/upper.tex` &
`signed-threshold.tex`) at one `N`, with unrestricted density `≤ (Cert.badPrice + eDens) C_N / log N`
and an admissible `TransferPPStatement deepColumn` tensor-atom decomposition. -/
structure OrderedExcludedSieve (eDens : ℝ) (N : ℕ) where
  Q : Finset ℕ
  P' : Finset ℕ
  Φ : Finset ℕ → Prop
  decΦ : DecidablePred Φ
  split : PrimeSplit Q P'
  tree : OrderedUpperTree Φ
  sift_eq : Q ∪ P' = shiftedPrimesBelow N ⌈(N : ℝ) ^ (1 / 5 : ℝ)⌉₊
  support_lt : ∀ d, @riLam Q P' Φ decΦ d ≠ 0 → d < N
  atoms : List ModAtom
  atoms_eq : ∀ d ∈ (Finset.range N).filter (fun d => d.Coprime N),
    @riLam Q P' Φ decΦ d = (excludedPPChart atoms).lam d
  atoms_adm : ∀ a ∈ atoms, a.Admissible N deepColumn.ζ deepColumn.K
  atoms_norm : (excludedPPChart atoms).norm ≤ deepColumn.F
  unrestricted_density :
    unrestrictedDensity ((Finset.range N).filter (fun d => d.Coprime N)) (@riLam Q P' Φ decΦ)
      ≤ (Cert.badPrice + eDens) * (CN N / Real.log N)

/-- Every nonzero support divisor of `OrderedExcludedSieve` lies in `(range N).filter (·.Coprime N)`. -/
theorem OrderedExcludedSieve.support_mem {eDens : ℝ} {N : ℕ} (S : OrderedExcludedSieve eDens N)
    {d : ℕ} (hd : @riLam S.Q S.P' S.Φ S.decΦ d ≠ 0) :
    d ∈ (Finset.range N).filter (fun d => d.Coprime N) := by
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (S.support_lt d hd), ?_⟩
  obtain ⟨_, _, hpf⟩ := @riLam_support_squarefree S.Q S.P' S.Φ S.decΦ S.split d hd
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hpP, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpd : p ∣ d := hpg.trans (Nat.gcd_dvd_left d N)
  have hpN : p ∣ N := hpg.trans (Nat.gcd_dvd_right d N)
  have hpQP : p ∈ S.Q ∪ S.P' := hpf p hpP hpd
  rw [S.sift_eq, shiftedPrimesBelow, Finset.mem_filter] at hpQP
  exact hpQP.2.2 hpN

/-- **Main excluded-pair upper bound (`SignedFinePremises.excluded_upper_angle`)**:
discharged from `DusartBounds` (via `angle_field_170`), `TransferPPStatement deepColumn`,
and an `OrderedExcludedSieve eDens N` certificate, with total error `eDens + 1 / 10 ^ 90`. -/
theorem excluded_upper_of_ordered_sieve (hD : DusartBounds) (hPP : TransferPPStatement deepColumn)
    {eDens : ℝ} (heDens : 0 ≤ eDens)
    (S : ∀ N : ℕ, Even N → E 7 14000 ≤ N → OrderedExcludedSieve eDens N) :
    ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      (B b170 N : ℝ) ≤
        (Cert.badPrice * (∫ u in (349999 / 849999 : ℝ)..(1 / 2), 1 / (u * (1 - u)))
          + (eDens + 1 / 10 ^ 90)) * H N := by
  classical
  intro N hN hN0
  let s := S N hN hN0
  set Ds := (Finset.range N).filter (fun d => d.Coprime N)
  set lam := @riLam s.Q s.P' s.Φ s.decΦ
  set A := strictLargeExcludedPairs b170 N
  set J := ∫ u in (349999 / 849999 : ℝ)..(1 / 2), 1 / (u * (1 - u))
  have hN1 : 1 < N := lt_of_lt_of_le (by norm_num) (le_trans Lower170.Decomp.E7_ge hN0)
  have hH0 : 0 ≤ H N := (H_pos (by omega)).le
  -- 1. Split off small `r` and diagonal `r = q`
  have hBsplit := B_le_strictLarge_add_exc hN0
  -- 2. Apply generic `family_upper_unif` on `strictLargeExcludedPairs b170 N`
  have hDs_bounds : ∀ d ∈ Ds, 1 ≤ d ∧ d ≤ N := by
    intro d hd
    obtain ⟨hdlt, hdcop⟩ := Finset.mem_filter.1 hd
    have hdN : d < N := Finset.mem_range.1 hdlt
    refine ⟨?_, hdN.le⟩
    rcases Nat.eq_zero_or_pos d with rfl | hpos
    · exfalso
      rw [Nat.coprime_zero_left] at hdcop
      omega
    · exact hpos
  have hF := family_upper_unif N A (fun x => x.1 * x.2) (fun _ => 1)
    (fun x => if (N - x.1 * x.2).Prime then (1 : ℝ) else 0) (smallCompCorr N) Ds lam
    ((Cert.badPrice + eDens + 1 / 10 ^ 100) * (CN N / Real.log N))
    (fun _ _ => zero_le_one)
    (fun x hx => @upper_of_orderedUpperTree b170 N s.Q s.P' Ds s.Φ s.decΦ s.split s.tree s.sift_eq
      (fun d hd => s.support_mem hd) x (strictLargeExcludedPairs_subset b170 N hx))
    (fun x hx => by
      have h1 := mainDensity_le_unrestricted_add hN0 hDs_bounds
        (fun d _ => @riLam_abs_le_one s.Q s.P' s.Φ s.decΦ s.split d) hx
      have h2 := s.unrestricted_density
      linarith only [h1, h2])
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at hF
  -- 3. Cardinality from `angle_field_170 hD`
  have hCard : (A.card : ℝ) ≤ N / Real.log N * (J + eAng170) := by
    have hsub : (A.card : ℝ) ≤ ((excludedPairs b170 N).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (strictLargeExcludedPairs_subset b170 N)
    exact hsub.trans (angle_field_170 hD N hN0)
  have hbad0 : (0 : ℝ) ≤ Cert.badPrice := by unfold Cert.badPrice; norm_num
  have hbad7 : Cert.badPrice ≤ 7 := by unfold Cert.badPrice; norm_num
  have hκ0 : 0 ≤ (Cert.badPrice + eDens + 1 / 10 ^ 100) * (CN N / Real.log N) :=
    mul_nonneg (by positivity) (div_nonneg (CN_pos N).le (Real.log_natCast_nonneg N))
  have hMain : (Cert.badPrice + eDens + 1 / 10 ^ 100) * (CN N / Real.log N) * (A.card : ℝ)
      ≤ (Cert.badPrice * J + Cert.badPrice * eAng170
          + (eDens + 1 / 10 ^ 100) * (J + eAng170)) * H N := by
    have hmul := mul_le_mul_of_nonneg_left hCard hκ0
    have hrw : (Cert.badPrice + eDens + 1 / 10 ^ 100) * (CN N / Real.log N) *
          (N / Real.log N * (J + eAng170))
        = (Cert.badPrice * J + Cert.badPrice * eAng170
            + (eDens + 1 / 10 ^ 100) * (J + eAng170)) * H N := by
      rw [ExcludedSieveInputs.H_eq]; ring
    linarith only [hmul, hrw]
  -- 4. Remainder from `TransferPPStatement deepColumn` & small complements
  have hRem := (abs_le.1 (familyRem_strictLarge_le_of_transferPP hPP hN hN0 s.atoms lam
    s.atoms_eq s.atoms_adm s.atoms_norm)).2
  have hSmall := sum_smallCompCorr_strictLarge_le hN0
  -- 5. Combine error terms: `J < 1/2`, `eAng170 ≤ 10⁻¹⁰⁰`, total error `≤ eDens + 10⁻⁹⁰`
  have hJ_le : J ≤ 1 / 2 := by
    rw [show J = Real.log (500000 / 349999) from AngleIntegral.angle_integral_170]
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 500000 / 349999)
    linarith only [h1, show (500000 / 349999 : ℝ) - 1 ≤ 1 / 2 by norm_num]
  have hJ_nn : 0 ≤ J := angle_integral_170_bounds.1
  have hAng := eAng170_le
  have hAng0 := eAng170_nonneg
  have h100_le_half : (1 / 10 ^ 100 : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
    exact le_trans (by norm_num : (2 : ℝ) ≤ (10 : ℝ) ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 100))
  have hJAng : J + eAng170 ≤ 1 := by linarith only [hJ_le, hAng, h100_le_half]
  have h100_90 : (12 : ℝ) * (1 / 10 ^ 100) ≤ 1 / 10 ^ 90 := by
    rw [mul_one_div, div_le_div_iff₀ (pow_pos (by norm_num) 100) (pow_pos (by norm_num) 90), one_mul]
    have h12 : (12 : ℝ) ≤ (10 : ℝ) ^ 10 :=
      le_trans (by norm_num : (12 : ℝ) ≤ (10 : ℝ) ^ 2)
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 2 ≤ 10))
    have hadd : (10 : ℝ) ^ 10 * (10 : ℝ) ^ 90 = (10 : ℝ) ^ 100 := by rw [← pow_add]
    exact (mul_le_mul_of_nonneg_right h12 (pow_nonneg (by norm_num) 90)).trans_eq hadd
  have herr_coeff :
      Cert.badPrice * eAng170 + (eDens + 1 / 10 ^ 100) * (J + eAng170)
        + 1 / 10 ^ 100 + 1 / 10 ^ 100 + 1 / 10 ^ 100 ≤ eDens + 1 / 10 ^ 90 := by
    have h1 : Cert.badPrice * eAng170 ≤ 7 * (1 / 10 ^ 100) := by nlinarith only [hbad0, hbad7, hAng, hAng0]
    have h2 : (eDens + 1 / 10 ^ 100) * (J + eAng170) ≤ eDens + 1 / 10 ^ 100 := by
      have hnn : 0 ≤ eDens + 1 / 10 ^ 100 := by positivity
      nlinarith only [hJAng, hnn]
    linarith only [h1, h2, h100_90]
  have herr_H := mul_le_mul_of_nonneg_right herr_coeff hH0
  linarith only [hBsplit, hF, hMain, hRem, hSmall, herr_H]

/-- Direct constructor of `ExcludedSieveInputs b170 (349999 / 849999) Cert.badPrice N`
from `DusartBounds` (automatically discharging `angle`, `upper`, and `small` with
`eAng = eAng170` and `eSmall = 1 / 10 ^ 100`), given an `OrderedUpperTree` together with
its density and progression remainder on `excludedPairs b170 N`. -/
noncomputable def excludedSieveInputs_of_ordered_sieve (hD : DusartBounds)
    {N : ℕ} (hN0 : E 7 14000 ≤ N)
    (Q P' : Finset ℕ) (Φ : Finset ℕ → Prop) [DecidablePred Φ]
    (hsplit : PrimeSplit Q P') (hΦ : OrderedUpperTree Φ)
    (hQP : Q ∪ P' = shiftedPrimesBelow N ⌈(N : ℝ) ^ (1 / 5 : ℝ)⌉₊)
    (Ds : Finset ℕ) (hsupp : ∀ d, riLam Q P' Φ d ≠ 0 → d ∈ Ds)
    (eDens eRem : ℝ) (hKnn : 0 ≤ Cert.badPrice + eDens)
    (hDens : ∀ x ∈ excludedPairs b170 N,
      mainDensity Ds (riLam Q P' Φ) (x.1 * x.2) ≤ (Cert.badPrice + eDens) * (CN N / Real.log N))
    (hRem : familyRem N (excludedPairs b170 N) (fun x => x.1 * x.2) (fun _ => 1) Ds (riLam Q P' Φ)
      ≤ eRem * H N) :
    ExcludedSieveInputs b170 (349999 / 849999) Cert.badPrice N where
  Ds := Ds
  lam := riLam Q P' Φ
  s := smallCompCorr N
  eDens := eDens
  eRem := eRem
  eSmall := 1 / 10 ^ 100
  eAng := eAng170
  K_add_nonneg := hKnn
  upper := fun _ hx => upper_of_orderedUpperTree hsplit hΦ hQP hsupp hx
  density := hDens
  remainder := hRem
  small := sum_smallCompCorr_le b170 hN0
  angle := angle_field_170 hD N hN0

end GoldbachBelowTwo.Upper170
