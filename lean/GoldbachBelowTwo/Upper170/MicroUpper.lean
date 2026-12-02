import GoldbachBelowTwo.External.Pos170Premises
import GoldbachBelowTwo.Upper170.FamilySieve
import GoldbachBelowTwo.Upper170.PrimeCover
import GoldbachBelowTwo.Upper170.ExcludedUpper
import GoldbachBelowTwo.Upper170.PatternUpper
import GoldbachBelowTwo.Lower170.Wire.PresieveRow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Upper bounds on the 20 band-15 subintervals (`Pos170Premises.micro_upper`, paper §3.5)

Discharges the 20 subinterval bounds
```
  Pos170.microSum s N ≤ (fee_s + errMic s) * H N   (s ∈ Pos170.segs)
```
of `Pos170Premises.micro_upper` via two complementary sieve architectures matching the paper and
the rest of `GoldbachBelowTwo`:

## 1. Presieved Rosser–Iwaniec linear upper sieve (`micro_upper_of_presieve`)
Matches `Lower170/Wire/AllRows.lean` and the paper's `HB4_upper_14` / negative single-mark rows:
* Kernel-checked invariants of all 20 segments `s ∈ Pos170.segs`:
  `roughExp = 100/1149 ≤ s.1 < s.2.1 ≤ 17959/64000 < bandStart 16` and `0 < fee_s`.
* Exact combinatorial swap (`microSum_le_sieveCount`, zero premises):
  ```
    microSum s N ≤ (∑ q ∈ segPrimes s N, sieveCount (markedI N {q}) 1 (siftPrimes N)) + excMicro s N,
  ```
  where `excMicro s N` counts primes `p ∣ N` and is discharged unconditionally on `N ≥ E 7 14000`
  by `excMicro_le_ηx_H : excMicro s N ≤ ηx * H N` (`ηx = 10⁻¹⁰⁰`).
* Presieved linear upper sieve (`micro_sieveCount_le_pre`, from `MertensRSPremise`):
  for any level function `D N q ≥ zRough N` (in particular `D N q = N^{θ(q)} / q` whenever
  `17959/64000 + 100/1149 ≤ θ(q)`, e.g. `θ ≥ 1/2`),
  `sieveCount (markedI N {q}) 1 (siftPrimes N) ≤ mainMicro (1/1000) D N q + wRem ... (lamMicro w₀ D N q)`.
* `micro_upper_of_presieve` and `micro_upper_of_presieve_level` produce the exact field
  `Pos170Premises.micro_upper` with `errMic s = eMain s + eRem s + ηx`.

## 2. Switched `FamilySieve` / `PrimeCover` route (`micro_upper_of_inputs`)
Mirrors `Upper170/PatternUpper.lean` and `Upper170/ExcludedUpper.lean`:
* `MicroSieveInputs s N` packages a weighted family `(A, m, ω)` covering `microF s N (N - p)`
  together with an upper sieve `(Ds, lam)` on `N - m a`.
* `micro_upper_of_inputs` produces `Pos170Premises.micro_upper` from `MicroSieveInputs`,
  with `MicroSieveInputs.main_of_uniform` handling uniform sieve density `Kc · mass ≤ fee_s + eMain`.
* `microCover_roughPairs` proves the exact covering identity for the canonical rough-cofactor
  pair family `microRoughPairs s N = {(q, k) : q ∈ segPrimes s N, q * k < N, rough cofactor k}`.
-/

open Real Finset

namespace GoldbachBelowTwo.Upper170

open Pos170 SignedWeight
open GoldbachBelowTwo.Sieve GoldbachBelowTwo.Sieve.Linear
open GoldbachBelowTwo.Lower170 GoldbachBelowTwo.Lower170.Decomp GoldbachBelowTwo.Lower170.Wire
open GoldbachBelowTwo.Distribution.TransferEuler.Inputs

/-! ### Section 1: Kernel-verified invariants of the 20 band-15 subintervals -/

/-- Every band-15 subinterval starts at or above `roughExp = 100/1149`. -/
theorem segs_roughExp_le : ∀ s ∈ segs, roughExp ≤ s.1 := by decide +kernel

/-- Every band-15 subinterval ends at or below `17959/64000` (`< bandStart 16 = 589/2000`). -/
theorem segs_hi_le_max : ∀ s ∈ segs, s.2.1 ≤ 17959 / 64000 := by decide +kernel

/-- Every band-15 subinterval has strictly positive upper price `fee`. -/
theorem segs_fee_pos : ∀ s ∈ segs, (0 : ℚ) < s.2.2.2 := by decide +kernel

/-- Real cast of `segs_roughExp_le`. -/
theorem segs_roughExp_le_real {s : ℚ × ℚ × ℚ × ℚ} (hs : s ∈ segs) :
    ((roughExp : ℚ) : ℝ) ≤ ((s.1 : ℚ) : ℝ) := by
  exact_mod_cast segs_roughExp_le s hs

/-- Real cast of `segs_hi_le_max`. -/
theorem segs_hi_le_max_real {s : ℚ × ℚ × ℚ × ℚ} (hs : s ∈ segs) :
    ((s.2.1 : ℚ) : ℝ) ≤ (17959 : ℝ) / 64000 := by
  have h : ((s.2.1 : ℚ) : ℝ) ≤ ((17959 / 64000 : ℚ) : ℝ) := by
    exact_mod_cast segs_hi_le_max s hs
  simpa using h

/-! ### Section 2: Exact combinatorial swap & exceptional-prime bound -/

open Classical in
/-- Primes `q < N` whose logarithmic ratio lies in the subinterval `[s.1, s.2.1)`. -/
noncomputable def segPrimes (s : ℚ × ℚ × ℚ × ℚ) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun q =>
    q.Prime ∧ ((s.1 : ℚ) : ℝ) ≤ logRatio N q ∧ logRatio N q < ((s.2.1 : ℚ) : ℝ)

open Classical in
/-- Exceptional primes `p ∣ N` contributing to `microSum s N`. -/
noncomputable def excMicro (s : ℚ × ℚ × ℚ × ℚ) (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range N).filter (fun p => p.Prime ∧ p ∣ N),
    if IsRough N (N - p) then (segCount s N (N - p) : ℝ) else 0

theorem mem_segPrimes {s : ℚ × ℚ × ℚ × ℚ} {N q : ℕ} (hq : q ∈ segPrimes s N) :
    q < N ∧ q.Prime ∧ ((s.1 : ℚ) : ℝ) ≤ logRatio N q ∧ logRatio N q < ((s.2.1 : ℚ) : ℝ) := by
  simp only [segPrimes, Finset.mem_filter, Finset.mem_range] at hq
  exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩

theorem segCount_le_card_primeFactors (s : ℚ × ℚ × ℚ × ℚ) (N m : ℕ) :
    segCount s N m ≤ m.primeFactors.card :=
  Finset.card_filter_le _ _

/-- `excMicro s N ≤ 11 · log N / log 2` for every `N > 1`. -/
theorem excMicro_le_log (s : ℚ × ℚ × ℚ × ℚ) {N : ℕ} (hN : 1 < N) :
    excMicro s N ≤ 11 * (Real.log N / Real.log 2) := by
  classical
  set P := (Finset.range N).filter (fun p => p.Prime ∧ p ∣ N)
  have hterm : ∀ p ∈ P,
      (if IsRough N (N - p) then (segCount s N (N - p) : ℝ) else 0) ≤ 11 := by
    intro p hp
    have hp' := Finset.mem_filter.1 hp
    have hp2 := hp'.2.1.two_le
    have hpN : p < N := Finset.mem_range.1 hp'.1
    split_ifs with hr
    · have h1 := segCount_le_card_primeFactors s N (N - p)
      have h2 := card_primeFactors_rough hN (by omega) hr
      exact_mod_cast le_trans h1 h2
    · norm_num
  have hsum : excMicro s N ≤ (P.card : ℝ) * 11 := by
    unfold excMicro
    have := Finset.sum_le_sum hterm
    simpa [mul_comm] using this
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard : (P.card : ℝ) * Real.log 2 ≤ Real.log N := by
    have hsd : (∏ ℓ ∈ P, ℓ) ∣ N := by
      refine (Finset.prod_dvd_prod_of_subset P N.primeFactors id ?_).trans
        (Nat.prod_primeFactors_dvd N)
      intro p hp
      have hp' := Finset.mem_filter.1 hp
      exact Nat.mem_primeFactors.2 ⟨hp'.2.1, hp'.2.2, by omega⟩
    refine card_mul_le_log (by omega) hsd (fun ℓ hℓ => ?_)
      (fun ℓ hℓ => (Finset.mem_filter.1 hℓ).2.1.pos)
    exact Real.log_le_log (by norm_num) (by exact_mod_cast (Finset.mem_filter.1 hℓ).2.1.two_le)
  have hP : (P.card : ℝ) ≤ Real.log N / Real.log 2 := by
    rw [le_div_iff₀ hlog2]; exact hcard
  nlinarith

/-- Unconditional bound on the exceptional `p ∣ N` contribution: `excMicro s N ≤ 10⁻¹⁰⁰ · H_N`. -/
theorem excMicro_le_ηx_H (s : ℚ × ℚ × ℚ × ℚ) {N : ℕ} (hN : E 7 14000 ≤ N) :
    excMicro s N ≤ ηx * H N := by
  have hN1 : 1 < N := lt_of_lt_of_le (by norm_num) (le_trans E7_ge hN)
  have hL := log_ge_of_range hN
  clear hN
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
  have h1 := excMicro_le_log s hN1
  have h2 : 11 * (L / Real.log 2) ≤ 22 * L := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith only [hlog2])]
    nlinarith only [hlog2, hL0]
  have hH : ηx * (N / (2 * L ^ 2)) ≤ ηx * H N := by
    unfold H
    apply mul_le_mul_of_nonneg_left _ (by unfold ηx; positivity)
    rw [← hLdef, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hC (by positivity : (0 : ℝ) ≤ N * L ^ 2)
    nlinarith only [hmul]
  have h3 : 22 * L ≤ ηx * (N / (2 * L ^ 2)) := by
    unfold ηx
    rw [show (1 : ℝ) / 10 ^ 100 * (N / (2 * L ^ 2)) = N / (2 * 10 ^ 100 * L ^ 2) by ring,
      le_div_iff₀ (by positivity)]
    have hL3 : 0 < L ^ 3 := by positivity
    have h100 : (10 : ℝ) ^ 100 * (10 : ℝ) ^ 100 = (10 : ℝ) ^ 200 := by
      rw [← pow_add]
    have h100_ge : (22 * 2 * 24 : ℝ) ≤ (10 : ℝ) ^ 100 := by
      have h1 : (22 * 2 * 24 : ℝ) ≤ (10 : ℝ) ^ 4 := by norm_num
      exact le_trans h1 (pow_le_pow_right₀ (by norm_num) (by norm_num : 4 ≤ 100))
    have hcoeff : 22 * (2 * (10 : ℝ) ^ 100) * 24 ≤ L := by
      have hpos : (0 : ℝ) ≤ (10 : ℝ) ^ 100 := by positivity
      have hsq : 22 * (2 * (10 : ℝ) ^ 100) * 24 ≤ (10 : ℝ) ^ 100 * (10 : ℝ) ^ 100 := by
        nlinarith only [h100_ge, hpos]
      exact le_trans (hsq.trans_eq h100) hL
    have hL4 : 22 * (2 * (10 : ℝ) ^ 100) * 24 * L ^ 3 ≤ L ^ 4 := by
      nlinarith only [hcoeff, hL3]
    nlinarith only [hL4, hexp]
  linarith only [h1, h2, h3, hH]

/-- For `q ∈ segPrimes s N` (`s ∈ segs`) and `p ∈ shiftedCoprimePrimes N`, roughness of `N - p`
with `q ∣ N - p` is equivalent to `q ∣ N - p` and `(N - p)/q` being sifted by `siftPrimes N`. -/
theorem rough_and_dvd_seg_iff {s : ℚ × ℚ × ℚ × ℚ} (hs : s ∈ segs) {N q p : ℕ}
    (hq : q ∈ segPrimes s N) (hpN : p < N) (hp : p.Prime) (hpd : ¬ p ∣ N) :
    (IsRough N (N - p) ∧ q ∣ N - p) ↔
      (q ∣ N - p ∧ ∀ ℓ ∈ siftPrimes N, ¬ ℓ ∣ (N - p) / q) := by
  obtain ⟨_, hqP, hqlo, _⟩ := mem_segPrimes hq
  have hqr : ((roughExp : ℚ) : ℝ) ≤ logRatio N q := le_trans (segs_roughExp_le_real hs) hqlo
  have hp2 := hp.two_le
  have hm0 : N - p ≠ 0 := by omega
  constructor
  · rintro ⟨hr, hdv⟩
    refine ⟨hdv, fun ℓ hℓ hℓd => ?_⟩
    obtain ⟨-, hℓP, -, hℓl⟩ := Finset.mem_filter.1 hℓ
    have hℓm : ℓ ∣ N - p := hℓd.trans (Nat.div_dvd_of_dvd hdv)
    have := hr.2 ℓ (Nat.mem_primeFactors.2 ⟨hℓP, hℓm, hm0⟩)
    linarith
  · rintro ⟨hdv, hsift⟩
    refine ⟨⟨?_, fun ℓ hℓ => ?_⟩, hdv⟩
    · have hq2 := hqP.two_le
      have := Nat.le_of_dvd (by omega) hdv
      omega
    · obtain ⟨hℓP, hℓm, -⟩ := Nat.mem_primeFactors.1 hℓ
      by_cases hℓq : ℓ = q
      · subst hℓq; exact hqr
      by_contra hlt
      push Not at hlt
      have hcop : Nat.Coprime ℓ q := (Nat.coprime_primes hℓP hqP).mpr hℓq
      have hdiv : ℓ ∣ (N - p) / q := by
        have he : N - p = q * ((N - p) / q) := (Nat.mul_div_cancel' hdv).symm
        rw [he] at hℓm
        exact hcop.dvd_of_dvd_mul_left hℓm
      have hℓle : ℓ ≤ N - p := Nat.le_of_dvd (by omega) hℓm
      exact hsift ℓ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hℓP,
        not_dvd_of_dvd_sub hpN hp hpd hℓP hℓm, hlt⟩) hdiv

/-- Pointwise rewrite of `segCount s N (N - p)` as a sum over `q ∈ segPrimes s N`. -/
theorem segCount_eq_sum_segPrimes (s : ℚ × ℚ × ℚ × ℚ) {N p : ℕ} (hpN : p < N) (hp : p.Prime) :
    (segCount s N (N - p) : ℝ) = ∑ q ∈ segPrimes s N, if q ∣ N - p then (1 : ℝ) else 0 := by
  classical
  have hp2 := hp.two_le
  have hm0 : N - p ≠ 0 := by omega
  unfold segCount
  have hset : (N - p).primeFactors.filter
      (fun q => ((s.1 : ℚ) : ℝ) ≤ logRatio N q ∧ logRatio N q < ((s.2.1 : ℚ) : ℝ))
      = (segPrimes s N).filter (fun q => q ∣ N - p) := by
    ext q
    simp only [segPrimes, Finset.mem_filter, Finset.mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hqP, hqd, -⟩, hlo, hhi⟩
      have hqle : q ≤ N - p := Nat.le_of_dvd (by omega) hqd
      exact ⟨⟨by omega, hqP, hlo, hhi⟩, hqd⟩
    · rintro ⟨⟨-, hqP, hlo, hhi⟩, hqd⟩
      exact ⟨⟨hqP, hqd, hm0⟩, hlo, hhi⟩
  rw [hset, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs <;> simp

/-- **Exact combinatorial upper reduction of `microSum s N`** to sifted single-marked counts
plus the exceptional `p ∣ N` sum (zero external premises). -/
theorem microSum_le_sieveCount {s : ℚ × ℚ × ℚ × ℚ} (hs : s ∈ segs) (N : ℕ) :
    microSum s N ≤
      (∑ q ∈ segPrimes s N, sieveCount (markedI N {q}) (fun _ => 1) (siftPrimes N))
        + excMicro s N := by
  classical
  have hdrop : microSum s N ≤ ∑ p ∈ (Finset.range N).filter Nat.Prime,
      if IsRough N (N - p) then (segCount s N (N - p) : ℝ) else 0 := by
    unfold microSum
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => ?_)
    · intro p hp
      simp only [primesNT, Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨hp.1, hp.2.1⟩
    · split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
  refine hdrop.trans_eq ?_
  rw [← Finset.sum_filter_not_add_sum_filter _ (fun p => p ∣ N),
    Finset.filter_filter, Finset.filter_filter]
  have hcop : (Finset.range N).filter (fun p => p.Prime ∧ ¬ p ∣ N) = shiftedCoprimePrimes N := rfl
  rw [hcop]
  congr 1
  have hpt : (∑ p ∈ shiftedCoprimePrimes N,
      if IsRough N (N - p) then (segCount s N (N - p) : ℝ) else 0)
      = ∑ p ∈ shiftedCoprimePrimes N, ∑ q ∈ segPrimes s N,
          if IsRough N (N - p) ∧ q ∣ N - p then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_filter.1 hp
    by_cases hr : IsRough N (N - p)
    · rw [ite_eq_left hr, segCount_eq_sum_segPrimes s (Finset.mem_range.1 hp'.1) hp'.2.1]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hdv : q ∣ N - p <;> simp [hr, hdv]
    · rw [ite_eq_right hr]
      symm
      exact Finset.sum_eq_zero fun q _ => by simp [hr]
  rw [hpt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [sieveCount_markedI]
  simp only [Finset.prod_singleton]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hpr, hpP, hpd⟩ := Finset.mem_filter.1 hp
  have hiff := rough_and_dvd_seg_iff hs hq (Finset.mem_range.1 hpr) hpP hpd
  by_cases h1 : IsRough N (N - p) ∧ q ∣ N - p
  · rw [ite_eq_left h1, ite_eq_left (hiff.1 h1)]
  · rw [ite_eq_right h1, ite_eq_right (fun h2 => h1 (hiff.2 h2))]

/-! ### Section 3: Presieved Rosser–Iwaniec linear upper sieve discharge -/

/-- Presieved Rosser–Iwaniec upper weights for one subinterval prime `q` at level `D N q`. -/
noncomputable def lamMicro (w₀ : ℕ) (D : ℕ → ℕ → ℝ) (N q : ℕ) : ℕ → ℝ :=
  riLam (siftLow N w₀) (siftHigh N w₀) (DPlus (D N q))

/-- Presieved upper-sieve main term for one subinterval prime `q` at level `D N q`. -/
noncomputable def mainMicro (ε : ℝ) (D : ℕ → ℕ → ℝ) (N q : ℕ) : ℝ :=
  sieveMass (markedI N {q}) (fun _ => 1) *
    (eulerProd gShift (siftPrimes N) *
      (buchstabF cBuchstab (Real.log (D N q) / Real.log (zRough N)) + 25000 * ε))

/-- Level `N^{θ(N, q)} / q` for a single marked prime `q`. -/
noncomputable def segLevelD (θ : ℕ → ℕ → ℝ) (N q : ℕ) : ℝ :=
  (N : ℝ) ^ (θ N q) / (q : ℝ)

/-- Level admissibility for `segLevelD`: whenever `17959/64000 + 100/1149 ≤ θ N q`
(for example `θ = 1/2` or `θ = 4/7`), every `q ∈ segPrimes s N` satisfies
`zRough N ≤ N^{θ N q} / q`. -/
theorem zRough_le_segLevelD {s : ℚ × ℚ × ℚ × ℚ} (hs : s ∈ segs) {N q : ℕ} (hN : 1 < N)
    (hq : q ∈ segPrimes s N) {θ : ℕ → ℕ → ℝ}
    (hθ : (17959 : ℝ) / 64000 + 100 / 1149 ≤ θ N q) :
    zRough N ≤ segLevelD θ N q := by
  obtain ⟨_, hqP, _, hqhi⟩ := mem_segPrimes hq
  have hqmax : logRatio N q < (17959 : ℝ) / 64000 :=
    lt_of_lt_of_le hqhi (segs_hi_le_max_real hs)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hlN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqP.pos
  have hqle : (q : ℝ) ≤ (N : ℝ) ^ ((17959 : ℝ) / 64000) := by
    unfold logRatio at hqmax
    rw [div_lt_iff₀ hlN] at hqmax
    rw [← Real.log_le_log_iff hq0 (Real.rpow_pos_of_pos hN0 _), Real.log_rpow hN0]
    linarith
  unfold segLevelD zRough
  rw [le_div_iff₀ hq0]
  calc (N : ℝ) ^ ((100 : ℝ) / 1149) * (q : ℝ)
      ≤ (N : ℝ) ^ ((100 : ℝ) / 1149) * (N : ℝ) ^ ((17959 : ℝ) / 64000) :=
        mul_le_mul_of_nonneg_left hqle (by positivity)
    _ = (N : ℝ) ^ ((100 : ℝ) / 1149 + (17959 : ℝ) / 64000) := by
        rw [Real.rpow_add hN0]
    _ ≤ (N : ℝ) ^ (θ N q) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

/-- Per-prime presieved upper sieve inequality on `markedI N {q}`. -/
theorem micro_sieveCount_le_pre {N q : ℕ} (hN : InRange N) (w₀ : ℕ) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) (D : ℕ → ℕ → ℝ)
    (hM : AllLevelsMertensCond gShift (siftHigh N w₀) (1 + ε))
    (hzD : zRough N ≤ D N q) :
    sieveCount (markedI N {q}) (fun _ => 1) (siftPrimes N) ≤
      mainMicro ε D N q + wRem (markedI N {q}) (fun _ => 1) gShift (siftPrimes N) (lamMicro w₀ D N q) := by
  have hN4 : 4096 ≤ N := le_trans E7_ge hN.2
  have hz2 := two_le_zRough hN4
  have hsplit := primeSplit_filter (siftPrimes_prime (N := N)) w₀
  have hQP := filter_union_split (P := siftPrimes N) w₀
  have hD1 : 1 < D N q := by linarith
  have hw := upperWeights_riLam_split hsplit hQP hD1
  have h1 := sieveCount_le_of_upperWeights (markedI N {q}) (fun _ => 1) gShift (siftPrimes N)
    (fun _ => zero_le_one) hw
  have hd := wDensity_upper_split hsplit hQP gShift (z := zRough N) (D := D N q) (by linarith)
    hzD hε0 hε
    (fun p hp => siftPrimes_lt_zRough (by omega) (Finset.mem_filter.1 hp).1)
    (fun p hp => by
      have := (siftPrimes_local hN.1 hp).2; exact ⟨this.1, this.2.le⟩) hM
  have hX : 0 ≤ sieveMass (markedI N {q}) (fun _ => (1 : ℝ)) :=
    Finset.sum_nonneg fun _ _ => zero_le_one
  have := mul_le_mul_of_nonneg_left hd hX
  unfold mainMicro lamMicro
  exact le_trans h1 (by unfold siftLow siftHigh; linarith)

/-- Per-segment upper bound from the presieved linear sieve (`w₀ = 2^50`, `ε = 1/1000`). -/
theorem microSum_le_of_presieve {s : ℚ × ℚ × ℚ × ℚ} (hs : s ∈ segs) (hM : MertensRSPremise)
    (D : ℕ → ℕ → ℝ) {eMain eRem : ℝ} {N : ℕ} (hN : Even N) (hN0 : E 7 14000 ≤ N)
    (hzD : ∀ q ∈ segPrimes s N, zRough N ≤ D N q)
    (hMain : ∑ q ∈ segPrimes s N, mainMicro (1 / 1000) D N q ≤ (((s.2.2.2 : ℚ) : ℝ) + eMain) * H N)
    (hRem : |∑ q ∈ segPrimes s N, wRem (markedI N {q}) (fun _ => 1) gShift (siftPrimes N)
      (lamMicro w₀ D N q)| ≤ eRem * H N) :
    microSum s N ≤ (((s.2.2.2 : ℚ) : ℝ) + (eMain + eRem + ηx)) * H N := by
  have hR : InRange N := ⟨hN, hN0⟩
  have hMert := mertens_siftHigh_w₀ hM hR
  have h1 := microSum_le_sieveCount hs N
  have h2 : ∑ q ∈ segPrimes s N, sieveCount (markedI N {q}) (fun _ => 1) (siftPrimes N)
      ≤ (∑ q ∈ segPrimes s N, mainMicro (1 / 1000) D N q)
        + ∑ q ∈ segPrimes s N, wRem (markedI N {q}) (fun _ => 1) gShift (siftPrimes N)
            (lamMicro w₀ D N q) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q hq =>
      micro_sieveCount_le_pre hR w₀ (by norm_num) le_rfl D hMert (hzD q hq)
  have h3 := excMicro_le_ηx_H s hN0
  have h4 := (abs_le.1 hRem).2
  linarith

/-- **`Pos170Premises.micro_upper` discharged by the presieved linear upper sieve**
for all 20 band-15 subintervals `s ∈ Pos170.segs`. -/
theorem micro_upper_of_presieve (hM : MertensRSPremise)
    (D : (ℚ × ℚ × ℚ × ℚ) → ℕ → ℕ → ℝ)
    (eMain eRem errMic : (ℚ × ℚ × ℚ × ℚ) → ℝ)
    (hzD : ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N → ∀ q ∈ segPrimes s N, zRough N ≤ D s N q)
    (hMain : ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      ∑ q ∈ segPrimes s N, mainMicro (1 / 1000) (D s) N q ≤ (((s.2.2.2 : ℚ) : ℝ) + eMain s) * H N)
    (hRem : ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      |∑ q ∈ segPrimes s N, wRem (markedI N {q}) (fun _ => 1) gShift (siftPrimes N)
        (lamMicro w₀ (D s) N q)| ≤ eRem s * H N)
    (herr : ∀ s ∈ segs, eMain s + eRem s + ηx ≤ errMic s) :
    ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      microSum s N ≤ (((s.2.2.2 : ℚ) : ℝ) + errMic s) * H N := by
  intro s hs N hN hN0
  have hH : 0 ≤ H N := (H_pos (le_trans Pos170Premises.two_le_E7 hN0)).le
  have h1 := microSum_le_of_presieve hs hM (D s) hN hN0 (hzD s hs N hN hN0)
    (hMain s hs N hN hN0) (hRem s hs N hN hN0)
  have h2 := mul_le_mul_of_nonneg_right (herr s hs) hH
  linarith

/-- Specialization of `micro_upper_of_presieve` with explicit level `D s N q = N^{θ s N q} / q`:
automatically discharges `zRough N ≤ D s N q` whenever `17959/64000 + 100/1149 ≤ θ s N q`
(in particular for every `θ ≥ 1/2`). -/
theorem micro_upper_of_presieve_level (hM : MertensRSPremise)
    (θ : (ℚ × ℚ × ℚ × ℚ) → ℕ → ℕ → ℝ)
    (hθ : ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N → ∀ q ∈ segPrimes s N,
      (17959 : ℝ) / 64000 + 100 / 1149 ≤ θ s N q)
    (eMain eRem errMic : (ℚ × ℚ × ℚ × ℚ) → ℝ)
    (hMain : ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      ∑ q ∈ segPrimes s N, mainMicro (1 / 1000) (segLevelD (θ s)) N q
        ≤ (((s.2.2.2 : ℚ) : ℝ) + eMain s) * H N)
    (hRem : ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      |∑ q ∈ segPrimes s N, wRem (markedI N {q}) (fun _ => 1) gShift (siftPrimes N)
        (lamMicro w₀ (segLevelD (θ s)) N q)| ≤ eRem s * H N)
    (herr : ∀ s ∈ segs, eMain s + eRem s + ηx ≤ errMic s) :
    ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      microSum s N ≤ (((s.2.2.2 : ℚ) : ℝ) + errMic s) * H N :=
  micro_upper_of_presieve hM (fun s => segLevelD (θ s)) eMain eRem errMic
    (fun s hs N hN hN0 q hq =>
      zRough_le_segLevelD hs (lt_of_lt_of_le (by norm_num) (le_trans E7_ge hN0)) hq
        (hθ s hs N hN hN0 q hq))
    hMain hRem herr

/-! ### Section 4: Switched `FamilySieve` / `PrimeCover` discharge (matching `PatternUpper.lean`) -/

open Classical in
/-- The per-prime summand of `microSum s N`, as a function of `n = N - p`. -/
noncomputable def microF (s : ℚ × ℚ × ℚ × ℚ) (N n : ℕ) : ℝ :=
  if IsRough N n then (segCount s N n : ℝ) else 0

theorem microSum_eq (s : ℚ × ℚ × ℚ × ℚ) (N : ℕ) :
    microSum s N = ∑ p ∈ primesNT N, microF s N (N - p) := rfl

open Classical in
/-- Switched upper-sieve inputs for one band-15 subinterval `s` and one `N`
(exact counterpart of `PatternSieveInputs` in `Upper170/PatternUpper.lean`). -/
structure MicroSieveInputs (s : ℚ × ℚ × ℚ × ℚ) (N : ℕ) where
  A : Finset (ℕ × ℕ)
  m : ℕ × ℕ → ℕ
  ω : ℕ × ℕ → ℝ
  Ds : Finset ℕ
  lam : ℕ → ℝ
  corr : ℕ × ℕ → ℝ
  eMain : ℝ
  eRem : ℝ
  eSmall : ℝ
  ω_nonneg : ∀ a ∈ A, 0 ≤ ω a
  cover : ∀ p ∈ primesNT N, microF s N (N - p) ≤ ∑ a ∈ A.filter (fun a => m a = N - p), ω a
  upper : ∀ a ∈ A, (if (N - m a).Prime then (1 : ℝ) else 0) ≤ divSumOn Ds lam (N - m a) + corr a
  main : ∑ a ∈ A, ω a * mainDensity Ds lam (m a) ≤ (((s.2.2.2 : ℚ) : ℝ) + eMain) * H N
  remainder : familyRem N A m ω Ds lam ≤ eRem * H N
  small : ∑ a ∈ A, ω a * corr a ≤ eSmall * H N

namespace MicroSieveInputs

variable {s : ℚ × ℚ × ℚ × ℚ} {N : ℕ}

/-- **Generic per-subinterval switched upper bound.** -/
theorem microSum_le_of_inputs (I : MicroSieveInputs s N) :
    microSum s N ≤ (((s.2.2.2 : ℚ) : ℝ) + (I.eMain + I.eRem + I.eSmall)) * H N := by
  have h1 := sum_primes_le_family N (primesNT N) (fun p hp => mem_primesNT hp) (microF s N)
    I.A I.m I.ω I.ω_nonneg I.cover
  have h2 := family_upper N I.A I.m I.ω (fun a => if (N - I.m a).Prime then (1 : ℝ) else 0)
    I.corr I.Ds I.lam I.ω_nonneg I.upper
  rw [microSum_eq]
  have := I.main; have := I.remainder; have := I.small
  nlinarith

/-- The `main` field from a uniform sieve density `κ ≤ Kc · C_N / log N`, a family mass
`∑ ω ≤ mass · N / log N`, and the subinterval certificate inequality `Kc · mass ≤ fee_s + eMain`. -/
theorem main_of_uniform (A : Finset (ℕ × ℕ)) (m : ℕ × ℕ → ℕ) (ω : ℕ × ℕ → ℝ)
    (Ds : Finset ℕ) (lam : ℕ → ℝ) (Kc mass eMain : ℝ) (hω : ∀ a ∈ A, 0 ≤ ω a)
    (hKc : 0 ≤ Kc)
    (hκ : ∀ a ∈ A, mainDensity Ds lam (m a) ≤ Kc * (CN N / Real.log N))
    (hmass : ∑ a ∈ A, ω a ≤ mass * (N / Real.log N))
    (hcert : Kc * mass ≤ ((s.2.2.2 : ℚ) : ℝ) + eMain) (hH : 0 ≤ H N) :
    ∑ a ∈ A, ω a * mainDensity Ds lam (m a) ≤ (((s.2.2.2 : ℚ) : ℝ) + eMain) * H N := by
  have hc : 0 ≤ Kc * (CN N / Real.log N) :=
    mul_nonneg hKc (div_nonneg (CN_pos N).le (Real.log_natCast_nonneg N))
  calc ∑ a ∈ A, ω a * mainDensity Ds lam (m a)
      ≤ ∑ a ∈ A, ω a * (Kc * (CN N / Real.log N)) :=
        Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hκ a ha) (hω a ha)
    _ = Kc * (CN N / Real.log N) * ∑ a ∈ A, ω a := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ Kc * (CN N / Real.log N) * (mass * (N / Real.log N)) :=
        mul_le_mul_of_nonneg_left hmass hc
    _ = Kc * mass * H N := by rw [ExcludedSieveInputs.H_eq]; ring
    _ ≤ (((s.2.2.2 : ℚ) : ℝ) + eMain) * H N := mul_le_mul_of_nonneg_right hcert hH

end MicroSieveInputs

/-- **`Pos170Premises.micro_upper` from `MicroSieveInputs`** (mirror of `pattern_upper_of_inputs`). -/
theorem micro_upper_of_inputs (errMic : ℚ × ℚ × ℚ × ℚ → ℝ)
    (inp : ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N → MicroSieveInputs s N)
    (herr : ∀ s hs N hN hN0,
      (inp s hs N hN hN0).eMain + (inp s hs N hN hN0).eRem + (inp s hs N hN hN0).eSmall
        ≤ errMic s) :
    ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      microSum s N ≤ (((s.2.2.2 : ℚ) : ℝ) + errMic s) * H N := by
  intro s hs N hN hN0
  have hH : 0 ≤ H N := (H_pos (le_trans Pos170Premises.two_le_E7 hN0)).le
  have h := (inp s hs N hN hN0).microSum_le_of_inputs
  have h2 := mul_le_mul_of_nonneg_right (herr s hs N hN hN0) hH
  linarith

open Classical in
/-- Canonical switched rough-cofactor family for subinterval `s`:
pairs `(q, k)` with `q ∈ segPrimes s N`, `1 ≤ k < N`, `q * k < N`, and every prime factor
of `k` at least `N^{100/1149}`. -/
noncomputable def microRoughPairs (s : ℚ × ℚ × ℚ × ℚ) (N : ℕ) : Finset (ℕ × ℕ) :=
  (segPrimes s N ×ˢ Finset.range N).filter fun x =>
    1 ≤ x.2 ∧ x.1 * x.2 < N ∧
      ∀ ℓ ∈ x.2.primeFactors, ((roughExp : ℚ) : ℝ) ≤ logRatio N ℓ

/-- **Exact covering theorem** for `microRoughPairs s N`: with `m (q, k) = q * k` and unit weight
`ω = 1`, `microRoughPairs s N` covers `microF s N (N - p)` on every `p ∈ primesNT N`. -/
theorem microCover_roughPairs (s : ℚ × ℚ × ℚ × ℚ) (N : ℕ) :
    ∀ p ∈ primesNT N,
      microF s N (N - p) ≤
        ∑ _ ∈ (microRoughPairs s N).filter (fun a => a.1 * a.2 = N - p), (1 : ℝ) := by
  classical
  intro p hp
  obtain ⟨hpP, hpN⟩ := mem_primesNT hp
  have hp2 := hpP.two_le
  have hm0 : N - p ≠ 0 := by omega
  unfold microF
  split_ifs with hR
  · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    unfold segCount
    have hcard :
        ((N - p).primeFactors.filter fun q =>
            ((s.1 : ℚ) : ℝ) ≤ logRatio N q ∧ logRatio N q < ((s.2.1 : ℚ) : ℝ)).card
          ≤ ((microRoughPairs s N).filter (fun a => a.1 * a.2 = N - p)).card := by
      refine Finset.card_le_card_of_injOn (fun q => (q, (N - p) / q)) ?_ ?_
      · intro q hq
        simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_primeFactors] at hq
        obtain ⟨⟨hqP, hqd, -⟩, hlo, hhi⟩ := hq
        have hqle : q ≤ N - p := Nat.le_of_dvd (by omega) hqd
        have hmul : q * ((N - p) / q) = N - p := Nat.mul_div_cancel' hqd
        have hkpos : 1 ≤ (N - p) / q := Nat.div_pos hqle hqP.pos
        have hklt : (N - p) / q < N := by
          have : (N - p) / q ≤ N - p := Nat.div_le_self _ _
          omega
        simp only [Finset.mem_coe, Finset.mem_filter, microRoughPairs, Finset.mem_product,
          segPrimes, Finset.mem_range]
        refine ⟨⟨⟨⟨by omega, hqP, hlo, hhi⟩, hklt⟩, hkpos, by omega, ?_⟩, hmul⟩
        intro ℓ hℓ
        obtain ⟨hℓP, hℓk, -⟩ := Nat.mem_primeFactors.1 hℓ
        exact hR.2 ℓ (Nat.mem_primeFactors.2 ⟨hℓP, hℓk.trans (Nat.div_dvd_of_dvd hqd), hm0⟩)
      · intro q₁ _ q₂ _ heq
        exact (Prod.mk.inj heq).1
    exact_mod_cast hcard
  · exact Finset.sum_nonneg fun _ _ => zero_le_one

end GoldbachBelowTwo.Upper170
