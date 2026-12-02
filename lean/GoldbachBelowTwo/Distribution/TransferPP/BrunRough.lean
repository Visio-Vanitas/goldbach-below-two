import GoldbachBelowTwo.Distribution.TransferPP.AtomBounds
import GoldbachBelowTwo.Distribution.TransferPP.BilinearLS
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Elementary Mertens upper bound, Bonferroni rough sieve, and Type I rough bound

Used in `CaseOne` (Type I Heath–Brown boxes with a long rough `1`-slot `U_i ≥ N^{0.36}` and
moduli `d < N^{0.32}`):
* `sum_inv_primes_le`: `∑_{p ≤ M} 1/p ≤ e * log (1 + log M)` (completely elementary, no external premise).
* `bonfUpper`, `bonfGap`: even-depth Bonferroni upper sieve and odd-depth gap for `RoughAbove w`.
* `roughInd_le_bonfUpper`, `bonfUpper_sub_roughInd_le_gap`: pointwise inequalities from Pascal's identity.
* `sum_inv_powersetCard_primes_le`: `∑_{|S| = r} (∏_{p ∈ S} p)⁻¹ ≤ (∑_{p ≤ w} 1/p)^r / r!`.
* `typeI_rough_bound`: bounds `|bilinearError N D lam (Ico A B) sShort (roughSeq (fun _ => 1) w) β|`
  with a pure `1D` congruence count and Bonferroni truncation at `y = w^{2 h + 1}`.
-/

open Finset Real ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

namespace GoldbachBelowTwo.Distribution.TransferPP

open GoldbachBelowTwo GoldbachBelowTwo.Distribution

/-! ### Elementary Mertens upper bound `∑_{p ≤ M} 1/p ≤ e * log (1 + log M)` -/

private theorem rpow_neg_le_sub_div {s : ℝ} (hs : 1 < s) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ (-s) ≤ (((n - 1 : ℕ) : ℝ) ^ (1 - s) - (n : ℝ) ^ (1 - s)) / (s - 1) := by
  have hs1 : 0 < s - 1 := by linarith only [hs]
  have hn1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
  have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  set a : ℝ := ((n - 1 : ℕ) : ℝ)
  have ha0 : 0 < a := by linarith only [hn1]
  have hb0 : 0 < a + 1 := by linarith only [hn1]
  rw [le_div_iff₀ hs1, ← hcast]
  -- Apply MVT to `f t = t ^ (1 - s)` on `[a, a + 1]`
  have hcont : ContinuousOn (fun t : ℝ => t ^ (1 - s)) (Set.Icc a (a + 1)) :=
    continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le ha0 ht.1).ne'
  have hderiv : ∀ t ∈ Set.Ioo a (a + 1),
      HasDerivAt (fun x : ℝ => x ^ (1 - s)) ((1 - s) * t ^ (-s)) t := by
    intro t ht
    have ht0 : 0 < t := lt_trans ha0 ht.1
    have hd := Real.hasDerivAt_rpow_const (p := 1 - s) (Or.inl ht0.ne')
    convert hd using 1
    congr 2; ring
  obtain ⟨c, hc, hval⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (1 - s))
    (fun t => (1 - s) * t ^ (-s)) (by linarith : a < a + 1) hcont hderiv
  have hsub : (a + 1) - a = 1 := by ring
  rw [hsub, div_one] at hval
  -- `c < a + 1` and `s > 0`, so `(a + 1)^(-s) ≤ c^(-s)`
  have hc0 : 0 < c := lt_trans ha0 hc.1
  have hpow_le : (a + 1) ^ (-s) ≤ c ^ (-s) := by
    rw [Real.rpow_neg hb0.le, Real.rpow_neg hc0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hc0 s) (Real.rpow_le_rpow hc0.le hc.2.le (by linarith only [hs]))
  have hneg : (a + 1) ^ (1 - s) - a ^ (1 - s) = -(s - 1) * c ^ (-s) := by
    rw [← hval]; ring
  nlinarith only [hneg, hpow_le, hs1]

private theorem sum_rpow_neg_Icc_le {s : ℝ} (hs : 1 < s) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-s) ≤ 1 + 1 / (s - 1) := by
  have hs1 : 0 < s - 1 := by linarith only [hs]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp; positivity
  have h2 : ∑ n ∈ Finset.Icc 2 N, (n : ℝ) ^ (-s) ≤ (1 - (N : ℝ) ^ (1 - s)) / (s - 1) := by
    induction N, hN using Nat.le_induction with
    | base =>
      simp only [show Finset.Icc 2 1 = ∅ from by decide, Finset.sum_empty, Nat.cast_one,
        Real.one_rpow, sub_self, zero_div, le_refl]
    | succ m hm ih =>
      have hm2 : 2 ≤ m + 1 := by omega
      have hsplit : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hstep := rpow_neg_le_sub_div hs hm2
      simp only [Nat.add_sub_cancel] at hstep
      have halg : (((m : ℝ) ^ (1 - s) - ((m + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1)) +
          (1 - (m : ℝ) ^ (1 - s)) / (s - 1) = (1 - ((m + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by ring
      linarith only [ih, hstep, halg]
  have h1 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h1, Finset.sum_insert (by simp), Nat.cast_one, Real.one_rpow]
  have hNpos : 0 ≤ (N : ℝ) ^ (1 - s) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hdiv : (1 - (N : ℝ) ^ (1 - s)) / (s - 1) ≤ 1 / (s - 1) :=
    div_le_div_of_nonneg_right (by linarith only [hNpos]) hs1.le
  linarith only [h2, hdiv]

/-- Finite Euler product truncation bound: `∏_{p ∈ P} (1 - p^{-s})⁻¹ ≤ 1 + 1/(s - 1)` for `s > 1`. -/
private theorem prod_inv_one_sub_rpow_le {s : ℝ} (hs : 1 < s) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    ∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹ ≤ 1 + 1 / (s - 1) := by
  have hs0 : 0 < s := by linarith only [hs]
  -- For each `K : ℕ`, `∏_{p ∈ P} ∑_{j ≤ K} p^{-s j} ≤ 1 + 1/(s - 1)`
  have hfin : ∀ K : ℕ, ∏ p ∈ P, ∑ j ∈ Finset.range (K + 1), ((p : ℝ) ^ (-s)) ^ j ≤ 1 + 1 / (s - 1) := by
    intro K
    have hprod_sum : ∏ p ∈ P, ∑ j ∈ Finset.range (K + 1), ((p : ℝ) ^ (-s)) ^ j =
        ∑ e : (∀ _ : P, Finset.range (K + 1)), ∏ p : P, (((p : ℕ) : ℝ) ^ (-s)) ^ (e p : ℕ) := by
      rw [← Finset.prod_coe_sort P]
      have hinner : ∀ p : P, ∑ j ∈ Finset.range (K + 1), (((p : ℕ) : ℝ) ^ (-s)) ^ j =
          ∑ j : Finset.range (K + 1), (((p : ℕ) : ℝ) ^ (-s)) ^ (j : ℕ) :=
        fun p => (Finset.sum_coe_sort (Finset.range (K + 1)) _).symm
      simp_rw [hinner]
      exact Fintype.prod_sum (fun (p : P) (j : Finset.range (K + 1)) => (((p : ℕ) : ℝ) ^ (-s)) ^ (j : ℕ))
    rw [hprod_sum]
    -- Map `e : P → Finset.range (K + 1)` to `n = ∏ p : P, p ^ e p`
    let toNat : (∀ p : P, Finset.range (K + 1)) → ℕ := fun e => ∏ p : P, (p : ℕ) ^ (e p : ℕ)
    have hpos : ∀ e, 1 ≤ toNat e := fun e => by
      dsimp only [toNat]
      exact Finset.prod_pos fun (p : P) _ => pow_pos (hP p.1 p.2).pos _
    have hinj : Function.Injective toNat := by
      intro e₁ e₂ heq
      funext p
      apply Subtype.ext
      have hfac := congrArg (fun n : ℕ => n.factorization (p : ℕ)) heq
      have hval : ∀ e : (∀ q : P, Finset.range (K + 1)),
          (toNat e).factorization (p : ℕ) = (e p : ℕ) := by
        intro e
        dsimp only [toNat]
        rw [Nat.factorization_prod (fun q _ => pow_ne_zero _ (hP q.1 q.2).ne_zero)]
        have hfs : ∀ (S : Finset P) (g : P → ℕ →₀ ℕ), (∑ q ∈ S, g q) (p : ℕ) = ∑ q ∈ S, g q (p : ℕ) := by
          intro S g
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a s ha _ => simp [Finset.sum_insert ha]
        rw [hfs]
        rw [Finset.sum_eq_single p]
        · rw [Nat.factorization_pow, Finsupp.smul_apply, (hP p.1 p.2).factorization_self, smul_eq_mul, mul_one]
        · intro q _ hqp
          have hne : (q : ℕ) ≠ (p : ℕ) := fun h => hqp (Subtype.ext h)
          rw [Nat.factorization_pow, Finsupp.smul_apply, (hP q.1 q.2).factorization,
            Finsupp.single_eq_of_ne hne.symm, smul_zero]
        · intro h; exact absurd (Finset.mem_univ p) h
      rw [hval e₁, hval e₂] at hfac
      exact hfac
    have hterm : ∀ e, ∏ p : P, (((p : ℕ) : ℝ) ^ (-s)) ^ (e p : ℕ) = (toNat e : ℝ) ^ (-s) := by
      intro e
      dsimp only [toNat]
      rw [Nat.cast_prod, ← Real.finsetProd_rpow _ _ (fun q _ => by positivity)]
      refine Finset.prod_congr rfl fun q _ => ?_
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
    simp_rw [hterm]
    set S := (Finset.univ : Finset (∀ p : P, Finset.range (K + 1))).image toNat
    set Nmax := S.sup id
    have hsub : S ⊆ Finset.Icc 1 Nmax := by
      intro n hn
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_Icc.mpr ⟨hpos e, Finset.le_sup (f := id) hn⟩
    calc ∑ e : (∀ p : P, Finset.range (K + 1)), (toNat e : ℝ) ^ (-s)
        = ∑ n ∈ S, (n : ℝ) ^ (-s) :=
          (Finset.sum_image (f := fun n : ℕ => (n : ℝ) ^ (-s)) (fun _ _ _ _ h => hinj h)).symm
      _ ≤ ∑ n ∈ Finset.Icc 1 Nmax, (n : ℝ) ^ (-s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
      _ ≤ 1 + 1 / (s - 1) := sum_rpow_neg_Icc_le hs Nmax
  -- Take limit `K → ∞`
  have htend : Filter.Tendsto
      (fun K : ℕ => ∏ p ∈ P, ∑ j ∈ Finset.range (K + 1), ((p : ℝ) ^ (-s)) ^ j)
      Filter.atTop (nhds (∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹)) := by
    have hpt : ∀ p ∈ P, Filter.Tendsto
        (fun K : ℕ => ∑ j ∈ Finset.range (K + 1), ((p : ℝ) ^ (-s)) ^ j)
        Filter.atTop (nhds ((1 - (p : ℝ) ^ (-s))⁻¹)) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
      have hps_pos : 0 < (p : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by linarith only [hp2]) _
      have hps_lt1 : (p : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by linarith only [hp2]) (by linarith only [hs0])
      have hg := hasSum_geometric_of_lt_one hps_pos.le hps_lt1
      exact hg.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    clear hfin hP
    induction P using Finset.induction_on with
    | empty => simp
    | @insert a Q ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hpt a (Finset.mem_insert_self a Q)).mul
        (ih fun p hp => hpt p (Finset.mem_insert_of_mem hp))
  exact le_of_tendsto htend (Filter.Eventually.of_forall hfin)

/-- **Elementary Mertens upper bound (proved, zero external premises):**
`∑_{p ≤ M} 1/p ≤ e * log (1 + log M)` for `M ≥ 2`. -/
theorem sum_inv_primes_le {M : ℕ} (hM : 2 ≤ M) :
    ∑ p ∈ (Finset.Icc 2 M).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.exp 1 * Real.log (1 + Real.log M) := by
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hLpos : 0 < Real.log M := Real.log_pos (by linarith only [hM2])
  set s : ℝ := 1 + 1 / Real.log M with hs_def
  have hs1 : 1 < s := by rw [hs_def]; linarith [div_pos one_pos hLpos]
  set P := (Finset.Icc 2 M).filter Nat.Prime
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  -- Step 1: for `p ≤ M`, `1/p ≤ e * p^{-s}`
  have hstep1 : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ Real.exp 1 * ∑ p ∈ P, (p : ℝ) ^ (-s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hpI := (Finset.mem_filter.mp hp).1
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hpI).1
    have hpM : (p : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hpI).2
    have hp0 : (0 : ℝ) < (p : ℝ) := by linarith only [hp2]
    have hlogp : Real.log p ≤ Real.log M := Real.log_le_log hp0 hpM
    have hpe : (p : ℝ) ^ (1 / Real.log M) ≤ Real.exp 1 := by
      rw [Real.rpow_def_of_pos hp0]
      exact Real.exp_le_exp.mpr (by rw [mul_one_div, div_le_one hLpos]; exact hlogp)
    have hrew : (p : ℝ) ^ (-s) = (1 / (p : ℝ)) * ((p : ℝ) ^ (1 / Real.log M))⁻¹ := by
      rw [hs_def, neg_add, Real.rpow_add hp0, Real.rpow_neg_one, Real.rpow_neg hp0.le, ← one_div (p : ℝ)]
    rw [hrew]
    have hpos_pow : 0 < (p : ℝ) ^ (1 / Real.log M) := Real.rpow_pos_of_pos hp0 _
    have hinv : 1 ≤ Real.exp 1 * ((p : ℝ) ^ (1 / Real.log M))⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div hpos_pow]; exact hpe
    calc (1 : ℝ) / (p : ℝ) = ((1 : ℝ) / (p : ℝ)) * 1 := (mul_one _).symm
      _ ≤ ((1 : ℝ) / (p : ℝ)) * (Real.exp 1 * ((p : ℝ) ^ (1 / Real.log M))⁻¹) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = Real.exp 1 * (1 / (p : ℝ) * ((p : ℝ) ^ (1 / Real.log M))⁻¹) := by ring
  -- Step 2: `p^{-s} ≤ -log(1 - p^{-s}) = log((1 - p^{-s})⁻¹)`
  have hstep2 : ∑ p ∈ P, (p : ℝ) ^ (-s) ≤ Real.log (∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹) := by
    have hpos_fac : ∀ p ∈ P, 0 < (1 - (p : ℝ) ^ (-s))⁻¹ := fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
      have hlt : (p : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by linarith only [hp2]) (by linarith only [hs1])
      exact inv_pos.mpr (by linarith only [hlt])
    rw [Real.log_prod fun p hp => (hpos_fac p hp).ne']
    refine Finset.sum_le_sum fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
    have hlt : (p : ℝ) ^ (-s) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by linarith only [hp2]) (by linarith only [hs1])
    rw [Real.log_inv]
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 - (p : ℝ) ^ (-s) by linarith only [hlt])
    linarith only [h1]
  -- Step 3: `∏ (1 - p^{-s})⁻¹ ≤ 1 + 1/(s - 1) = 1 + log M`
  have hstep3 : Real.log (∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹) ≤ Real.log (1 + Real.log M) := by
    have hprod_pos : 0 < ∏ p ∈ P, (1 - (p : ℝ) ^ (-s))⁻¹ := Finset.prod_pos fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
      have hlt : (p : ℝ) ^ (-s) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by linarith only [hp2]) (by linarith only [hs1])
      exact inv_pos.mpr (by linarith only [hlt])
    have hle := prod_inv_one_sub_rpow_le hs1 P hP
    have hs_sub : 1 / (s - 1) = Real.log M := by
      rw [hs_def]; simp
    rw [hs_sub] at hle
    exact Real.log_le_log hprod_pos hle
  exact le_trans hstep1 (mul_le_mul_of_nonneg_left (le_trans hstep2 hstep3) (Real.exp_pos 1).le)

/-! ### Even-depth Bonferroni upper sieve for `RoughAbove w` -/

/-- Primes at most `w`. -/
noncomputable def primesW (w : ℝ) : Finset ℕ :=
  (Finset.range (⌊w⌋₊ + 1)).filter Nat.Prime

/-- Even-depth (`≤ 2 * h`) Bonferroni upper sieve weight for `RoughAbove w`. -/
noncomputable def bonfUpper (w : ℝ) (h : ℕ) (n : ℕ) : ℝ :=
  ∑ S ∈ (primesW w).powerset.filter (fun S => S.card ≤ 2 * h),
    if (∏ p ∈ S, p) ∣ n then (-1 : ℝ) ^ S.card else 0

/-- Odd-depth (`= 2 * h + 1`) Bonferroni gap weight for `RoughAbove w`. -/
noncomputable def bonfGap (w : ℝ) (h : ℕ) (n : ℕ) : ℝ :=
  ∑ S ∈ (primesW w).powerset.filter (fun S => S.card = 2 * h + 1),
    if (∏ p ∈ S, p) ∣ n then (1 : ℝ) else 0

private theorem alternating_choose_sum (K m : ℕ) (hK : 1 ≤ K) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (Nat.choose K j : ℝ) =
      (-1 : ℝ) ^ m * (Nat.choose (K - 1) m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hpascal : Nat.choose K (m + 1) = Nat.choose (K - 1) m + Nat.choose (K - 1) (m + 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK
      simpa [Nat.add_sub_cancel] using Nat.choose_succ_succ k m
    rw [hpascal, Nat.cast_add, pow_succ]
    ring

private theorem prod_primes_dvd_iff_subset {w : ℝ} {n : ℕ} (hn : 1 ≤ n)
    {S : Finset ℕ} (hS : S ⊆ primesW w) :
    (∏ p ∈ S, p) ∣ n ↔ S ⊆ n.primeFactors ∩ primesW w := by
  constructor
  · intro hdvd p hp
    have hpW := hS hp
    have hpr : p.Prime := (Finset.mem_filter.mp hpW).2
    have hpn : p ∣ n := (Finset.dvd_prod_of_mem _ hp).trans hdvd
    exact Finset.mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpn, by omega⟩, hpW⟩
  · intro hsub
    exact Finset.prod_primes_dvd n
      (fun p hp => ((Finset.mem_filter.mp (hS hp)).2).prime)
      (fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_inter.mp (hsub hp)).1)

private theorem roughAbove_iff_inter_empty {w : ℝ} (hw : 0 ≤ w) {n : ℕ} :
    RoughAbove w n ↔ n.primeFactors ∩ primesW w = ∅ := by
  unfold RoughAbove primesW
  constructor
  · intro h
    ext p
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false,
      not_and]
    intro hpf hlt _
    have hgt := h p hpf
    have hle : (p : ℝ) ≤ w := le_trans (by exact_mod_cast Nat.lt_succ_iff.mp hlt) (Nat.floor_le hw)
    linarith only [hgt, hle]
  · intro h p hpf
    by_contra hle
    push Not at hle
    have hmem : p ∈ n.primeFactors ∩ (Finset.range (⌊w⌋₊ + 1)).filter Nat.Prime :=
      Finset.mem_inter.mpr ⟨hpf, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_floor hle)), Nat.prime_of_mem_primeFactors hpf⟩⟩
    rw [h] at hmem
    exact Finset.notMem_empty p hmem

open Classical in
/-- Pointwise Bonferroni sandwich for `RoughAbove w`:
`0 ≤ bonfUpper w h n - 1_{RoughAbove w n} ≤ bonfGap w h n` for every `n ≥ 1`, `w ≥ 0`. -/
theorem bonfUpper_sandwich {w : ℝ} (hw : 0 ≤ w) (h : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ bonfUpper w h n - (if RoughAbove w n then 1 else 0) ∧
      bonfUpper w h n - (if RoughAbove w n then 1 else 0) ≤ bonfGap w h n := by
  set A := n.primeFactors ∩ primesW w with hA
  have hA_sub : A ⊆ primesW w := Finset.inter_subset_right
  -- Rewrite `bonfUpper` as sum over subsets of `A` of cardinality `≤ 2 * h`
  have hU_eq : bonfUpper w h n =
      ∑ j ∈ Finset.range (2 * h + 1), (-1 : ℝ) ^ j * (Nat.choose A.card j : ℝ) := by
    unfold bonfUpper
    rw [← Finset.sum_filter]
    have hfilt : ((primesW w).powerset.filter (fun S => S.card ≤ 2 * h)).filter
        (fun S => (∏ p ∈ S, p) ∣ n) = A.powerset.filter (fun S => S.card ≤ 2 * h) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hSW, hcard⟩, hdvd⟩
        exact ⟨(prod_primes_dvd_iff_subset hn hSW).mp hdvd, hcard⟩
      · rintro ⟨hSA, hcard⟩
        have hSW := hSA.trans hA_sub
        exact ⟨⟨hSW, hcard⟩, (prod_primes_dvd_iff_subset hn hSW).mpr hSA⟩
    rw [hfilt]
    have hpart : A.powerset.filter (fun S => S.card ≤ 2 * h) =
        (Finset.range (2 * h + 1)).biUnion (fun j => A.powersetCard j) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      constructor
      · rintro ⟨hSA, hle⟩; exact ⟨S.card, by omega, hSA, rfl⟩
      · rintro ⟨j, hj, hSA, rfl⟩; exact ⟨hSA, by omega⟩
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hc : ∀ S ∈ A.powersetCard j, (-1 : ℝ) ^ S.card = (-1 : ℝ) ^ j :=
        fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
    · intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro S h1 h2
      exact hij ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
  have hG_eq : bonfGap w h n = (Nat.choose A.card (2 * h + 1) : ℝ) := by
    unfold bonfGap
    rw [← Finset.sum_filter]
    have hfilt : ((primesW w).powerset.filter (fun S => S.card = 2 * h + 1)).filter
        (fun S => (∏ p ∈ S, p) ∣ n) = A.powersetCard (2 * h + 1) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hSW, hcard⟩, hdvd⟩
        exact ⟨(prod_primes_dvd_iff_subset hn hSW).mp hdvd, hcard⟩
      · rintro ⟨hSA, hcard⟩
        have hSW := hSA.trans hA_sub
        exact ⟨⟨hSW, hcard⟩, (prod_primes_dvd_iff_subset hn hSW).mpr hSA⟩
    rw [hfilt, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]
  rw [hU_eq, hG_eq]
  by_cases hrough : RoughAbove w n
  · have hAempty : A = ∅ := (roughAbove_iff_inter_empty hw).mp hrough
    have hcard0 : A.card = 0 := by rw [hAempty, Finset.card_empty]
    simp only [hrough, ↓reduceIte, hcard0]
    have hsum1 : ∑ j ∈ Finset.range (2 * h + 1), (-1 : ℝ) ^ j * (Nat.choose 0 j : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        simp
      · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
    rw [hsum1, sub_self]
    exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · have hAne : A ≠ ∅ := fun h0 => hrough ((roughAbove_iff_inter_empty hw).mpr h0)
    have hK1 : 1 ≤ A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hAne)
    simp only [hrough, ↓reduceIte, sub_zero]
    rw [alternating_choose_sum A.card (2 * h) hK1]
    have heven : (-1 : ℝ) ^ (2 * h) = 1 := by rw [pow_mul]; norm_num
    rw [heven, one_mul]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hle : Nat.choose (A.card - 1) (2 * h) ≤ Nat.choose A.card (2 * h + 1) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hK1
      rw [hk, Nat.add_sub_cancel, Nat.choose_succ_succ]
      omega
    exact_mod_cast hle

/-- Symmetric polynomial bound: `∑_{|S| = r, S ⊆ P} (∏_{p ∈ S} p)⁻¹ ≤ (∑_{p ∈ P} p⁻¹)^r / r!`. -/
theorem sum_inv_powersetCard_le (P : Finset ℕ) (r : ℕ) :
    ∑ S ∈ P.powersetCard r, (1 : ℝ) / (∏ p ∈ S, (p : ℝ)) ≤
      (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ r / (r.factorial : ℝ) := by
  have hrpos : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  rw [le_div_iff₀ hrpos]
  have hexp' : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ r =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin r => P), ∏ i : Fin r, (1 : ℝ) / (f i : ℝ) := by
    calc (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) ^ r
        = ∏ _i : Fin r, ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by simp
      _ = ∑ f ∈ Fintype.piFinset (fun _ : Fin r => P), ∏ i : Fin r, (1 : ℝ) / (f i : ℝ) :=
          Finset.prod_univ_sum (t := fun _ : Fin r => P) (f := fun _ p => (1 : ℝ) / (p : ℝ))
  -- Keep only injective tuples `f` (whose image has cardinality `r` and is in `P.powersetCard r`)
  set allTup := Fintype.piFinset (fun _ : Fin r => P)
  set injTup := allTup.filter (fun f => Function.Injective f)
  have hsub_sum : ∑ f ∈ injTup, ∏ i : Fin r, (1 : ℝ) / (f i : ℝ) ≤
      ∑ f ∈ allTup, ∏ i : Fin r, (1 : ℝ) / (f i : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
      Finset.prod_nonneg fun _ _ => by positivity
  -- Group `injTup` by `S = Finset.univ.image f ∈ P.powersetCard r`
  have hmaps : ∀ f ∈ injTup, Finset.univ.image f ∈ P.powersetCard r := by
    intro f hf
    obtain ⟨hfP, hfinj⟩ := Finset.mem_filter.mp hf
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact Fintype.mem_piFinset.mp hfP i
    · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hfib : ∑ f ∈ injTup, ∏ i : Fin r, (1 : ℝ) / (f i : ℝ) =
      ∑ S ∈ P.powersetCard r, ∑ f ∈ injTup.filter (fun f => Finset.univ.image f = S),
        ∏ i : Fin r, (1 : ℝ) / (f i : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  -- Each fiber over `S ∈ P.powersetCard r` has size `r!` and constant summand `1 / ∏ p ∈ S, p`
  have hfiber_eq : ∀ S ∈ P.powersetCard r,
      ∑ f ∈ injTup.filter (fun f => Finset.univ.image f = S), ∏ i : Fin r, (1 : ℝ) / (f i : ℝ) =
        (r.factorial : ℝ) * ((1 : ℝ) / ∏ p ∈ S, (p : ℝ)) := by
    intro S hS
    obtain ⟨hSP, hScard⟩ := Finset.mem_powersetCard.mp hS
    have hval : ∀ f ∈ injTup.filter (fun f => Finset.univ.image f = S),
        ∏ i : Fin r, (1 : ℝ) / (f i : ℝ) = (1 : ℝ) / ∏ p ∈ S, (p : ℝ) := by
      intro f hf
      obtain ⟨hfinj_mem, himg⟩ := Finset.mem_filter.mp hf
      have hfinj : Function.Injective f := (Finset.mem_filter.mp hfinj_mem).2
      rw [← himg, Finset.prod_image (fun _ _ _ _ h => hfinj h), Finset.prod_div_distrib,
        Finset.prod_const_one]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Cardinality of `{f : Fin r → P | f injective ∧ image f = S}` equals `|Equiv (Fin r) S| = r!`
    have hcard_eq : (injTup.filter (fun f => Finset.univ.image f = S)).card =
        Fintype.card (Fin r ≃ S) := by
      rw [← Finset.card_univ]
      refine Finset.card_nbij (fun f =>
        if h : f ∈ injTup.filter (fun f => Finset.univ.image f = S) then
          Equiv.ofBijective (fun i => ⟨f i, by
            rw [← (Finset.mem_filter.mp h).2]
            exact Finset.mem_image_of_mem f (Finset.mem_univ i)⟩) ⟨
            fun i j hij => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2 (congrArg Subtype.val hij),
            fun ⟨x, hx⟩ => by
              rw [← (Finset.mem_filter.mp h).2] at hx
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
              exact ⟨i, Subtype.ext hi⟩⟩
        else (Equiv.refl _).trans (Fintype.equivOfCardEq (by simp [hScard]))) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro f₁ hf₁ f₂ hf₂ heq
        simp only [Finset.mem_coe] at hf₁ hf₂
        simp only [hf₁, hf₂, ↓reduceDIte] at heq
        funext i
        have := congrArg (fun e : Fin r ≃ S => (e i : ℕ)) heq
        exact this
      · intro e _
        let f : Fin r → ℕ := fun i => (e i : ℕ)
        have hf_mem : f ∈ injTup.filter (fun f => Finset.univ.image f = S) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
            hSP (e i).2, fun i j hij => e.injective (Subtype.ext hij)⟩, ?_⟩
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
          constructor
          · rintro ⟨i, rfl⟩; exact (e i).2
          · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
        refine ⟨f, hf_mem, ?_⟩
        simp only [hf_mem, ↓reduceDIte]
        ext i; rfl
    rw [hcard_eq, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hScard])),
      Fintype.card_fin]
  have hL : (∑ S ∈ P.powersetCard r, (1 : ℝ) / ∏ p ∈ S, (p : ℝ)) * (r.factorial : ℝ) =
      ∑ f ∈ injTup, ∏ i : Fin r, (1 : ℝ) / (f i : ℝ) := by
    rw [hfib, Finset.sum_congr rfl hfiber_eq, ← Finset.mul_sum, mul_comm]
  rw [hL, hexp']
  exact hsub_sum

/-! ### 1D arithmetic progression discrepancy and coprime count in `Ico A B` -/

/-- Number of `n ∈ Ico A B` with `n ≡ r₀ [MOD d]` is within `1` of `(B - A) / d`. -/
theorem abs_card_Ico_modEq_sub_le (A B d r₀ : ℕ) (hd : 0 < d) :
    |(((Finset.Ico A B).filter (fun n => n ≡ r₀ [MOD d])).card : ℝ) - ((B - A : ℕ) : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  by_cases hAB : A ≤ B
  · -- Partition `Ico A B` into `q = (B - A) / d` complete blocks of length `d` plus remainder `< d`.
    set q := (B - A) / d
    set rem := (B - A) % d
    have hdiv : d * q + rem = B - A := Nat.div_add_mod (B - A) d
    have hrem_lt : rem < d := Nat.mod_lt (B - A) hd
    -- Count in any block `Ico X (X + d)` is exactly `1`
    have hblock : ∀ X : ℕ, ((Finset.Ico X (X + d)).filter (fun n => n ≡ r₀ [MOD d])).card = 1 := by
      intro X
      set m := X + (r₀ + d - X % d) % d
      have hm_lt : (r₀ + d - X % d) % d < d := Nat.mod_lt _ hd
      have hm_mem : m ∈ (Finset.Ico X (X + d)).filter (fun n => n ≡ r₀ [MOD d]) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
        dsimp only [Nat.ModEq, m]
        have hXlt : X % d < d := Nat.mod_lt X hd
        calc (X + (r₀ + d - X % d) % d) % d
            = (X % d + (r₀ + d - X % d) % d % d) % d := Nat.add_mod _ _ _
          _ = (X % d + (r₀ + d - X % d) % d) % d := by rw [Nat.mod_mod]
          _ = (X % d % d + (r₀ + d - X % d) % d) % d := by rw [Nat.mod_mod]
          _ = (X % d + (r₀ + d - X % d)) % d := (Nat.add_mod _ _ _).symm
          _ = (r₀ + d) % d := by congr 1; omega
          _ = r₀ % d := Nat.add_mod_right r₀ d
      rw [Finset.card_eq_one]
      refine ⟨m, ?_⟩
      ext n
      simp only [Finset.mem_singleton]
      constructor
      · intro hn
        have hnI := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
        have hnm : n ≡ m [MOD d] := (Finset.mem_filter.mp hn).2.trans (Finset.mem_filter.mp hm_mem).2.symm
        have hmI := Finset.mem_Ico.mp (Finset.mem_filter.mp hm_mem).1
        have hmod : (n - X) % d = (m - X) % d := by
          have h1 : (X + (n - X)) % d = (X + (m - X)) % d := by
            rwa [Nat.add_sub_of_le hnI.1, Nat.add_sub_of_le hmI.1]
          have h2 : n - X ≡ m - X [MOD d] := Nat.ModEq.add_left_cancel' X h1
          exact h2
        rw [Nat.mod_eq_of_lt (by omega : n - X < d), Nat.mod_eq_of_lt (by omega : m - X < d)] at hmod
        omega
      · rintro rfl; exact hm_mem
    -- Count in `Ico A (A + d * q)` is `q`
    have hmain : ((Finset.Ico A (A + d * q)).filter (fun n => n ≡ r₀ [MOD d])).card = q := by
      induction q with
      | zero => simp
      | succ k ih =>
        have hsplit : Finset.Ico A (A + d * (k + 1)) =
            Finset.Ico A (A + d * k) ∪ Finset.Ico (A + d * k) (A + d * k + d) := by
          ext n; simp only [Finset.mem_Ico, Finset.mem_union]
          have : d * (k + 1) = d * k + d := by ring
          omega
        have hdisj : Disjoint (Finset.Ico A (A + d * k)) (Finset.Ico (A + d * k) (A + d * k + d)) := by
          rw [Finset.disjoint_left]; intro n h1 h2
          simp only [Finset.mem_Ico] at h1 h2; omega
        rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint
          (Finset.disjoint_filter_filter hdisj), ih, hblock]
    -- Remainder block `Ico (A + d * q) B` has at most `1` element in the residue class
    have hrem_card : ((Finset.Ico (A + d * q) B).filter (fun n => n ≡ r₀ [MOD d])).card ≤ 1 := by
      have hsub : Finset.Ico (A + d * q) B ⊆ Finset.Ico (A + d * q) (A + d * q + d) := by
        intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
      exact (Finset.card_le_card (Finset.filter_subset_filter _ hsub)).trans (le_of_eq (hblock _))
    have hfull : Finset.Ico A B = Finset.Ico A (A + d * q) ∪ Finset.Ico (A + d * q) B := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    have hdisj2 : Disjoint (Finset.Ico A (A + d * q)) (Finset.Ico (A + d * q) B) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      simp only [Finset.mem_Ico] at h1 h2; omega
    have htot : ((Finset.Ico A B).filter (fun n => n ≡ r₀ [MOD d])).card =
        q + ((Finset.Ico (A + d * q) B).filter (fun n => n ≡ r₀ [MOD d])).card := by
      rw [hfull, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisj2), hmain]
    have hBA : ((B - A : ℕ) : ℝ) / (d : ℝ) = (q : ℝ) + (rem : ℝ) / (d : ℝ) := by
      have hcast : ((B - A : ℕ) : ℝ) = (d : ℝ) * (q : ℝ) + (rem : ℝ) := by exact_mod_cast hdiv.symm
      rw [hcast]; field_simp
    have hrem0 : 0 ≤ (rem : ℝ) / (d : ℝ) := by positivity
    have hrem1 : (rem : ℝ) / (d : ℝ) < 1 := (div_lt_one hdR).mpr (by exact_mod_cast hrem_lt)
    rw [htot, Nat.cast_add, hBA]
    set c := (((Finset.Ico (A + d * q) B).filter (fun n => n ≡ r₀ [MOD d])).card : ℝ)
    have hc0 : 0 ≤ c := Nat.cast_nonneg _
    have hc1 : c ≤ 1 := by simpa [c] using (Nat.cast_le (α := ℝ)).mpr hrem_card
    rw [abs_le]
    constructor <;> linarith only [hrem0, hrem1, hc0, hc1]
  · have h0 : B - A = 0 := by omega
    have hemp : Finset.Ico A B = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, h0]; simp

/-- Helper: `∑_{g ∣ n} μ(g) = [n = 1]` as an integer sum. -/
private theorem sum_moebius_divisors_eq (n : ℕ) :
    ∑ g ∈ n.divisors, (μ g : ℤ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  refine Finset.sum_nbij' (fun g => (g, n / g)) (fun x => x.1) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    have hgd := Nat.mem_divisors.mp hg
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hgd.1, hgd.2⟩
  · intro x hx
    have hxd := Nat.mem_divisorsAntidiagonal.mp hx
    exact Nat.mem_divisors.mpr ⟨⟨x.2, hxd.1.symm⟩, hxd.2⟩
  · intro _ _; rfl
  · intro x hx
    have hxd := Nat.mem_divisorsAntidiagonal.mp hx
    have hx1 : 0 < x.1 := Nat.pos_of_ne_zero fun h0 => hxd.2 (by rw [← hxd.1, h0, zero_mul])
    exact Prod.ext rfl (by rw [← hxd.1, Nat.mul_div_cancel_left _ hx1])
  · intro g hg
    have hgd := Nat.mem_divisors.mp hg
    have hgpos : 0 < g := Nat.pos_of_ne_zero fun h0 => hgd.2 (by rw [h0, zero_dvd_iff] at hgd; exact hgd.1)
    have hq0 : n / g ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hgd.2) hgd.1) hgpos).ne'
    simp [ArithmeticFunction.zeta_apply, hq0]

/-- Möbius inversion identity `∑_{g ∣ d} μ(g) / g = φ(d) / d` for `d ≥ 1`. -/
private theorem sum_moebius_div_eq_totient_div {d : ℕ} (hd : 0 < d) :
    ∑ g ∈ d.divisors, (μ g : ℝ) / (g : ℝ) = (Nat.totient d : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [eq_div_iff hdR.ne']
  have h1 : (∑ g ∈ d.divisors, (μ g : ℝ) / (g : ℝ)) * (d : ℝ) =
      ∑ g ∈ d.divisors, (μ g : ℝ) * ((d / g : ℕ) : ℝ) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g hg => ?_
    have hgd := Nat.mem_divisors.mp hg
    have hg0 : g ≠ 0 := fun h0 => hgd.2 (by rw [h0, zero_dvd_iff] at hgd; exact hgd.1)
    have hmul : (g : ℝ) * ((d / g : ℕ) : ℝ) = (d : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hgd.1
    have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg0
    field_simp
    rw [← hmul]; ring
  rw [h1]
  have htot : ∑ g ∈ d.divisors, (μ g : ℤ) * ((d / g : ℕ) : ℤ) = (Nat.totient d : ℤ) := by
    have h2 : ∑ g ∈ d.divisors, (μ g : ℤ) * ((d / g : ℕ) : ℤ) =
        ∑ g ∈ d.divisors, ∑ k ∈ (d / g).divisors, (μ g : ℤ) * (Nat.totient k : ℤ) := by
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      exact_mod_cast (Nat.sum_totient (d / g)).symm
    rw [h2]
    have hswap : ∑ g ∈ d.divisors, ∑ k ∈ (d / g).divisors, (μ g : ℤ) * (Nat.totient k : ℤ) =
        ∑ k ∈ d.divisors, (Nat.totient k : ℤ) * ∑ g ∈ (d / k).divisors, (μ g : ℤ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij' (fun p => ⟨p.2, p.1⟩) (fun p => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      · intro ⟨g, k⟩ hp
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
        have hkgd : k * g ∣ d := by
          obtain ⟨q, hq⟩ := hp.2.1
          have hgq := Nat.mul_div_cancel' hp.1.1
          exact ⟨q, by rw [← hgq, hq]; ring⟩
        have hkd : k ∣ d := dvd_trans (dvd_mul_right k g) hkgd
        have hk0 : k ≠ 0 := fun h0 => hp.1.2 (by rw [h0, zero_dvd_iff] at hkd; exact hkd)
        refine ⟨⟨hkd, hp.1.2⟩, ⟨?_, ?_⟩⟩
        · obtain ⟨q, hq⟩ := hkgd
          exact ⟨q, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk0)
            (by rw [Nat.mul_div_cancel' hkd, hq]; ring)⟩
        · exact (Nat.div_pos (Nat.le_of_dvd hd hkd) (Nat.pos_of_ne_zero hk0)).ne'
      · intro ⟨k, g⟩ hp
        simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
        have hkgd : k * g ∣ d := by
          obtain ⟨q, hq⟩ := hp.2.1
          have hkq := Nat.mul_div_cancel' hp.1.1
          exact ⟨q, by rw [← hkq, hq]; ring⟩
        have hgd : g ∣ d := dvd_trans (dvd_mul_left g k) hkgd
        have hg0 : g ≠ 0 := fun h0 => hp.1.2 (by rw [h0, zero_dvd_iff] at hgd; exact hgd)
        refine ⟨⟨hgd, hp.1.2⟩, ⟨?_, ?_⟩⟩
        · obtain ⟨q, hq⟩ := hkgd
          exact ⟨q, Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg0)
            (by rw [Nat.mul_div_cancel' hgd, hq]; ring)⟩
        · exact (Nat.div_pos (Nat.le_of_dvd hd hgd) (Nat.pos_of_ne_zero hg0)).ne'
      · intro ⟨_, _⟩ _; rfl
      · intro ⟨_, _⟩ _; rfl
      · intro ⟨_, _⟩ _; exact mul_comm _ _
    rw [hswap]
    have hsum1 : ∑ k ∈ d.divisors, (Nat.totient k : ℤ) * ∑ g ∈ (d / k).divisors, (μ g : ℤ) =
        ∑ k ∈ d.divisors, (Nat.totient k : ℤ) * (if d / k = 1 then 1 else 0) :=
      Finset.sum_congr rfl fun k _ => by rw [sum_moebius_divisors_eq]
    rw [hsum1, Finset.sum_eq_single d]
    · simp [Nat.div_self hd]
    · intro k hk hkd
      have hdiv_ne : d / k ≠ 1 := by
        intro h1
        have hkdvd := (Nat.mem_divisors.mp hk).1
        have := Nat.mul_div_cancel' hkdvd
        rw [h1, mul_one] at this
        exact hkd this
      simp [hdiv_ne]
    · intro h; exact absurd (Nat.mem_divisors.mpr ⟨dvd_refl d, hd.ne'⟩) h
  have hR : ((∑ g ∈ d.divisors, (μ g : ℤ) * ((d / g : ℕ) : ℤ) : ℤ) : ℝ) = ((Nat.totient d : ℤ) : ℝ) :=
    congrArg Int.cast htot
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using hR

/-- Number of `n ∈ Ico A B` coprime to `d` is within `τ(d)` of `(B - A) * φ(d) / d`. -/
theorem abs_card_Ico_coprime_sub_le (A B d : ℕ) (hd : 0 < d) :
    |(((Finset.Ico A B).filter (fun n => n.Coprime d)).card : ℝ) -
      ((B - A : ℕ) : ℝ) * ((Nat.totient d : ℝ) / (d : ℝ))| ≤ tau d := by
  have hcop_eq : (((Finset.Ico A B).filter (fun n => n.Coprime d)).card : ℝ) =
      ∑ g ∈ d.divisors, (μ g : ℝ) * (((Finset.Ico A B).filter (fun n => g ∣ n)).card : ℝ) := by
    have hpt : ∀ n : ℕ, (if n.Coprime d then (1 : ℝ) else 0) =
        ∑ g ∈ d.divisors, if g ∣ n then (μ g : ℝ) else 0 := by
      intro n
      have hgcd := sum_moebius_divisors_eq (Nat.gcd n d)
      have hgcdR : ∑ g ∈ (Nat.gcd n d).divisors, (μ g : ℝ) = if n.Coprime d then 1 else 0 := by
        have hR := congrArg (Int.cast (R := ℝ)) hgcd
        change _ = if Nat.gcd n d = 1 then (1 : ℝ) else 0
        simpa only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero] using hR
      rw [← hgcdR, ← Finset.sum_filter]
      congr 1
      ext g
      simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      have hgcd0 : Nat.gcd n d ≠ 0 := (Nat.gcd_pos_of_pos_right n hd).ne'
      have hd0 : d ≠ 0 := hd.ne'
      tauto
    calc (((Finset.Ico A B).filter (fun n => n.Coprime d)).card : ℝ)
        = ∑ n ∈ Finset.Ico A B, if n.Coprime d then (1 : ℝ) else 0 := by
          rw [Finset.sum_boole]
      _ = ∑ n ∈ Finset.Ico A B, ∑ g ∈ d.divisors, if g ∣ n then (μ g : ℝ) else 0 :=
          Finset.sum_congr rfl fun n _ => hpt n
      _ = ∑ g ∈ d.divisors, ∑ n ∈ Finset.Ico A B, if g ∣ n then (μ g : ℝ) else 0 := Finset.sum_comm
      _ = ∑ g ∈ d.divisors, (μ g : ℝ) * (((Finset.Ico A B).filter (fun n => g ∣ n)).card : ℝ) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hcop_eq, ← sum_moebius_div_eq_totient_div hd, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ g ∈ d.divisors, ((μ g : ℝ) * (((Finset.Ico A B).filter (fun n => g ∣ n)).card : ℝ) -
          ((B - A : ℕ) : ℝ) * ((μ g : ℝ) / (g : ℝ)))|
      ≤ ∑ g ∈ d.divisors, |(μ g : ℝ) * (((Finset.Ico A B).filter (fun n => g ∣ n)).card : ℝ) -
          ((B - A : ℕ) : ℝ) * ((μ g : ℝ) / (g : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g ∈ d.divisors, (1 : ℝ) := by
        refine Finset.sum_le_sum fun g hg => ?_
        have hgd := Nat.mem_divisors.mp hg
        have hgpos : 0 < g := Nat.pos_of_ne_zero fun h0 => hgd.2 (by rw [h0, zero_dvd_iff] at hgd; exact hgd.1)
        have hrew : (μ g : ℝ) * (((Finset.Ico A B).filter (fun n => g ∣ n)).card : ℝ) -
              ((B - A : ℕ) : ℝ) * ((μ g : ℝ) / (g : ℝ)) =
            (μ g : ℝ) * ((((Finset.Ico A B).filter (fun n => n ≡ 0 [MOD g])).card : ℝ) -
              ((B - A : ℕ) : ℝ) / (g : ℝ)) := by
          have hfilt : (Finset.Ico A B).filter (fun n => g ∣ n) =
              (Finset.Ico A B).filter (fun n => n ≡ 0 [MOD g]) :=
            Finset.filter_congr fun n _ => by simp [Nat.ModEq, Nat.dvd_iff_mod_eq_zero]
          rw [hfilt]; ring
        rw [hrew, abs_mul]
        have hμ : |(μ g : ℝ)| ≤ 1 := by
          have := ArithmeticFunction.abs_moebius_le_one (n := g)
          exact_mod_cast this
        have hmod := abs_card_Ico_modEq_sub_le A B g 0 hgpos
        calc |(μ g : ℝ)| * _ ≤ 1 * 1 := mul_le_mul hμ hmod (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = tau d := by simp [tau]

/-- 1D progression discrepancy for multiples of `e` in `Ico A B`: bounded by `2 * τ(d)`. -/
theorem abs_multiples_apDisc_le {A B e m d N : ℕ} (he : 0 < e) (hd : 0 < d) (hdN : d.Coprime N) :
    |∑ n ∈ (Finset.Ico A B).filter (fun n => e ∣ n),
      ((if m * n ≡ N [MOD d] then (1 : ℝ) else 0)
        - (if (m * n).Coprime d then (1 : ℝ) else 0) / (Nat.totient d : ℝ))| ≤ 2 * tau d := by
  by_cases hme : (m * e).Coprime d
  · -- Reindex `n = e * q` over `q ∈ Ico A' B'`
    set A' := (A + e - 1) / e
    set B' := (B + e - 1) / e
    have hreidx : ∑ n ∈ (Finset.Ico A B).filter (fun n => e ∣ n),
          ((if m * n ≡ N [MOD d] then (1 : ℝ) else 0)
            - (if (m * n).Coprime d then (1 : ℝ) else 0) / (Nat.totient d : ℝ)) =
        ∑ q ∈ Finset.Ico A' B',
          ((if (m * e) * q ≡ N [MOD d] then (1 : ℝ) else 0)
            - (if q.Coprime d then (1 : ℝ) else 0) / (Nat.totient d : ℝ)) := by
      symm
      refine Finset.sum_nbij' (fun q => e * q) (fun n => n / e) ?_ ?_ ?_ ?_ ?_
      · intro q hq
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, dvd_mul_right e q⟩
        · have h2 : A ≤ e * A' := by
            have hdiv : e * A' + (A + e - 1) % e = A + e - 1 := Nat.div_add_mod (A + e - 1) e
            have hmod : (A + e - 1) % e < e := Nat.mod_lt (A + e - 1) he
            omega
          exact le_trans h2 (Nat.mul_le_mul_left e hlo)
        · by_contra hge; push Not at hge
          have h1 : B + e - 1 ≤ e * q + (e - 1) := by omega
          have h2 : B' ≤ q := by
            have : (B + e - 1) / e ≤ (e * q + (e - 1)) / e := Nat.div_le_div_right h1
            have h3 : (e * q + (e - 1)) / e = q := by
              rw [Nat.mul_add_div he, Nat.div_eq_of_lt (by omega : e - 1 < e), add_zero]
            omega
          omega
      · intro n hn
        obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hAn, hnB⟩ := Finset.mem_Ico.mp hnI
        obtain ⟨q, rfl⟩ := hdvd
        rw [Nat.mul_div_cancel_left q he]
        refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
        · have : A + e - 1 ≤ e * q + (e - 1) := by omega
          have h1 := Nat.div_le_div_right (c := e) this
          have h2 : (e * q + (e - 1)) / e = q := by
            rw [Nat.mul_add_div he, Nat.div_eq_of_lt (by omega : e - 1 < e), add_zero]
          omega
        · have : e * q + e ≤ B + e - 1 := by omega
          have h1 : q + 1 = (e * q + e) / e := by
            rw [show e * q + e = e * (q + 1) by ring, Nat.mul_div_cancel_left _ he]
          have h2 := Nat.div_le_div_right (c := e) this
          omega
      · intro q _; exact Nat.mul_div_cancel_left q he
      · intro n hn; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
      · intro q _
        have hcop_iff : (m * (e * q)).Coprime d ↔ q.Coprime d := by
          rw [← mul_assoc, Nat.coprime_mul_iff_left]
          exact ⟨fun h => h.2, fun hq => ⟨hme, hq⟩⟩
        rw [mul_assoc, if_congr hcop_iff rfl rfl]
    rw [hreidx, Finset.sum_sub_distrib, ← Finset.sum_div]
    -- Find inverse `r₀` of `m * e` mod `d`
    have hu : IsUnit ((m * e : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime (m * e) d).2 hme
    have : NeZero d := ⟨hd.ne'⟩
    set r₀ : ℕ := (((m * e : ℕ) : ZMod d)⁻¹ * (N : ZMod d)).val
    have hmod_iff : ∀ q : ℕ, (m * e) * q ≡ N [MOD d] ↔ q ≡ r₀ [MOD d] := by
      intro q
      rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul,
        ZMod.natCast_zmod_val]
      constructor
      · intro h
        calc (q : ZMod d) = (((m * e : ℕ) : ZMod d)⁻¹ * ((m * e : ℕ) : ZMod d)) * (q : ZMod d) := by
              rw [ZMod.inv_mul_of_unit _ hu, one_mul]
          _ = ((m * e : ℕ) : ZMod d)⁻¹ * (((m * e : ℕ) : ZMod d) * (q : ZMod d)) := by ring
          _ = ((m * e : ℕ) : ZMod d)⁻¹ * (N : ZMod d) := by rw [h]
      · intro h
        calc ((m * e : ℕ) : ZMod d) * (q : ZMod d)
            = ((m * e : ℕ) : ZMod d) * (((m * e : ℕ) : ZMod d)⁻¹ * (N : ZMod d)) := by rw [h]
          _ = (((m * e : ℕ) : ZMod d) * ((m * e : ℕ) : ZMod d)⁻¹) * (N : ZMod d) := by ring
          _ = (N : ZMod d) := by rw [ZMod.mul_inv_of_unit _ hu, one_mul]
    have hsum1 : ∑ q ∈ Finset.Ico A' B', (if (m * e) * q ≡ N [MOD d] then (1 : ℝ) else 0) =
        (((Finset.Ico A' B').filter (fun q => q ≡ r₀ [MOD d])).card : ℝ) := by
      rw [Finset.sum_boole]
      congr 2; ext q; simp [hmod_iff]
    have hsum2 : ∑ q ∈ Finset.Ico A' B', (if q.Coprime d then (1 : ℝ) else 0) =
        (((Finset.Ico A' B').filter (fun q => q.Coprime d)).card : ℝ) := by
      rw [Finset.sum_boole]
    rw [hsum1, hsum2]
    have h1 := abs_card_Ico_modEq_sub_le A' B' d r₀ hd
    have h2 := abs_card_Ico_coprime_sub_le A' B' d hd
    have hφpos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.2 hd
    have hφ1 : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.2 hd
    have h2' : |(((Finset.Ico A' B').filter (fun q => q.Coprime d)).card : ℝ) / (Nat.totient d : ℝ) -
        ((B' - A' : ℕ) : ℝ) / (d : ℝ)| ≤ tau d := by
      have heq : (((Finset.Ico A' B').filter (fun q => q.Coprime d)).card : ℝ) / (Nat.totient d : ℝ) -
          ((B' - A' : ℕ) : ℝ) / (d : ℝ) =
          ((((Finset.Ico A' B').filter (fun q => q.Coprime d)).card : ℝ) -
            ((B' - A' : ℕ) : ℝ) * ((Nat.totient d : ℝ) / (d : ℝ))) / (Nat.totient d : ℝ) := by
        field_simp
      rw [heq, abs_div, abs_of_pos hφpos]
      exact le_trans (div_le_div_of_nonneg_right h2 hφpos.le) (div_le_self (by unfold tau; positivity) hφ1)
    have hτ1 : 1 ≤ tau d := one_le_tau hd
    have htri := abs_sub_le
      (((Finset.Ico A' B').filter (fun q => q ≡ r₀ [MOD d])).card : ℝ)
      (((B' - A' : ℕ) : ℝ) / (d : ℝ))
      ((((Finset.Ico A' B').filter (fun q => q.Coprime d)).card : ℝ) / (Nat.totient d : ℝ))
    rw [abs_sub_comm (((B' - A' : ℕ) : ℝ) / (d : ℝ))] at htri
    linarith only [htri, h1, h2', hτ1]
  · -- Non-coprime case: every term vanishes!
    have hzero : ∑ n ∈ (Finset.Ico A B).filter (fun n => e ∣ n),
        ((if m * n ≡ N [MOD d] then (1 : ℝ) else 0)
          - (if (m * n).Coprime d then (1 : ℝ) else 0) / (Nat.totient d : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hn).2
      have hncop : ¬ (m * (e * k)).Coprime d := fun hc => hme (by
        rw [← mul_assoc] at hc; exact (Nat.coprime_mul_iff_left.mp hc).1)
      have hnmod : ¬ (m * (e * k) ≡ N [MOD d]) := by
        intro hmod
        apply hncop
        rw [Nat.coprime_iff_gcd_eq_one]
        have hgcd : Nat.gcd (m * (e * k)) d = Nat.gcd N d := Nat.ModEq.gcd_eq hmod
        rw [hgcd]
        exact hdN.symm
      simp [hnmod, hncop]
    rw [hzero, abs_zero]
    unfold tau; positivity

/-- Upper bound on the positive gap sum for multiples of `e` in `Ico A B`. -/
theorem multiples_pos_sum_le {A B e m d N : ℕ} (he : 0 < e) (hd : 0 < d) (hdN : d.Coprime N) :
    ∑ n ∈ (Finset.Ico A B).filter (fun n => e ∣ n),
      ((if m * n ≡ N [MOD d] then (1 : ℝ) else 0)
        + (if (m * n).Coprime d then (1 : ℝ) else 0) / (Nat.totient d : ℝ)) ≤
      ((B - A : ℕ) : ℝ) / (e : ℝ) * (1 / (d : ℝ) + 1 / (Nat.totient d : ℝ)) + 3 := by
  have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hφR : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.2 hd
  have hφ1 : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.2 hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  by_cases hme : (m * e).Coprime d
  · set A' := (A + e - 1) / e
    set B' := (B + e - 1) / e
    have hreidx : ∑ n ∈ (Finset.Ico A B).filter (fun n => e ∣ n),
          ((if m * n ≡ N [MOD d] then (1 : ℝ) else 0)
            + (if (m * n).Coprime d then (1 : ℝ) else 0) / (Nat.totient d : ℝ)) =
        ∑ q ∈ Finset.Ico A' B',
          ((if (m * e) * q ≡ N [MOD d] then (1 : ℝ) else 0)
            + (if q.Coprime d then (1 : ℝ) else 0) / (Nat.totient d : ℝ)) := by
      symm
      refine Finset.sum_nbij' (fun q => e * q) (fun n => n / e) ?_ ?_ ?_ ?_ ?_
      · intro q hq
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨?_, ?_⟩, dvd_mul_right e q⟩
        · have hdiv : e * A' + (A + e - 1) % e = A + e - 1 := Nat.div_add_mod (A + e - 1) e
          have hmod : (A + e - 1) % e < e := Nat.mod_lt (A + e - 1) he
          have h2 : A ≤ e * A' := by omega
          exact le_trans h2 (Nat.mul_le_mul_left e hlo)
        · by_contra hge; push Not at hge
          have h1 : B + e - 1 ≤ e * q + (e - 1) := by omega
          have h2 := Nat.div_le_div_right (c := e) h1
          have h3 : (e * q + (e - 1)) / e = q := by
            rw [Nat.mul_add_div he, Nat.div_eq_of_lt (by omega : e - 1 < e), add_zero]
          omega
      · intro n hn
        obtain ⟨hnI, hdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hAn, hnB⟩ := Finset.mem_Ico.mp hnI
        obtain ⟨q, rfl⟩ := hdvd
        rw [Nat.mul_div_cancel_left q he]
        refine Finset.mem_Ico.mpr ⟨?_, ?_⟩
        · have : A + e - 1 ≤ e * q + (e - 1) := by omega
          have h1 := Nat.div_le_div_right (c := e) this
          have h2 : (e * q + (e - 1)) / e = q := by
            rw [Nat.mul_add_div he, Nat.div_eq_of_lt (by omega : e - 1 < e), add_zero]
          omega
        · have : e * q + e ≤ B + e - 1 := by omega
          have h1 : q + 1 = (e * q + e) / e := by
            rw [show e * q + e = e * (q + 1) by ring, Nat.mul_div_cancel_left _ he]
          have h2 := Nat.div_le_div_right (c := e) this
          omega
      · intro q _; exact Nat.mul_div_cancel_left q he
      · intro n hn; exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2
      · intro q _
        have hcop_iff : (m * (e * q)).Coprime d ↔ q.Coprime d := by
          rw [← mul_assoc, Nat.coprime_mul_iff_left]
          exact ⟨fun h => h.2, fun hq => ⟨hme, hq⟩⟩
        rw [mul_assoc, if_congr hcop_iff rfl rfl]
    rw [hreidx, Finset.sum_add_distrib, ← Finset.sum_div]
    have hu : IsUnit ((m * e : ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime (m * e) d).2 hme
    have : NeZero d := ⟨hd.ne'⟩
    set r₀ : ℕ := (((m * e : ℕ) : ZMod d)⁻¹ * (N : ZMod d)).val
    have hmod_iff : ∀ q : ℕ, (m * e) * q ≡ N [MOD d] ↔ q ≡ r₀ [MOD d] := by
      intro q
      rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul,
        ZMod.natCast_zmod_val]
      constructor
      · intro h
        calc (q : ZMod d) = (((m * e : ℕ) : ZMod d)⁻¹ * ((m * e : ℕ) : ZMod d)) * (q : ZMod d) := by
              rw [ZMod.inv_mul_of_unit _ hu, one_mul]
          _ = ((m * e : ℕ) : ZMod d)⁻¹ * (((m * e : ℕ) : ZMod d) * (q : ZMod d)) := by ring
          _ = ((m * e : ℕ) : ZMod d)⁻¹ * (N : ZMod d) := by rw [h]
      · intro h
        calc ((m * e : ℕ) : ZMod d) * (q : ZMod d)
            = ((m * e : ℕ) : ZMod d) * (((m * e : ℕ) : ZMod d)⁻¹ * (N : ZMod d)) := by rw [h]
          _ = (((m * e : ℕ) : ZMod d) * ((m * e : ℕ) : ZMod d)⁻¹) * (N : ZMod d) := by ring
          _ = (N : ZMod d) := by rw [ZMod.mul_inv_of_unit _ hu, one_mul]
    have h1 : ∑ q ∈ Finset.Ico A' B', (if (m * e) * q ≡ N [MOD d] then (1 : ℝ) else 0) ≤
        ((B' - A' : ℕ) : ℝ) / (d : ℝ) + 1 := by
      have heq : ∑ q ∈ Finset.Ico A' B', (if (m * e) * q ≡ N [MOD d] then (1 : ℝ) else 0) =
          (((Finset.Ico A' B').filter (fun q => q ≡ r₀ [MOD d])).card : ℝ) := by
        rw [Finset.sum_boole]; congr 2; ext q; simp [hmod_iff]
      rw [heq]
      have habs := (abs_le.mp (abs_card_Ico_modEq_sub_le A' B' d r₀ hd)).2
      linarith only [habs]
    have h2 : (∑ q ∈ Finset.Ico A' B', (if q.Coprime d then (1 : ℝ) else 0)) / (Nat.totient d : ℝ) ≤
        ((B' - A' : ℕ) : ℝ) / (Nat.totient d : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hφR.le
      calc ∑ q ∈ Finset.Ico A' B', (if q.Coprime d then (1 : ℝ) else 0)
          ≤ ∑ _q ∈ Finset.Ico A' B', (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = ((B' - A' : ℕ) : ℝ) := by simp
    -- Bound `B' - A' ≤ (B - A) / e + 1`
    have hlen : ((B' - A' : ℕ) : ℝ) ≤ ((B - A : ℕ) : ℝ) / (e : ℝ) + 1 := by
      have hnat : e * (B' - A') ≤ (B - A) + e := by
        have h1 : e * A' + (A + e - 1) % e = A + e - 1 := Nat.div_add_mod (A + e - 1) e
        have h2 : e * B' + (B + e - 1) % e = B + e - 1 := Nat.div_add_mod (B + e - 1) e
        have hm1 : (A + e - 1) % e < e := Nat.mod_lt (A + e - 1) he
        have hm2 : (B + e - 1) % e < e := Nat.mod_lt (B + e - 1) he
        by_cases hle : A' ≤ B'
        · rw [Nat.mul_sub_left_distrib]
          omega
        · have : B' - A' = 0 := by omega
          rw [this, mul_zero]; omega
      have hR : (e : ℝ) * ((B' - A' : ℕ) : ℝ) ≤ ((B - A : ℕ) : ℝ) + (e : ℝ) := by exact_mod_cast hnat
      have hdiv := div_le_div_of_nonneg_right hR heR.le
      have hL : (e : ℝ) * ((B' - A' : ℕ) : ℝ) / (e : ℝ) = ((B' - A' : ℕ) : ℝ) := by field_simp
      have hR' : (((B - A : ℕ) : ℝ) + (e : ℝ)) / (e : ℝ) = ((B - A : ℕ) : ℝ) / (e : ℝ) + 1 := by field_simp
      linarith only [hdiv, hL, hR']
    have hinvd : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ hd1 hdR.le
    have hinvφ : 1 / (Nat.totient d : ℝ) ≤ 1 := div_le_one_of_le₀ hφ1 hφR.le
    have hsum_le : ((B' - A' : ℕ) : ℝ) / (d : ℝ) + ((B' - A' : ℕ) : ℝ) / (Nat.totient d : ℝ) =
        ((B' - A' : ℕ) : ℝ) * (1 / (d : ℝ) + 1 / (Nat.totient d : ℝ)) := by ring
    have hprod := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 1 / (d : ℝ) + 1 / (Nat.totient d : ℝ) by positivity)
    linarith only [h1, h2, hsum_le, hprod, hinvd, hinvφ]
  · have hzero : ∑ n ∈ (Finset.Ico A B).filter (fun n => e ∣ n),
        ((if m * n ≡ N [MOD d] then (1 : ℝ) else 0)
          + (if (m * n).Coprime d then (1 : ℝ) else 0) / (Nat.totient d : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hn).2
      have hncop : ¬ (m * (e * k)).Coprime d := fun hc => hme (by
        rw [← mul_assoc] at hc; exact (Nat.coprime_mul_iff_left.mp hc).1)
      have hnmod : ¬ (m * (e * k) ≡ N [MOD d]) := by
        intro hmod; apply hncop
        rw [Nat.coprime_iff_gcd_eq_one]
        have hgcd : Nat.gcd (m * (e * k)) d = Nat.gcd N d := Nat.ModEq.gcd_eq hmod
        rw [hgcd]; exact hdN.symm
      simp [hnmod, hncop]
    rw [hzero]; positivity

/-! ### Type I long rough slot bound -/

open Classical in
/-- **Type I rough-slot bound.**
For `sLong = Ico A B` (`1 ≤ A`), `w ≥ 2`, `h : ℕ`, `y = w^(2h+1)`, and `|lam d| ≤ F * τ(d)^2`:
```
|bilinearError N D lam (Ico A B) sShort (roughSeq (fun _ => 1) w) β|
  ≤ (∑ m ∈ sShort, |β m|) * F *
      (2 * y * ∑_{d ≤ D} τ(d)^3 +
       (B - A) * ((∑_{p ≤ w} 1/p)^(2h+1) / (2h+1)!) * (2 * ∑_{d ≤ D} τ(d)^2 / φ(d)) +
       3 * y * ∑_{d ≤ D} τ(d)^2)
```
(here `∑_{S ⊆ primesW w, |S| ≤ 2h} 1 ≤ y` since all products `∏_{p ∈ S} p ≤ w^{2h} ≤ y`
are distinct squarefree integers in `[1, y]`). -/
theorem typeI_rough_bound {N D A B h : ℕ} {w F : ℝ}
    (hA : 1 ≤ A) (hw : 2 ≤ w) (hF : 0 ≤ F)
    {lam : ℕ → ℝ} (hlam : ∀ d, |lam d| ≤ F * tau d ^ 2)
    (sShort : Finset ℕ) (β : ℕ → ℝ) :
    |bilinearError N D lam (Finset.Ico A B) sShort (roughSeq (fun _ => 1) w) β| ≤
      (∑ m ∈ sShort, |β m|) * F *
        (2 * w ^ (2 * h + 1) * (∑ d ∈ Finset.Icc 1 D, tau d ^ 3) +
         ((B - A : ℕ) : ℝ) *
           ((Real.exp 1 * Real.log (1 + Real.log ⌊w⌋₊)) ^ (2 * h + 1) / ((2 * h + 1).factorial : ℝ)) *
           (2 * ∑ d ∈ Finset.Icc 1 D, tau d ^ 2 / (Nat.totient d : ℝ)) +
         3 * w ^ (2 * h + 1) * (∑ d ∈ Finset.Icc 1 D, tau d ^ 2)) := by
  have hw0 : 0 ≤ w := by linarith only [hw]
  have hw1 : 1 ≤ w := by linarith only [hw]
  set y : ℝ := w ^ (2 * h + 1)
  have hy_pos : 0 ≤ y := pow_nonneg hw0 _
  -- Cardinality of `{S ⊆ primesW w | S.card ≤ k}` is at most `w^k` (injective product map into `Icc 1 ⌊w^k⌋₊`)
  have hcard_le : ∀ k : ℕ, (((primesW w).powerset.filter (fun S => S.card ≤ k)).card : ℝ) ≤ w ^ k := by
    intro k
    let prodFn : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p
    have hinj : Set.InjOn prodFn (((primesW w).powerset.filter (fun S => S.card ≤ k)) : Set (Finset ℕ)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have h1 : ∀ p ∈ S₁, p.Prime := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1 hp)).2
      have h2 : ∀ p ∈ S₂, p.Prime := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1 hp)).2
      have hpf1 := Nat.primeFactors_prod h1
      have hpf2 := Nat.primeFactors_prod h2
      rw [← hpf1, ← hpf2]; exact congrArg Nat.primeFactors heq
    have hsub : ((primesW w).powerset.filter (fun S => S.card ≤ k)).image prodFn ⊆
        Finset.Icc 1 ⌊w ^ k⌋₊ := by
      intro e he
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hSW, hSk⟩ := Finset.mem_filter.mp hS
      have hSsub := Finset.mem_powerset.mp hSW
      have h1 : 1 ≤ ∏ p ∈ S, p := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hSsub hp)).2.pos
      have hle : ((∏ p ∈ S, p : ℕ) : ℝ) ≤ w ^ k := by
        rw [Nat.cast_prod]
        have hpt : ∀ p ∈ S, (p : ℝ) ≤ w := fun p hp => by
          have hp_le : p ≤ ⌊w⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp (hSsub hp)).1)
          exact le_trans (by exact_mod_cast hp_le) (Nat.floor_le hw0)
        calc ∏ p ∈ S, (p : ℝ) ≤ ∏ _p ∈ S, w :=
              Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) hpt
          _ = w ^ S.card := by simp
          _ ≤ w ^ k := pow_le_pow_right₀ hw1 hSk
      exact Finset.mem_Icc.mpr ⟨h1, Nat.le_floor hle⟩
    have hcard : ((primesW w).powerset.filter (fun S => S.card ≤ k)).card ≤ ⌊w ^ k⌋₊ := by
      calc ((primesW w).powerset.filter (fun S => S.card ≤ k)).card
          = (((primesW w).powerset.filter (fun S => S.card ≤ k)).image prodFn).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 ⌊w ^ k⌋₊).card := Finset.card_le_card hsub
        _ = ⌊w ^ k⌋₊ := by simp
    exact le_trans (by exact_mod_cast hcard) (Nat.floor_le (pow_nonneg hw0 k))
  -- Mertens bound on `∑_{p ∈ primesW w} 1/p`
  have hMert : ∑ p ∈ primesW w, (1 : ℝ) / (p : ℝ) ≤ Real.exp 1 * Real.log (1 + Real.log ⌊w⌋₊) := by
    have hfl2 : 2 ≤ ⌊w⌋₊ := Nat.le_floor hw
    have hsub : primesW w ⊆ (Finset.Icc 2 ⌊w⌋₊).filter Nat.Prime := by
      intro p hp
      obtain ⟨hlt, hpr⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.two_le, Nat.lt_succ_iff.mp (Finset.mem_range.mp hlt)⟩, hpr⟩
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      (sum_inv_primes_le hfl2)
  have hgap_inv : ∑ S ∈ (primesW w).powerset.filter (fun S => S.card = 2 * h + 1),
        (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) ≤
      (Real.exp 1 * Real.log (1 + Real.log ⌊w⌋₊)) ^ (2 * h + 1) / ((2 * h + 1).factorial : ℝ) := by
    have hfilt : (primesW w).powerset.filter (fun S => S.card = 2 * h + 1) =
        (primesW w).powersetCard (2 * h + 1) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hfilt]
    have h1 := sum_inv_powersetCard_le (primesW w) (2 * h + 1)
    have hcast : ∀ S ∈ (primesW w).powersetCard (2 * h + 1),
        (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) = (1 : ℝ) / ∏ p ∈ S, (p : ℝ) := fun S _ => by rw [Nat.cast_prod]
    rw [Finset.sum_congr rfl hcast]
    refine le_trans h1 (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMert _
  -- Pointwise inner bound for fixed `d ∈ Icc 1 D` coprime to `N` and fixed `m ∈ sShort`
  have hinner : ∀ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), ∀ m ∈ sShort,
      |∑ n ∈ Finset.Ico A B, roughSeq (fun _ => 1) w n *
        ((if n * m ≡ N [MOD d] then (1 : ℝ) else 0)
          - (if (n * m).Coprime d then (1 : ℝ) else 0) / (Nat.totient d : ℝ))| ≤
      2 * y * tau d +
      ((B - A : ℕ) : ℝ) *
        ((Real.exp 1 * Real.log (1 + Real.log ⌊w⌋₊)) ^ (2 * h + 1) / ((2 * h + 1).factorial : ℝ)) *
        (2 / (Nat.totient d : ℝ)) +
      3 * y := by
    intro d hd m _
    have hdI := (Finset.mem_filter.mp hd).1
    have hdN := (Finset.mem_filter.mp hd).2
    have hdpos : 0 < d := (Finset.mem_Icc.mp hdI).1
    let disc : ℕ → ℝ := fun n =>
      (if m * n ≡ N [MOD d] then 1 else 0) - (if (m * n).Coprime d then 1 else 0) / (Nat.totient d : ℝ)
    let pdisc : ℕ → ℝ := fun n =>
      (if m * n ≡ N [MOD d] then 1 else 0) + (if (m * n).Coprime d then 1 else 0) / (Nat.totient d : ℝ)
    have hdisc_comm : ∀ n, ((if n * m ≡ N [MOD d] then (1 : ℝ) else 0)
        - (if (n * m).Coprime d then (1 : ℝ) else 0) / (Nat.totient d : ℝ)) = disc n := by
      intro n; simp only [disc, mul_comm n m]
    simp_rw [hdisc_comm]
    -- Split `roughSeq 1 w = bonfUpper w h - (bonfUpper w h - roughSeq 1 w)`
    have hsplit : ∑ n ∈ Finset.Ico A B, roughSeq (fun _ => 1) w n * disc n =
        (∑ n ∈ Finset.Ico A B, bonfUpper w h n * disc n) -
        ∑ n ∈ Finset.Ico A B, (bonfUpper w h n - roughSeq (fun _ => 1) w n) * disc n := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hsplit]
    -- Part A: `bonfUpper` term
    have hA_bound : |∑ n ∈ Finset.Ico A B, bonfUpper w h n * disc n| ≤ 2 * y * tau d := by
      unfold bonfUpper
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      calc |∑ S ∈ (primesW w).powerset.filter (fun S => S.card ≤ 2 * h),
              ∑ n ∈ Finset.Ico A B, (if (∏ p ∈ S, p) ∣ n then (-1 : ℝ) ^ S.card else 0) * disc n|
          ≤ ∑ S ∈ (primesW w).powerset.filter (fun S => S.card ≤ 2 * h),
              |∑ n ∈ Finset.Ico A B, (if (∏ p ∈ S, p) ∣ n then (-1 : ℝ) ^ S.card else 0) * disc n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _S ∈ (primesW w).powerset.filter (fun S => S.card ≤ 2 * h), (2 * tau d) := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hSW := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
            have hepos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hSW hp)).2.pos
            have hrew : ∑ n ∈ Finset.Ico A B, (if (∏ p ∈ S, p) ∣ n then (-1 : ℝ) ^ S.card else 0) * disc n =
                (-1 : ℝ) ^ S.card * ∑ n ∈ (Finset.Ico A B).filter (fun n => (∏ p ∈ S, p) ∣ n), disc n := by
              rw [Finset.sum_filter, Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
            rw [hrew, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact abs_multiples_apDisc_le hepos hdpos hdN
        _ = (((primesW w).powerset.filter (fun S => S.card ≤ 2 * h)).card : ℝ) * (2 * tau d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ w ^ (2 * h) * (2 * tau d) :=
            mul_le_mul_of_nonneg_right (hcard_le (2 * h)) (by unfold tau; positivity)
        _ ≤ y * (2 * tau d) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw1 (by omega)) (by unfold tau; positivity)
        _ = 2 * y * tau d := by ring
    -- Part B: gap term
    have hB_bound : |∑ n ∈ Finset.Ico A B, (bonfUpper w h n - roughSeq (fun _ => 1) w n) * disc n| ≤
        ((B - A : ℕ) : ℝ) *
          ((Real.exp 1 * Real.log (1 + Real.log ⌊w⌋₊)) ^ (2 * h + 1) / ((2 * h + 1).factorial : ℝ)) *
          (2 / (Nat.totient d : ℝ)) + 3 * y := by
      have hpt : ∀ n ∈ Finset.Ico A B,
          |(bonfUpper w h n - roughSeq (fun _ => 1) w n) * disc n| ≤ bonfGap w h n * pdisc n := by
        intro n hn
        have hn1 : 1 ≤ n := le_trans hA (Finset.mem_Ico.mp hn).1
        have hs := bonfUpper_sandwich hw0 h hn1
        have hrough_eq : roughSeq (fun _ => 1) w n = if RoughAbove w n then 1 else 0 := rfl
        rw [hrough_eq, abs_mul, abs_of_nonneg hs.1]
        have hdp : |disc n| ≤ pdisc n := by
          dsimp only [disc, pdisc]
          refine le_trans (abs_sub _ _) ?_
          rw [abs_of_nonneg (by split_ifs <;> norm_num),
            abs_of_nonneg (div_nonneg (by split_ifs <;> norm_num) (Nat.cast_nonneg _))]
        exact mul_le_mul hs.2 hdp (abs_nonneg _) (le_trans hs.1 hs.2)
      calc |∑ n ∈ Finset.Ico A B, (bonfUpper w h n - roughSeq (fun _ => 1) w n) * disc n|
          ≤ ∑ n ∈ Finset.Ico A B, |(bonfUpper w h n - roughSeq (fun _ => 1) w n) * disc n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Finset.Ico A B, bonfGap w h n * pdisc n := Finset.sum_le_sum hpt
        _ = ∑ S ∈ (primesW w).powerset.filter (fun S => S.card = 2 * h + 1),
              ∑ n ∈ (Finset.Ico A B).filter (fun n => (∏ p ∈ S, p) ∣ n), pdisc n := by
            unfold bonfGap
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
        _ ≤ ∑ S ∈ (primesW w).powerset.filter (fun S => S.card = 2 * h + 1),
              (((B - A : ℕ) : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) * (1 / (d : ℝ) + 1 / (Nat.totient d : ℝ)) + 3) := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hSW := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
            have hepos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (Finset.mem_filter.mp (hSW hp)).2.pos
            exact multiples_pos_sum_le hepos hdpos hdN
        _ = ((B - A : ℕ) : ℝ) * (1 / (d : ℝ) + 1 / (Nat.totient d : ℝ)) *
              (∑ S ∈ (primesW w).powerset.filter (fun S => S.card = 2 * h + 1),
                (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) +
            3 * (((primesW w).powerset.filter (fun S => S.card = 2 * h + 1)).card : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun S _ => by ring
            · ring
        _ ≤ ((B - A : ℕ) : ℝ) * (2 / (Nat.totient d : ℝ)) *
              ((Real.exp 1 * Real.log (1 + Real.log ⌊w⌋₊)) ^ (2 * h + 1) / ((2 * h + 1).factorial : ℝ)) +
            3 * y := by
            have hd_φ : 1 / (d : ℝ) + 1 / (Nat.totient d : ℝ) ≤ 2 / (Nat.totient d : ℝ) := by
              have hφd : (Nat.totient d : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.totient_le d
              have hφpos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.2 hdpos
              have h1 : 1 / (d : ℝ) ≤ 1 / (Nat.totient d : ℝ) := one_div_le_one_div_of_le hφpos hφd
              have h2 : (2 : ℝ) / (Nat.totient d : ℝ) = 1 / (Nat.totient d : ℝ) + 1 / (Nat.totient d : ℝ) := by ring
              linarith only [h1, h2]
            have hsub_card : (((primesW w).powerset.filter (fun S => S.card = 2 * h + 1)).card : ℝ) ≤ y := by
              have hsub : (primesW w).powerset.filter (fun S => S.card = 2 * h + 1) ⊆
                  (primesW w).powerset.filter (fun S => S.card ≤ 2 * h + 1) := by
                intro S hS; simp only [Finset.mem_filter] at hS ⊢; exact ⟨hS.1, le_of_eq hS.2⟩
              exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hcard_le (2 * h + 1))
            have hpart1 : ((B - A : ℕ) : ℝ) * (1 / (d : ℝ) + 1 / (Nat.totient d : ℝ)) *
                  (∑ S ∈ (primesW w).powerset.filter (fun S => S.card = 2 * h + 1),
                    (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ)) ≤
                ((B - A : ℕ) : ℝ) * (2 / (Nat.totient d : ℝ)) *
                  ((Real.exp 1 * Real.log (1 + Real.log ⌊w⌋₊)) ^ (2 * h + 1) / ((2 * h + 1).factorial : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hd_φ (Nat.cast_nonneg _)) hgap_inv
                (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
            linarith only [hpart1, hsub_card]
        _ = ((B - A : ℕ) : ℝ) *
              ((Real.exp 1 * Real.log (1 + Real.log ⌊w⌋₊)) ^ (2 * h + 1) / ((2 * h + 1).factorial : ℝ)) *
              (2 / (Nat.totient d : ℝ)) + 3 * y := by ring
    exact le_trans (abs_sub _ _) (by linarith only [hA_bound, hB_bound])
  -- Assemble over `d` and `m`
  unfold bilinearError
  calc |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
          ∑ n ∈ Finset.Ico A B, ∑ m ∈ sShort, roughSeq (fun _ => 1) w n * β m *
            ((if n * m ≡ N [MOD d] then 1 else 0)
              - (if (n * m).Coprime d then 1 else 0) / (Nat.totient d : ℝ))|
      ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N),
          |lam d| * ∑ m ∈ sShort, |β m| *
            |∑ n ∈ Finset.Ico A B, roughSeq (fun _ => 1) w n *
              ((if n * m ≡ N [MOD d] then 1 else 0)
                - (if (n * m).Coprime d then 1 else 0) / (Nat.totient d : ℝ))| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun d _ => ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [Finset.sum_comm]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ => ?_)
        have hpull : ∑ n ∈ Finset.Ico A B, roughSeq (fun _ => 1) w n * β m *
              ((if n * m ≡ N [MOD d] then (1 : ℝ) else 0)
                - (if (n * m).Coprime d then (1 : ℝ) else 0) / (Nat.totient d : ℝ)) =
            β m * ∑ n ∈ Finset.Ico A B, roughSeq (fun _ => 1) w n *
              ((if n * m ≡ N [MOD d] then 1 else 0)
                - (if (n * m).Coprime d then 1 else 0) / (Nat.totient d : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
        rw [hpull, abs_mul]
    _ ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N),
          (F * tau d ^ 2) * ((∑ m ∈ sShort, |β m|) *
            (2 * y * tau d +
             ((B - A : ℕ) : ℝ) *
               ((Real.exp 1 * Real.log (1 + Real.log ⌊w⌋₊)) ^ (2 * h + 1) / ((2 * h + 1).factorial : ℝ)) *
               (2 / (Nat.totient d : ℝ)) + 3 * y)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hm_sum : ∑ m ∈ sShort, |β m| *
              |∑ n ∈ Finset.Ico A B, roughSeq (fun _ => 1) w n *
                ((if n * m ≡ N [MOD d] then 1 else 0)
                  - (if (n * m).Coprime d then 1 else 0) / (Nat.totient d : ℝ))| ≤
            (∑ m ∈ sShort, |β m|) *
              (2 * y * tau d +
               ((B - A : ℕ) : ℝ) *
                 ((Real.exp 1 * Real.log (1 + Real.log ⌊w⌋₊)) ^ (2 * h + 1) / ((2 * h + 1).factorial : ℝ)) *
                 (2 / (Nat.totient d : ℝ)) + 3 * y) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left (hinner d hd m hm) (abs_nonneg _)
        exact mul_le_mul (hlam d) hm_sum
          (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
          (mul_nonneg hF (sq_nonneg _))
    _ ≤ ∑ d ∈ Finset.Icc 1 D,
          (F * tau d ^ 2) * ((∑ m ∈ sShort, |β m|) *
            (2 * y * tau d +
             ((B - A : ℕ) : ℝ) *
               ((Real.exp 1 * Real.log (1 + Real.log ⌊w⌋₊)) ^ (2 * h + 1) / ((2 * h + 1).factorial : ℝ)) *
               (2 / (Nat.totient d : ℝ)) + 3 * y)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ => ?_
        have hfl2 : (2 : ℝ) ≤ (⌊w⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor hw
        have hlog1 : 0 ≤ Real.log (1 + Real.log ⌊w⌋₊) :=
          Real.log_nonneg (by have := Real.log_pos (by linarith only [hfl2] : (1 : ℝ) < (⌊w⌋₊ : ℝ)); linarith)
        have hβnn : 0 ≤ ∑ m ∈ sShort, |β m| := Finset.sum_nonneg fun _ _ => abs_nonneg _
        have hτnn : 0 ≤ tau d := by unfold tau; positivity
        positivity
    _ = (∑ m ∈ sShort, |β m|) * F *
          (2 * y * (∑ d ∈ Finset.Icc 1 D, tau d ^ 3) +
           ((B - A : ℕ) : ℝ) *
             ((Real.exp 1 * Real.log (1 + Real.log ⌊w⌋₊)) ^ (2 * h + 1) / ((2 * h + 1).factorial : ℝ)) *
             (2 * ∑ d ∈ Finset.Icc 1 D, tau d ^ 2 / (Nat.totient d : ℝ)) +
           3 * y * (∑ d ∈ Finset.Icc 1 D, tau d ^ 2)) := by
        set Gfac := ((B - A : ℕ) : ℝ) *
          ((Real.exp 1 * Real.log (1 + Real.log ⌊w⌋₊)) ^ (2 * h + 1) / ((2 * h + 1).factorial : ℝ))
        set Sβ := ∑ m ∈ sShort, |β m|
        have hrew : ∀ d ∈ Finset.Icc 1 D,
            (F * tau d ^ 2) * (Sβ * (2 * y * tau d + Gfac * (2 / (Nat.totient d : ℝ)) + 3 * y)) =
            (Sβ * F * (2 * y)) * tau d ^ 3 + (Sβ * F * Gfac * 2) * (tau d ^ 2 / (Nat.totient d : ℝ)) +
            (Sβ * F * (3 * y)) * tau d ^ 2 := fun d _ => by ring
        rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        ring

end GoldbachBelowTwo.Distribution.TransferPP
