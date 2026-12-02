import GoldbachBelowTwo.External.Spectral.R1b.Ramanujan
import GoldbachBelowTwo.External.Spectral.R1b.MidFreq.BesselBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# MidFreq, step 2: Kloosterman sign/cusp relations, `A`-smooth decomposition, and dyadic splitting

* `poissonKl_eq_sum_units`, `poissonKl_neg`: exact unit-sum form and sign reflection
  `S(-h, -n z̄; c) = S(h, n z̄; c)`.
* `poissonKl_same_of_klEq`, `poissonKl_opp_of_klEq`: convert `poissonKl` to `e(∓k/z) klInfOne`
  under `KlInfOnePoissonEq`.
* `smoothPart A k`: unique decomposition `k = ν * n` with `ν ∣ A^∞` and `(n, A) = 1`, giving the
  exact disjoint partition of `Sβ` matching `Bnu A ν Sβ β`.
* `norm_poissonSum_midFreqs_le`: splits `midFreqs (freqCut x J C D)` into both signs `ε ∈ {1, -1}`
  and all dyadic blocks `(P_k, 2 P_k]` with `P_k = 2^k / 2 < Pmax`, matching `cellPart`.
-/

open Complex Finset

namespace GoldbachBelowTwo.Spectral.R1b.MidFreq

open GoldbachBelowTwo.Spectral GoldbachBelowTwo.Spectral.R1 GoldbachBelowTwo.Spectral.R1b

/-! ### Kloosterman sign reflection and cusp-pair conversion -/

theorem ePhase_eq_stdAddChar (c : ℕ) [NeZero c] (x : ZMod c) :
    ePhase c x = ZMod.stdAddChar x := by
  have hx : x = ((x.val : ℤ) : ZMod c) := by
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  rw [ePhase_intCast, ZMod.stdAddChar_coe]
  push_cast; ring_nf

theorem poissonKl_eq_sum_units (n : ℤ) (z c : ℕ) [NeZero c] (h : ℤ) :
    poissonKl n z c h =
      ∑ x : (ZMod c)ˣ, ZMod.stdAddChar
        ((h : ZMod c) * (x : ZMod c) + (n : ZMod c) * ((z : ZMod c) * (x : ZMod c))⁻¹) := by
  unfold poissonKl
  simp only [Nat.cast_mul]
  rw [sum_coprime_eq_sum_units c (fun u =>
    ePhase c ((h : ZMod c) * u + (n : ZMod c) * ((z : ZMod c) * u)⁻¹))]
  refine Fintype.sum_congr _ _ fun x => ?_
  exact ePhase_eq_stdAddChar c _

theorem poissonKl_neg (n : ℤ) (z c : ℕ) (hc : 0 < c) (hcz : c.Coprime z) (h : ℤ) :
    poissonKl (-n) z c (-h) = poissonKl n z c h := by
  have : NeZero c := ⟨hc.ne'⟩
  rw [poissonKl_eq_sum_units, poissonKl_eq_sum_units]
  set zU : (ZMod c)ˣ := ZMod.unitOfCoprime z hcz.symm
  have hzU : (z : ZMod c) = (zU : ZMod c) := (ZMod.coe_unitOfCoprime z hcz.symm).symm
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x => ?_
  simp only [Equiv.neg_apply, Units.val_neg, Int.cast_neg]
  congr 1
  rw [hzU, ← Units.val_mul, ZMod.inv_coe_unit]
  have hneg_u : (zU : ZMod c) * -(x : ZMod c) = ((-(zU * x) : (ZMod c)ˣ) : ZMod c) := by
    simp [Units.val_neg, Units.val_mul]
  rw [hneg_u, ZMod.inv_coe_unit, inv_neg, Units.val_neg]
  ring

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

theorem e_neg_mul_e (x : ℝ) : e (-x) * e x = 1 := by
  rw [← e_add, neg_add_cancel]
  unfold e
  simp

theorem poissonKl_same_of_klEq (hKl : KlInfOnePoissonEq) {z c m k : ℕ} {ε : ℤ}
    (hc : 0 < c) (hcz : c.Coprime z) (hε : ε = 1 ∨ ε = -1) :
    poissonKl (ε * (k : ℤ)) z c (ε * (m : ℤ)) = e (-(k : ℝ) / z) * klInfOne z m k c := by
  have h1 : poissonKl (ε * (k : ℤ)) z c (ε * (m : ℤ)) = poissonKl (k : ℤ) z c (m : ℤ) := by
    rcases hε with rfl | rfl
    · simp
    · simp only [neg_mul, one_mul]; exact poissonKl_neg _ z c hc hcz _
  rw [h1, hKl z c m k hc hcz, ← mul_assoc]
  have hphase : e (-(k : ℝ) / z) * e ((((k : ℤ) : ℝ)) / z) = 1 := by
    rw [Int.cast_natCast, neg_div]
    exact e_neg_mul_e ((k : ℝ) / z)
  rw [hphase, one_mul]

theorem poissonKl_opp_of_klEq (hKl : KlInfOnePoissonEq) {z c m k : ℕ} {ε : ℤ}
    (hc : 0 < c) (hcz : c.Coprime z) (hε : ε = 1 ∨ ε = -1) :
    poissonKl (-ε * (k : ℤ)) z c (ε * (m : ℤ)) =
      e ((k : ℝ) / z) * klInfOne z m (-(k : ℤ)) c := by
  have h1 : poissonKl (-ε * (k : ℤ)) z c (ε * (m : ℤ)) = poissonKl (-(k : ℤ)) z c (m : ℤ) := by
    rcases hε with rfl | rfl
    · simp
    · have ha : -(-1 : ℤ) * (k : ℤ) = (k : ℤ) := by ring
      have hb : (-1 : ℤ) * (m : ℤ) = -(m : ℤ) := by ring
      rw [ha, hb]
      have hneg := poissonKl_neg (-(k : ℤ)) z c hc hcz (m : ℤ)
      rw [show -(-(k : ℤ)) = (k : ℤ) by ring] at hneg
      exact hneg
  rw [h1, hKl z c m (-(k : ℤ)) hc hcz, ← mul_assoc]
  have hphase : e ((k : ℝ) / z) * e (((-(k : ℤ) : ℤ) : ℝ) / z) = 1 := by
    rw [Int.cast_neg, Int.cast_natCast, neg_div, mul_comm]
    exact e_neg_mul_e ((k : ℝ) / z)
  rw [hphase, one_mul]

/-! ### Unique `A`-smooth decomposition `k = ν * n` with `ν ∣ A^∞`, `(n, A) = 1` -/

/-- The `A`-smooth part of `k`: `∏_{p ∣ k, p ∣ A} p^{v_p(k)}`. -/
noncomputable def smoothPart (A k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors.filter (· ∣ A), p ^ (k.factorization p)

theorem smoothPart_pos (A k : ℕ) : 0 < smoothPart A k := by
  unfold smoothPart
  exact Finset.prod_pos fun p hp => pow_pos (Nat.pos_of_mem_primeFactors (mem_filter.1 hp).1) _

theorem smoothPart_dvd (A k : ℕ) (hk : k ≠ 0) : smoothPart A k ∣ k := by
  have hprod : k.factorization.prod (· ^ ·) = k := Nat.prod_factorization_pow_eq_self hk
  conv_rhs => rw [← hprod]
  unfold smoothPart
  rw [Finsupp.prod]
  exact Finset.prod_dvd_prod_of_subset (k.primeFactors.filter (· ∣ A)) k.factorization.support
    (fun p => p ^ k.factorization p) (by
    intro p hp
    rw [Nat.support_factorization]
    exact (mem_filter.1 hp).1)

private theorem prime_dvd_finset_prod {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) (h : p ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, p ∣ f i := by
  induction s using Finset.induction_on with
  | empty => simp at h; exact absurd h hp.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.1 h with h1 | h2
    · exact ⟨a, mem_insert_self _ _, h1⟩
    · obtain ⟨i, hi, hid⟩ := ih h2
      exact ⟨i, mem_insert_of_mem hi, hid⟩

theorem smoothPart_primeFactors_subset (A k : ℕ) (hA : A ≠ 0) :
    (smoothPart A k).primeFactors ⊆ A.primeFactors := by
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ smoothPart A k := Nat.dvd_of_mem_primeFactors hp
  unfold smoothPart at hp_dvd
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp_prime _ _ hp_dvd
  have hq_mem := mem_filter.1 hq
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
  have hp_eq_q : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).1 (hp_prime.dvd_of_dvd_pow hpq)
  rw [hp_eq_q]
  exact Nat.mem_primeFactors.2 ⟨hq_prime, hq_mem.2, hA⟩

theorem div_smoothPart_coprime (A k : ℕ) (hk : k ≠ 0) : (k / smoothPart A k).Coprime A := by
  refine Nat.coprime_of_dvd fun p hp hpd1 hpd2 => ?_
  have hdvd : smoothPart A k ∣ k := smoothPart_dvd A k hk
  have hmul : smoothPart A k * (k / smoothPart A k) = k := Nat.mul_div_cancel' hdvd
  have hpk : p ∣ k := hmul ▸ dvd_mul_of_dvd_right hpd1 _
  have hmem : p ∈ k.primeFactors.filter (· ∣ A) :=
    mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, hpk, hk⟩, hpd2⟩
  have hppow : p ^ (k.factorization p) ∣ smoothPart A k :=
    Finset.dvd_prod_of_mem (fun q => q ^ k.factorization q) hmem
  have hsucc : p ^ (k.factorization p + 1) ∣ k := by
    rw [pow_succ]
    calc p ^ k.factorization p * p ∣ smoothPart A k * (k / smoothPart A k) :=
          mul_dvd_mul hppow hpd1
      _ = k := hmul
  have hle := (hp.pow_dvd_iff_le_factorization hk).1 hsucc
  omega

theorem smoothPart_unique {A k ν : ℕ} (hk : k ≠ 0) (hA : A ≠ 0) (hν : ν ∣ k)
    (hpf : ν.primeFactors ⊆ A.primeFactors) (hcop : (k / ν).Coprime A) :
    ν = smoothPart A k := by
  have hν0 : ν ≠ 0 := by rintro rfl; exact hk (zero_dvd_iff.1 hν)
  have hsm0 : smoothPart A k ≠ 0 := (smoothPart_pos A k).ne'
  refine Nat.eq_of_factorization_eq hν0 hsm0 fun p => ?_
  by_cases hp : p.Prime
  · have hmul1 : ν * (k / ν) = k := Nat.mul_div_cancel' hν
    have hmul2 : smoothPart A k * (k / smoothPart A k) = k :=
      Nat.mul_div_cancel' (smoothPart_dvd A k hk)
    have hq1 : k / ν ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul1; exact hk hmul1.symm
    have hq2 : k / smoothPart A k ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hmul2; exact hk hmul2.symm
    by_cases hpA : p ∣ A
    · have h1 : (k / ν).factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdvd
        exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd hpA)
      have h2 : (k / smoothPart A k).factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdvd
        exact hp.not_dvd_one ((div_smoothPart_coprime A k hk).gcd_eq_one ▸ Nat.dvd_gcd hdvd hpA)
      have hf1 : k.factorization p = ν.factorization p + (k / ν).factorization p := by
        have h := congrArg (fun t => t.factorization p) hmul1.symm
        rw [Nat.factorization_mul hν0 hq1] at h
        exact h
      have hf2 : k.factorization p = (smoothPart A k).factorization p +
          (k / smoothPart A k).factorization p := by
        have h := congrArg (fun t => t.factorization p) hmul2.symm
        rw [Nat.factorization_mul hsm0 hq2] at h
        exact h
      omega
    · have h1 : ν.factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdvd
        have := hpf (Nat.mem_primeFactors.2 ⟨hp, hdvd, hν0⟩)
        exact hpA (Nat.dvd_of_mem_primeFactors this)
      have h2 : (smoothPart A k).factorization p = 0 := by
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hdvd
        have := smoothPart_primeFactors_subset A k hA (Nat.mem_primeFactors.2 ⟨hp, hdvd, hsm0⟩)
        exact hpA (Nat.dvd_of_mem_primeFactors this)
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Partition a sum over `Sβ` by the `A`-smooth part `ν` of `|u|`. -/
theorem sum_Sβ_partition_nu {A : ℕ} {Y : ℝ} (hA : A ≠ 0) (hY : 1 / 2 ≤ Y)
    (Sβ : Finset (ℤ × ℕ)) (hS : ∀ uz ∈ Sβ, Y < |(uz.1 : ℝ)| ∧ |(uz.1 : ℝ)| ≤ 2 * Y)
    (f : ℤ × ℕ → ℂ) :
    ∑ uz ∈ Sβ, f uz =
      ∑ ν ∈ (Icc 1 ⌊2 * Y⌋₊).filter (fun ν => ν.primeFactors ⊆ A.primeFactors),
        ∑ uz ∈ Sβ.filter (fun uz => (ν : ℤ) ∣ uz.1 ∧ (uz.1.natAbs / ν).Coprime A), f uz := by
  let T := (Icc 1 ⌊2 * Y⌋₊).filter (fun ν => ν.primeFactors ⊆ A.primeFactors)
  have hmaps : ∀ uz ∈ Sβ, smoothPart A uz.1.natAbs ∈ T := by
    intro uz huz
    have hu_gt : Y < |(uz.1 : ℝ)| := (hS uz huz).1
    have hu_le : |(uz.1 : ℝ)| ≤ 2 * Y := (hS uz huz).2
    have hu_ne : uz.1.natAbs ≠ 0 := by
      intro h0
      have hzero : uz.1 = 0 := Int.natAbs_eq_zero.1 h0
      rw [hzero] at hu_gt; simp at hu_gt; linarith
    have hsm_pos : 1 ≤ smoothPart A uz.1.natAbs := smoothPart_pos A _
    have hsm_le_u : smoothPart A uz.1.natAbs ≤ uz.1.natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hu_ne) (smoothPart_dvd A _ hu_ne)
    have hu_le_floor : uz.1.natAbs ≤ ⌊2 * Y⌋₊ := by
      refine Nat.le_floor ?_
      have hcast : (uz.1.natAbs : ℝ) = |(uz.1 : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      linarith
    exact mem_filter.2 ⟨mem_Icc.2 ⟨hsm_pos, le_trans hsm_le_u hu_le_floor⟩,
      smoothPart_primeFactors_subset A _ hA⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps f]
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hν_pf : ν.primeFactors ⊆ A.primeFactors := (mem_filter.1 hν).2
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext uz
  simp only [mem_filter]
  constructor
  · rintro ⟨huz, rfl⟩
    have hu_ne : uz.1.natAbs ≠ 0 := by
      intro h0
      have hzero : uz.1 = 0 := Int.natAbs_eq_zero.1 h0
      have hgt := (hS uz huz).1; rw [hzero] at hgt; simp at hgt; linarith
    exact ⟨huz, Int.natCast_dvd.2 (smoothPart_dvd A _ hu_ne), div_smoothPart_coprime A _ hu_ne⟩
  · rintro ⟨huz, hdvd, hcop⟩
    have hu_ne : uz.1.natAbs ≠ 0 := by
      intro h0
      have hzero : uz.1 = 0 := Int.natAbs_eq_zero.1 h0
      have hgt := (hS uz huz).1; rw [hzero] at hgt; simp at hgt; linarith
    exact ⟨huz, (smoothPart_unique hu_ne hA (Int.natCast_dvd.1 hdvd) hν_pf hcop).symm⟩

/-! ### Dyadic splitting of `midFreqs (freqCut x J C D)` -/

/-- The dyadic block `(P, 2P] ∩ [1, H]` of positive frequencies. -/
noncomputable def dyadicBlock (H : ℕ) (P : ℝ) : Finset ℕ :=
  (Icc 1 H).filter (fun m => P < (m : ℝ) ∧ (m : ℝ) ≤ 2 * P)

/-- Signed frequency block `{ε * m : m ∈ Ms}`. -/
def signedBlock (ε : ℤ) (Ms : Finset ℕ) : Finset ℤ :=
  Ms.image (fun m : ℕ => ε * (m : ℤ))

/-- The exact dyadic index set appearing in `cellPart` and `kernelMajorant`. -/
noncomputable def dyadicKs (Pmax : ℝ) : Finset ℕ :=
  (range (⌈Real.logb 2 (2 * Pmax)⌉₊ + 1)).filter (fun k => (2 : ℝ) ^ k / 2 < Pmax)

theorem poissonSum_biUnion {ι : Type*} [DecidableEq ι] (ψ : ℝ → ℝ) (a : ℤ) (C D : ℝ)
    (Sβ : Finset (ℤ × ℕ)) (β : ℤ × ℕ → ℂ) (I : Finset ι) (f : ι → Finset ℤ)
    (hdisj : (I : Set ι).PairwiseDisjoint f) :
    poissonSum ψ a C D Sβ β (I.biUnion f) =
      ∑ i ∈ I, poissonSum ψ a C D Sβ β (f i) := by
  unfold poissonSum
  have hinner : ∀ uz ∈ Sβ,
      β uz * ∑ c ∈ Icc 1 ⌊5 * C / 2⌋₊,
        (if c.Coprime uz.2 then
          ((ψ (c / C) : ℝ) : ℂ) * ∑ h ∈ I.biUnion f,
            ((D / c : ℝ) : ℂ) * psiHat ψ (h * D / c) * poissonKl (a * uz.1) uz.2 c h
        else 0) =
      ∑ i ∈ I, β uz * ∑ c ∈ Icc 1 ⌊5 * C / 2⌋₊,
        (if c.Coprime uz.2 then
          ((ψ (c / C) : ℝ) : ℂ) * ∑ h ∈ f i,
            ((D / c : ℝ) : ℂ) * psiHat ψ (h * D / c) * poissonKl (a * uz.1) uz.2 c h
        else 0) := by
    intro uz _
    have hc : ∀ c ∈ Icc 1 ⌊5 * C / 2⌋₊,
        (if c.Coprime uz.2 then
          ((ψ (c / C) : ℝ) : ℂ) * ∑ h ∈ I.biUnion f,
            ((D / c : ℝ) : ℂ) * psiHat ψ (h * D / c) * poissonKl (a * uz.1) uz.2 c h
        else 0) =
        ∑ i ∈ I, if c.Coprime uz.2 then
          ((ψ (c / C) : ℝ) : ℂ) * ∑ h ∈ f i,
            ((D / c : ℝ) : ℂ) * psiHat ψ (h * D / c) * poissonKl (a * uz.1) uz.2 c h
        else 0 := by
      intro c _
      split_ifs
      · rw [Finset.sum_biUnion hdisj, Finset.mul_sum]
      · simp
    rw [Finset.sum_congr rfl hc, Finset.sum_comm, Finset.mul_sum]
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]

theorem midFreqs_eq_disjoint_dyadic {x J C D : ℝ} (hx : Real.exp 1 ≤ x) (hJ : 1 ≤ J)
    (hC : 1 / 2 ≤ C) (hD : 1 / 2 ≤ D) :
    let H := freqCut x J C D
    let TJ := (8 * J * Real.log x) ^ 2
    let Pmax := 5 * C / (2 * D) * TJ
    let ks := dyadicKs Pmax
    midFreqs H = (({1, -1} : Finset ℤ) ×ˢ ks).biUnion
      (fun p => signedBlock p.1 (dyadicBlock H ((2 : ℝ) ^ p.2 / 2))) ∧
    ((({1, -1} : Finset ℤ) ×ˢ ks : Finset (ℤ × ℕ)) : Set (ℤ × ℕ)).PairwiseDisjoint
      (fun p => signedBlock p.1 (dyadicBlock H ((2 : ℝ) ^ p.2 / 2))) := by
  intro H TJ Pmax ks
  have hlogx : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hTJ : 0 < TJ := by
    have : 0 < 8 * J * Real.log x := by positivity
    positivity
  have hPmax_pos : 0 < Pmax := by positivity
  have hH_le : (H : ℝ) ≤ Pmax := Nat.floor_le hPmax_pos.le
  constructor
  · ext h
    simp only [midFreqs, mem_erase, mem_Icc, mem_biUnion, mem_product, mem_insert, mem_singleton,
      signedBlock, mem_image, dyadicBlock, mem_filter]
    constructor
    · rintro ⟨h0, hlo, hhi⟩
      set m : ℕ := h.natAbs
      have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 h0)
      have hmH : m ≤ H := by
        have : (m : ℤ) ≤ H := by
          rcases le_or_gt 0 h with hp | hn
          · simpa [m, Int.natAbs_of_nonneg hp] using hhi
          · have : (m : ℤ) = -h := by omega
            omega
        exact_mod_cast this
      set k : ℕ := Nat.clog 2 m
      have h2k_ge : m ≤ 2 ^ k := Nat.le_pow_clog (by norm_num) m
      have h2k_half_lt : (2 : ℝ) ^ k / 2 < (m : ℝ) := by
        by_cases hm_eq : m = 1
        · have hk0 : k = 0 := by simp [k, hm_eq]
          rw [hm_eq, hk0]; norm_num
        · have hm2 : 1 < m := by omega
          have hk1 : 1 ≤ k := Nat.clog_pos (by norm_num) hm2
          have hlt : 2 ^ (k - 1) < m := Nat.pow_pred_clog_lt_self (b := 2) hm2
          have hltR : ((2 ^ (k - 1) : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hlt
          have hpow : (2 : ℝ) ^ k / 2 = ((2 ^ (k - 1) : ℕ) : ℝ) := by
            cases hk_eq : k with
            | zero => omega
            | succ k' => simp [pow_succ]
          linarith
      have h2k_le : (m : ℝ) ≤ 2 * ((2 : ℝ) ^ k / 2) := by
        have : (m : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h2k_ge
        push_cast at this; linarith
      have hk_Pmax : (2 : ℝ) ^ k / 2 < Pmax :=
        lt_of_lt_of_le h2k_half_lt (le_trans (by exact_mod_cast hmH) hH_le)
      have hk_range : k ∈ range (⌈Real.logb 2 (2 * Pmax)⌉₊ + 1) := by
        rw [mem_range]
        have hlt2 : (2 : ℝ) ^ k < 2 * Pmax := by linarith
        have hlog : (k : ℝ) < Real.logb 2 (2 * Pmax) := by
          rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast]
          exact hlt2
        have hceil : k < ⌈Real.logb 2 (2 * Pmax)⌉₊ + 1 := by
          have : (k : ℝ) < (⌈Real.logb 2 (2 * Pmax)⌉₊ : ℝ) + 1 :=
            lt_of_lt_of_le hlog (by linarith [Nat.le_ceil (Real.logb 2 (2 * Pmax))])
          exact_mod_cast this
        exact hceil
      have hk_mem : k ∈ ks := mem_filter.2 ⟨hk_range, hk_Pmax⟩
      rcases lt_or_gt_of_ne h0 with hn | hp
      · refine ⟨(-1, k), ⟨Or.inr rfl, hk_mem⟩, m, ⟨⟨hm1, hmH⟩, h2k_half_lt, h2k_le⟩, ?_⟩
        omega
      · refine ⟨(1, k), ⟨Or.inl rfl, hk_mem⟩, m, ⟨⟨hm1, hmH⟩, h2k_half_lt, h2k_le⟩, ?_⟩
        omega
    · rintro ⟨⟨ε, k⟩, ⟨hε, _⟩, m, ⟨⟨hm1, hmH⟩, _, _⟩, rfl⟩
      rcases hε with rfl | rfl
      · refine ⟨by omega, by omega, by omega⟩
      · refine ⟨by omega, by omega, by omega⟩
  · intro p₁ hp₁ p₂ hp₂ hne
    change Disjoint (signedBlock p₁.1 (dyadicBlock H ((2 : ℝ) ^ p₁.2 / 2)))
      (signedBlock p₂.1 (dyadicBlock H ((2 : ℝ) ^ p₂.2 / 2)))
    rw [Finset.disjoint_left]
    intro h h1 h2
    simp only [signedBlock, mem_image, dyadicBlock, mem_filter, mem_Icc] at h1 h2
    obtain ⟨m₁, ⟨⟨hm1_pos, _⟩, h1_lo, h1_hi⟩, rfl⟩ := h1
    obtain ⟨m₂, ⟨⟨hm2_pos, _⟩, h2_lo, h2_hi⟩, heq⟩ := h2
    simp only [Finset.mem_coe, mem_product, mem_insert, mem_singleton] at hp₁ hp₂
    have hε : p₁.1 = p₂.1 := by
      rcases hp₁.1 with h1' | h1' <;> rcases hp₂.1 with h2' | h2'
      · rw [h1', h2']
      · rw [h1', h2'] at heq; omega
      · rw [h1', h2'] at heq; omega
      · rw [h1', h2']
    have hm : m₁ = m₂ := by
      rcases hp₁.1 with h1' | h1'
      · have h2' : p₂.1 = 1 := hε.symm.trans h1'
        rw [h1', h2'] at heq; omega
      · have h2' : p₂.1 = -1 := hε.symm.trans h1'
        rw [h1', h2'] at heq; omega
    subst hm
    have hk : p₁.2 = p₂.2 := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hle : p₁.2 + 1 ≤ p₂.2 := hlt
        have hpow : (2 : ℝ) ^ (p₁.2 + 1) ≤ (2 : ℝ) ^ p₂.2 :=
          pow_le_pow_right₀ (by norm_num) hle
        rw [pow_succ] at hpow
        linarith
      · have hle : p₂.2 + 1 ≤ p₁.2 := hgt
        have hpow : (2 : ℝ) ^ (p₂.2 + 1) ≤ (2 : ℝ) ^ p₁.2 :=
          pow_le_pow_right₀ (by norm_num) hle
        rw [pow_succ] at hpow
        linarith
    exact hne (Prod.ext hε hk)

theorem norm_poissonSum_midFreqs_le (ψ : ℝ → ℝ) (a : ℤ) (x J C D : ℝ)
    (Sβ : Finset (ℤ × ℕ)) (β : ℤ × ℕ → ℂ)
    (hx : Real.exp 1 ≤ x) (hJ : 1 ≤ J) (hC : 1 / 2 ≤ C) (hD : 1 / 2 ≤ D) :
    let H := freqCut x J C D
    let TJ := (8 * J * Real.log x) ^ 2
    let Pmax := 5 * C / (2 * D) * TJ
    ‖poissonSum ψ a C D Sβ β (midFreqs H)‖ ≤
      ∑ ε ∈ ({1, -1} : Finset ℤ), ∑ k ∈ dyadicKs Pmax,
        ‖poissonSum ψ a C D Sβ β (signedBlock ε (dyadicBlock H ((2 : ℝ) ^ k / 2)))‖ := by
  intro H TJ Pmax
  obtain ⟨heq, hdisj⟩ := midFreqs_eq_disjoint_dyadic hx hJ hC hD
  rw [heq, poissonSum_biUnion ψ a C D Sβ β _ _ hdisj]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_product]

end GoldbachBelowTwo.Spectral.R1b.MidFreq
