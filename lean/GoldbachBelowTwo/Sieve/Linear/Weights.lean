import GoldbachBelowTwo.Sieve.Linear.LinearSieveInduction

/-!
# Rosser–Iwaniec (`β = 2`) divisor weights on an arbitrary set of sifting primes

For disjoint finite sets of primes `Q` (the presieve: full inclusion–exclusion) and `P'`
(Rosser–Iwaniec truncation with predicate `Φ`, e.g. `DPlus D` or `DMinus D`) we define the
divisor weights

`riLam Q P' Φ d = ∑_{S ⊆ Q} ∑_{T ⊆ P', Φ T} [∏(S ∪ T) = d] (-1)^{|S|+|T|}`

and prove, for every sifting set `Q ∪ P'` (dimension, level and `g` arbitrary):

* `riLam_abs_le_one`: `|λ_d| ≤ 1`;
* `riLam_support`: `λ_d ≠ 0 ⟹ d = ∏(S ∪ T)` for an admissible pair, hence squarefree with all
  prime factors in `Q ∪ P'` (`riLam_support_squarefree`, `riLam_support_lt`);
* `riLam_divSum`: `∑_{d ∣ n} λ_d = [Q ∩ R = ∅] · ∑_{T ⊆ P' ∩ R, Φ T} (-1)^{|T|}` with
  `R = primeFactors n`;
* `riLam_upper_pointwise` / `riLam_lower_pointwise`: the sieve inequalities
  `∑_{d∣n} λ⁻_d ≤ [(n, ∏(Q∪P')) = 1] ≤ ∑_{d∣n} λ⁺_d`;
* `riLam_weighted_sum`: `∑_{d<X} λ_d g(d) = V(g,Q) · ∑_{T ⊆ P', Φ T} (-1)^{|T|} ∏_T g` for
  `g` multiplicative on products of distinct primes of `Q ∪ P'`.

The combinatorial input is k2's `rosser_iwaniec_pointwise_upper/lower` and
`ri_main_term_upper_eq/lower_eq` (ported in `Sieve/Linear/RosserIwaniecComb`).
-/

open Finset

namespace GoldbachBelowTwo.Sieve.Linear

open GoldbachBelowTwo.Sieve

noncomputable section

/-- Rosser–Iwaniec divisor weights with full presieve `Q` and truncation `Φ` on `P'`. -/
def riLam (Q P' : Finset ℕ) (Φ : Finset ℕ → Prop) [DecidablePred Φ] (d : ℕ) : ℝ :=
  ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter Φ,
    if ∏ p ∈ S ∪ T, p = d then (-1 : ℝ) ^ (S.card + T.card) else 0

variable {Q P' : Finset ℕ} {Φ : Finset ℕ → Prop} [DecidablePred Φ]

/-- Hypotheses: `Q`, `P'` disjoint sets of primes. -/
structure PrimeSplit (Q P' : Finset ℕ) : Prop where
  primeQ : ∀ p ∈ Q, p.Prime
  primeP : ∀ p ∈ P', p.Prime
  disj : Disjoint Q P'

theorem PrimeSplit.prime_union (h : PrimeSplit Q P') {S T : Finset ℕ} (hS : S ⊆ Q)
    (hT : T ⊆ P') : ∀ p ∈ S ∪ T, p.Prime := by
  intro p hp
  rcases Finset.mem_union.mp hp with h1 | h1
  · exact h.primeQ p (hS h1)
  · exact h.primeP p (hT h1)

theorem PrimeSplit.prod_ne_zero (h : PrimeSplit Q P') {S T : Finset ℕ} (hS : S ⊆ Q)
    (hT : T ⊆ P') : ∏ p ∈ S ∪ T, p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => (h.prime_union hS hT p hp).ne_zero

/-- The pair `(S, T)` is recovered from `∏ (S ∪ T)`. -/
theorem PrimeSplit.pair_unique (h : PrimeSplit Q P') {S T S' T' : Finset ℕ} (hS : S ⊆ Q)
    (hT : T ⊆ P') (hS' : S' ⊆ Q) (hT' : T' ⊆ P')
    (he : ∏ p ∈ S ∪ T, p = ∏ p ∈ S' ∪ T', p) : S = S' ∧ T = T' := by
  have hU : S ∪ T = S' ∪ T' := by
    have h1 := Nat.primeFactors_prod (h.prime_union hS hT)
    have h2 := Nat.primeFactors_prod (h.prime_union hS' hT')
    rw [← h1, ← h2, he]
  have hdQ : ∀ x, x ∈ Q → x ∉ P' := fun x hx hx' =>
    Finset.disjoint_left.mp h.disj hx hx'
  constructor
  · ext x
    constructor
    · intro hx
      have : x ∈ S' ∪ T' := hU ▸ Finset.mem_union_left T hx
      rcases Finset.mem_union.mp this with h1 | h1
      · exact h1
      · exact absurd (hT' h1) (hdQ x (hS hx))
    · intro hx
      have : x ∈ S ∪ T := hU ▸ Finset.mem_union_left T' hx
      rcases Finset.mem_union.mp this with h1 | h1
      · exact h1
      · exact absurd (hT h1) (hdQ x (hS' hx))
  · ext x
    constructor
    · intro hx
      have : x ∈ S' ∪ T' := hU ▸ Finset.mem_union_right S hx
      rcases Finset.mem_union.mp this with h1 | h1
      · exact absurd (hT hx) (hdQ x (hS' h1))
      · exact h1
    · intro hx
      have : x ∈ S ∪ T := hU ▸ Finset.mem_union_right S' hx
      rcases Finset.mem_union.mp this with h1 | h1
      · exact absurd (hT' hx) (hdQ x (hS h1))
      · exact h1

/-- Nonzero weights come from an admissible pair. -/
theorem riLam_support {d : ℕ} (hd : riLam Q P' Φ d ≠ 0) :
    ∃ S ∈ Q.powerset, ∃ T ∈ P'.powerset.filter Φ, ∏ p ∈ S ∪ T, p = d := by
  by_contra hne
  push Not at hne
  apply hd
  unfold riLam
  refine Finset.sum_eq_zero fun S hS => Finset.sum_eq_zero fun T hT => ?_
  rw [if_neg (hne S hS T hT)]

theorem riLam_abs_le_one (h : PrimeSplit Q P') (d : ℕ) : |riLam Q P' Φ d| ≤ 1 := by
  by_cases hd : riLam Q P' Φ d = 0
  · rw [hd]; norm_num
  obtain ⟨S₀, hS₀, T₀, hT₀, he⟩ := riLam_support hd
  have hS₀Q : S₀ ⊆ Q := Finset.mem_powerset.mp hS₀
  have hT₀P : T₀ ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT₀).1
  have hval : riLam Q P' Φ d = (-1 : ℝ) ^ (S₀.card + T₀.card) := by
    unfold riLam
    rw [Finset.sum_eq_single S₀]
    · rw [Finset.sum_eq_single T₀]
      · rw [if_pos he]
      · intro T hT hne
        rw [if_neg]
        intro he'
        have hTP : T ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        exact hne (h.pair_unique hS₀Q hTP hS₀Q hT₀P (he'.trans he.symm)).2
      · intro hn; exact absurd hT₀ hn
    · intro S hS hne
      refine Finset.sum_eq_zero fun T hT => ?_
      rw [if_neg]
      intro he'
      have hSQ : S ⊆ Q := Finset.mem_powerset.mp hS
      have hTP : T ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      exact hne (h.pair_unique hSQ hTP hS₀Q hT₀P (he'.trans he.symm)).1
    · intro hn; exact absurd hS₀ hn
  rw [hval, abs_pow, abs_neg, abs_one, one_pow]

theorem riLam_support_squarefree (h : PrimeSplit Q P') {d : ℕ} (hd : riLam Q P' Φ d ≠ 0) :
    Squarefree d ∧ 0 < d ∧ ∀ p, p.Prime → p ∣ d → p ∈ Q ∪ P' := by
  obtain ⟨S, hS, T, hT, rfl⟩ := riLam_support hd
  have hSQ : S ⊆ Q := Finset.mem_powerset.mp hS
  have hTP : T ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hpr := h.prime_union hSQ hTP
  refine ⟨?_, Nat.pos_of_ne_zero (h.prod_ne_zero hSQ hTP), ?_⟩
  · exact Finset.squarefree_prod_of_pairwise_isCoprime
      (fun p hp q hq hpq => Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hpr p hp) (hpr q hq)).mpr hpq))
      fun p hp => (hpr p hp).prime.squarefree
  · intro p hp hpd
    have : p ∈ (∏ q ∈ S ∪ T, q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hpd, h.prod_ne_zero hSQ hTP⟩
    rw [Nat.primeFactors_prod hpr] at this
    exact Finset.union_subset_union hSQ hTP this

/-- Divisor sum of the weights. -/
theorem riLam_divSum (h : PrimeSplit Q P') {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, riLam Q P' Φ d =
      (∑ S ∈ (Q ∩ n.primeFactors).powerset, (-1 : ℝ) ^ S.card) *
        ∑ T ∈ ((P' ∩ n.primeFactors).powerset.filter Φ), (-1 : ℝ) ^ T.card := by
  classical
  set R := n.primeFactors
  have hstep : ∑ d ∈ n.divisors, riLam Q P' Φ d =
      ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter Φ,
        if S ⊆ R ∧ T ⊆ R then (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ T.card else 0 := by
    unfold riLam
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hSQ : S ⊆ Q := Finset.mem_powerset.mp hS
    have hTP : T ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    rw [Finset.sum_ite_eq]
    have hiff : (∏ p ∈ S ∪ T, p) ∈ n.divisors ↔ S ⊆ R ∧ T ⊆ R := by
      rw [Nat.mem_divisors]
      have hpr := h.prime_union hSQ hTP
      rw [← forall_dvd_iff_prod_dvd_of_prime hpr n]
      constructor
      · rintro ⟨hall, -⟩
        refine ⟨fun p hp => ?_, fun p hp => ?_⟩
        · exact Nat.mem_primeFactors.mpr
            ⟨hpr p (Finset.mem_union_left T hp), hall p (Finset.mem_union_left T hp), hn⟩
        · exact Nat.mem_primeFactors.mpr
            ⟨hpr p (Finset.mem_union_right S hp), hall p (Finset.mem_union_right S hp), hn⟩
      · rintro ⟨h1, h2⟩
        refine ⟨fun p hp => ?_, hn⟩
        rcases Finset.mem_union.mp hp with hp | hp
        · exact (Nat.mem_primeFactors.mp (h1 hp)).2.1
        · exact (Nat.mem_primeFactors.mp (h2 hp)).2.1
    by_cases hc : S ⊆ R ∧ T ⊆ R
    · rw [if_pos (hiff.mpr hc), if_pos hc, pow_add]
    · rw [if_neg (fun h' => hc (hiff.mp h')), if_neg hc]
  have hQ : Q.powerset.filter (· ⊆ R) = (Q ∩ R).powerset := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
  have hP : (P'.powerset.filter Φ).filter (· ⊆ R) = (P' ∩ R).powerset.filter Φ := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]; tauto
  rw [hstep, ← hQ, ← hP, Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
  by_cases hS : S ⊆ R <;> by_cases hT : T ⊆ R <;> simp [hS, hT]

theorem sum_powerset_neg_one_real (x : Finset ℕ) :
    ∑ S ∈ x.powerset, (-1 : ℝ) ^ S.card = if x = ∅ then 1 else 0 := by
  have h := Finset.sum_powerset_neg_one_pow_card (x := x)
  have h' : ((∑ m ∈ x.powerset, (-1 : ℤ) ^ m.card : ℤ) : ℝ) =
      ((if x = ∅ then (1 : ℤ) else 0 : ℤ) : ℝ) := by rw [h]
  push_cast at h'
  rw [h']

/-- Indicator of `(n, ∏(Q ∪ P')) = 1`. -/
def coprimeInd (Q P' : Finset ℕ) (n : ℕ) : ℝ :=
  if (Q ∪ P') ∩ n.primeFactors = ∅ then 1 else 0

/-- **Upper sieve inequality** for the Rosser–Iwaniec weights `λ⁺ = riLam Q P' (DPlus D)`. -/
theorem riLam_upper_pointwise (h : PrimeSplit Q P') (D : ℝ) (hD : 1 ≤ D) {n : ℕ}
    (hn : n ≠ 0) : coprimeInd Q P' n ≤ ∑ d ∈ n.divisors, riLam Q P' (DPlus D) d := by
  rw [riLam_divSum h hn, sum_powerset_neg_one_real]
  unfold coprimeInd
  by_cases hQR : Q ∩ n.primeFactors = ∅
  · rw [if_pos hQR, one_mul]
    have hPpos : ∀ p ∈ P' ∩ n.primeFactors, 1 ≤ p := fun p hp =>
      (h.primeP p (Finset.mem_inter.mp hp).1).one_lt.le
    have hRI := rosser_iwaniec_pointwise_upper (P' ∩ n.primeFactors) D hPpos hD
    refine le_trans ?_ hRI
    have : (Q ∪ P') ∩ n.primeFactors = P' ∩ n.primeFactors := by
      rw [Finset.union_inter_distrib_right, hQR, Finset.empty_union]
    rw [this]
  · rw [if_neg hQR, zero_mul]
    have : (Q ∪ P') ∩ n.primeFactors ≠ ∅ := by
      intro h0; apply hQR
      apply Finset.subset_empty.mp
      rw [← h0]
      exact Finset.inter_subset_inter_right Finset.subset_union_left
    rw [if_neg this]

/-- **Lower sieve inequality** for the Rosser–Iwaniec weights `λ⁻ = riLam Q P' (DMinus D)`. -/
theorem riLam_lower_pointwise (h : PrimeSplit Q P') (D : ℝ) (hD : 1 ≤ D) {n : ℕ}
    (hn : n ≠ 0) : ∑ d ∈ n.divisors, riLam Q P' (DMinus D) d ≤ coprimeInd Q P' n := by
  rw [riLam_divSum h hn, sum_powerset_neg_one_real]
  unfold coprimeInd
  by_cases hQR : Q ∩ n.primeFactors = ∅
  · rw [if_pos hQR, one_mul]
    have hPpos : ∀ p ∈ P' ∩ n.primeFactors, 1 ≤ p := fun p hp =>
      (h.primeP p (Finset.mem_inter.mp hp).1).one_lt.le
    have hRI := rosser_iwaniec_pointwise_lower (P' ∩ n.primeFactors) D hPpos hD
    have hRI' : (∑ S ∈ (P' ∩ n.primeFactors).powerset.filter (DMinus D), (-1 : ℝ) ^ S.card) ≤
        if P' ∩ n.primeFactors = ∅ then (1 : ℝ) else 0 := by
      have hc : ((∑ S ∈ (P' ∩ n.primeFactors).powerset.filter (DMinus D), (-1 : ℤ) ^ S.card
          : ℤ) : ℝ) ≤ ((if P' ∩ n.primeFactors = ∅ then (1 : ℤ) else 0 : ℤ) : ℝ) :=
        Int.cast_le.mpr hRI
      push_cast at hc
      exact hc
    have : (Q ∪ P') ∩ n.primeFactors = P' ∩ n.primeFactors := by
      rw [Finset.union_inter_distrib_right, hQR, Finset.empty_union]
    rw [this]
    exact hRI'
  · rw [if_neg hQR, zero_mul]
    split_ifs <;> norm_num

/-- Weighted sum of the weights against any `f`, when all admissible products are `< X`. -/
theorem riLam_weighted_sum (h : PrimeSplit Q P') (f : ℕ → ℝ) {X : ℕ}
    (hX : ∀ S ⊆ Q, ∀ T ⊆ P', Φ T → ∏ p ∈ S ∪ T, p < X) :
    ∑ d ∈ Finset.range X, riLam Q P' Φ d * f d =
      ∑ S ∈ Q.powerset, ∑ T ∈ P'.powerset.filter Φ,
        (-1 : ℝ) ^ (S.card + T.card) * f (∏ p ∈ S ∪ T, p) := by
  unfold riLam
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hSQ : S ⊆ Q := Finset.mem_powerset.mp hS
  have hTP : T ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hmem : ∏ p ∈ S ∪ T, p ∈ Finset.range X :=
    Finset.mem_range.mpr (hX S hSQ T hTP (Finset.mem_filter.mp hT).2)
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq _ _ (fun d => (-1 : ℝ) ^ (S.card + T.card) * f d), if_pos hmem]

/-- Factorisation of the weighted sum for `f` multiplicative on products of distinct primes. -/
theorem riLam_weighted_sum_mul (h : PrimeSplit Q P') (f g : ℕ → ℝ) {X : ℕ}
    (hX : ∀ S ⊆ Q, ∀ T ⊆ P', Φ T → ∏ p ∈ S ∪ T, p < X)
    (hf : ∀ R : Finset ℕ, (∀ p ∈ R, p.Prime) → f (∏ p ∈ R, p) = ∏ p ∈ R, g p) :
    ∑ d ∈ Finset.range X, riLam Q P' Φ d * f d =
      sieveV g Q * ∑ T ∈ P'.powerset.filter Φ, (-1 : ℝ) ^ T.card * ∏ p ∈ T, g p := by
  rw [riLam_weighted_sum h f hX, sieveV_eq_sum_powerset, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun T hT => ?_
  have hSQ : S ⊆ Q := Finset.mem_powerset.mp hS
  have hTP : T ⊆ P' := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
  have hST : Disjoint S T :=
    Finset.disjoint_of_subset_left hSQ (Finset.disjoint_of_subset_right hTP h.disj)
  rw [hf _ (h.prime_union hSQ hTP), Finset.prod_union hST, pow_add]
  ring

/-- Support bound for the upper weights: `d < (∏ Q) · D`. -/
theorem riLam_upper_prod_lt (D : ℝ) (hD : 1 < D) {S T : Finset ℕ} (hS : S ⊆ Q)
    (hQpos : ∀ p ∈ Q, 1 ≤ p) (hdisj : Disjoint S T) (hT : DPlus D T) :
    ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) < (∏ p ∈ Q, (p : ℝ)) * D := by
  push_cast
  rw [Finset.prod_union hdisj]
  have hSle : ∏ p ∈ S, (p : ℝ) ≤ ∏ p ∈ Q, (p : ℝ) := by
    have : ∏ p ∈ S, p ≤ ∏ p ∈ Q, p :=
      Finset.prod_le_prod_of_subset_of_one_le hS (fun p hp _ => hQpos p hp)
    have h2 := (Nat.cast_le (α := ℝ)).mpr this
    push_cast at h2
    exact h2
  have hSpos : 0 < ∏ p ∈ S, (p : ℝ) :=
    Finset.prod_pos fun p hp => by have := hQpos p (hS hp); positivity
  have hT' := DPlus_prod_lt D T hD hT
  calc (∏ p ∈ S, (p : ℝ)) * ∏ p ∈ T, (p : ℝ) < (∏ p ∈ S, (p : ℝ)) * D :=
        mul_lt_mul_of_pos_left hT' hSpos
    _ ≤ (∏ p ∈ Q, (p : ℝ)) * D := mul_le_mul_of_nonneg_right hSle (by linarith)

/-- Support bound for the lower weights: `d < (∏ Q) · D` when every `p ∈ P'` is `< D`. -/
theorem riLam_lower_prod_lt (D : ℝ) (hD : 1 < D) {S T : Finset ℕ} (hS : S ⊆ Q)
    (hQpos : ∀ p ∈ Q, 1 ≤ p) (hdisj : Disjoint S T) (hTP : T ⊆ P')
    (hPD : ∀ p ∈ P', (p : ℝ) < D) (hT : DMinus D T) :
    ((∏ p ∈ S ∪ T, p : ℕ) : ℝ) < (∏ p ∈ Q, (p : ℝ)) * D := by
  push_cast
  rw [Finset.prod_union hdisj]
  have hSle : ∏ p ∈ S, (p : ℝ) ≤ ∏ p ∈ Q, (p : ℝ) := by
    have : ∏ p ∈ S, p ≤ ∏ p ∈ Q, p :=
      Finset.prod_le_prod_of_subset_of_one_le hS (fun p hp _ => hQpos p hp)
    have h2 := (Nat.cast_le (α := ℝ)).mpr this
    push_cast at h2
    exact h2
  have hSpos : 0 < ∏ p ∈ S, (p : ℝ) :=
    Finset.prod_pos fun p hp => by have := hQpos p (hS hp); positivity
  have hT' := DMinus_prod_lt D T hD hT (fun _ p hp => hPD p (hTP hp))
  calc (∏ p ∈ S, (p : ℝ)) * ∏ p ∈ T, (p : ℝ) < (∏ p ∈ S, (p : ℝ)) * D :=
        mul_lt_mul_of_pos_left hT' hSpos
    _ ≤ (∏ p ∈ Q, (p : ℝ)) * D := mul_le_mul_of_nonneg_right hSle (by linarith)

end

end GoldbachBelowTwo.Sieve.Linear
