import GoldbachBelowTwo.Distribution.Statements

/-!
# R2, step 1: Cauchy–Schwarz opening of the convolution (Chan App. A, first Cauchy)

The convolution `localConvolution` (`dist-convolution`) is rewritten with the outer pair
`(q, m)` (the `γ₁`-modulus and the long variable) outside, and the inner moduli `(s, r)` and
the short variable `n` inside:
```
conv = ∑_{q ∼ Q, m ∼ V} γ₁(q) β(m) X(q, m),
X(q, m) = ∑_{s ∼ S, r ∼ R} γ₂(s) γ₃(r) ∑_{n ∼ U} α(n) (1_{nm ≡ N (qsr)} - 1_{(nm,qsr)=1}/φ(qsr)).
```
Cauchy–Schwarz in `(q, m)` and the smooth majorant `ψ(q/Q) ψ(m/V)` (`ψ = 1` on `[1,2]`,
`ψ ≥ 0`) give (`dispersion_cauchy`, **proved**)
```
conv² ≤ (#dyadic Q · ∑_{m ∼ V} τ(m)^{2B}) · ∑_{1 ≤ q ≤ 5Q/2, 1 ≤ m ≤ 5V/2} ψ(q/Q) ψ(m/V) X(q,m)².
```
This is the "first Cauchy inequality keeping the `s`-sum inside the square" of
`distribution.tex` (two cusps paragraph) and medium.md (10) ("初次Cauchy").
-/

open Finset Real

namespace GoldbachBelowTwo.Distribution.R2

open GoldbachBelowTwo.Distribution

/-- Inner modulus pairs `(s, r)`. -/
noncomputable def innerPairs (S R : ℝ) : Finset (ℕ × ℕ) := dyadic S ×ˢ dyadic R

/-- Outer pairs `(q, m)` (support of `γ₁(q) β(m)`). -/
noncomputable def outerPairs (Q V : ℝ) : Finset (ℕ × ℕ) := dyadic Q ×ˢ dyadic V

/-- Outer modulus range coprime to `N`: `1 ≤ q ≤ 5Q/2`, `(q, N) = 1`. -/
noncomputable def smoothQ (N : ℕ) (Q : ℝ) : Finset ℕ :=
  (Icc 1 ⌊5 * Q / 2⌋₊).filter (fun q => q.Coprime N)

/-- The smoothed outer range `1 ≤ q ≤ 5Q/2` with `(q, N) = 1`, and `1 ≤ m ≤ 5V/2`
(support of `1_{(q,N)=1} ψ(q/Q) ψ(m/V)`). -/
noncomputable def smoothPairs (N : ℕ) (Q V : ℝ) : Finset (ℕ × ℕ) :=
  smoothQ N Q ×ˢ Icc 1 ⌊5 * V / 2⌋₊

open Classical in
/-- `1_{v ≡ N (d)}`. -/
noncomputable def congInd (N v d : ℕ) : ℝ := if v ≡ N [MOD d] then 1 else 0

open Classical in
/-- `1_{v ≠ N ∧ v ≡ N (d)}` (equal products `n * m = N` excluded before Cauchy). -/
noncomputable def congIndNe (N v d : ℕ) : ℝ := if v ≠ N ∧ v ≡ N [MOD d] then 1 else 0

open Classical in
/-- `1_{(v,d)=1}/φ(d)`. -/
noncomputable def mainInd (v d : ℕ) : ℝ := (if v.Coprime d then 1 else 0) / (Nat.totient d : ℝ)

/-- The inner sum `X(q, m)` with equal products `n * m = N` excluded. -/
noncomputable def dispInner (N : ℕ) (U S R : ℝ) (α γ₂ γ₃ : ℕ → ℝ) (q m : ℕ) : ℝ :=
  ∑ sr ∈ innerPairs S R, γ₂ sr.1 * γ₃ sr.2 *
    ∑ n ∈ dyadic U, α n * (congIndNe N (n * m) (q * sr.1 * sr.2) - mainInd (n * m) (q * sr.1 * sr.2))

/-- The smooth outer weight `ψ(q/Q) ψ(m/V)`. -/
noncomputable def outerWeight (ψ : ℝ → ℝ) (Q V : ℝ) (qm : ℕ × ℕ) : ℝ :=
  ψ (qm.1 / Q) * ψ (qm.2 / V)

/-- The dispersion sum `Σ = ∑_{(q,N)=1} ψ(q/Q) ψ(m/V) X(q,m)²`. -/
noncomputable def dispSum (ψ : ℝ → ℝ) (N : ℕ) (U V Q S R : ℝ) (α γ₂ γ₃ : ℕ → ℝ) : ℝ :=
  ∑ qm ∈ smoothPairs N Q V, outerWeight ψ Q V qm * dispInner N U S R α γ₂ γ₃ qm.1 qm.2 ^ 2

/-- `∑_{m ∼ V} τ(m)^{2B}`. -/
noncomputable def betaMoment (V B : ℝ) : ℝ := ∑ m ∈ dyadic V, tau m ^ (2 * B)

/-- The outer Cauchy factor `#(dyadic Q) · ∑_{m∼V} τ(m)^{2B}`. -/
noncomputable def outerMoment (Q V B : ℝ) : ℝ := ((dyadic Q).card : ℝ) * betaMoment V B

open Classical in
/-- The equal-product part (`n * m = N`) of `localConvolution`, separated before Cauchy. -/
noncomputable def eqProdConv (N : ℕ) (U V Q S R : ℝ) (α β γ₁ γ₂ γ₃ : ℕ → ℝ) : ℝ :=
  ∑ q ∈ dyadic Q, ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, γ₁ q * γ₂ s * γ₃ r *
    ∑ n ∈ dyadic U, ∑ m ∈ dyadic V, α n * β m * (if n * m = N then 1 else 0)

/-- The non-equal-product convolution, arranged with `(q, m)` outside. -/
noncomputable def neqProdConv (N : ℕ) (U V Q S R : ℝ) (α β γ₁ γ₂ γ₃ : ℕ → ℝ) : ℝ :=
  ∑ qm ∈ outerPairs Q V, (γ₁ qm.1 * β qm.2) * dispInner N U S R α γ₂ γ₃ qm.1 qm.2

/-- **Splitting out equal products `n * m = N` before Cauchy.** -/
theorem localConvolution_eq_add_eqProd (N : ℕ) (U V Q S R : ℝ) (α β γ₁ γ₂ γ₃ : ℕ → ℝ) :
    localConvolution N U V Q S R α β γ₁ γ₂ γ₃ =
      eqProdConv N U V Q S R α β γ₁ γ₂ γ₃ + neqProdConv N U V Q S R α β γ₁ γ₂ γ₃ := by
  have hneq : neqProdConv N U V Q S R α β γ₁ γ₂ γ₃ =
      ∑ q ∈ dyadic Q, ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, γ₁ q * γ₂ s * γ₃ r *
        ∑ n ∈ dyadic U, ∑ m ∈ dyadic V, α n * β m *
          (congIndNe N (n * m) (q * s * r) - mainInd (n * m) (q * s * r)) := by
    unfold neqProdConv dispInner outerPairs innerPairs
    simp_rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hneq]
  unfold localConvolution eqProdConv
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold congIndNe mainInd
  by_cases heq : n * m = N
  · simp only [heq, Nat.ModEq.refl, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    ring
  · by_cases hmod : n * m ≡ N [MOD q * s * r]
    · simp only [heq, hmod, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      ring
    · simp only [heq, hmod, ne_eq, not_false_eq_true, and_false, ↓reduceIte]
      ring

/-- **Weighted Cauchy–Schwarz** with a weight that is `1` on the support and `≥ 0` on a
larger range. -/
theorem cauchy_open {ι : Type*} (M M' : Finset ι) (hM : M ⊆ M') (w b X : ι → ℝ)
    (hw0 : ∀ i ∈ M', 0 ≤ w i) (hw1 : ∀ i ∈ M, w i = 1) :
    (∑ i ∈ M, b i * X i) ^ 2 ≤ (∑ i ∈ M, b i ^ 2) * ∑ i ∈ M', w i * X i ^ 2 := by
  refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq M b X)
    (mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun i _ => sq_nonneg _))
  calc ∑ i ∈ M, X i ^ 2 = ∑ i ∈ M, w i * X i ^ 2 :=
        Finset.sum_congr rfl fun i hi => by rw [hw1 i hi, one_mul]
    _ ≤ ∑ i ∈ M', w i * X i ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hM fun i hi _ =>
          mul_nonneg (hw0 i hi) (sq_nonneg _)

theorem mem_dyadic_bounds {Y : ℝ} {m : ℕ} (h : m ∈ dyadic Y) :
    0 < Y ∧ Y ≤ m ∧ (m : ℝ) < 2 * Y := by
  unfold dyadic at h
  rw [Finset.mem_Ico] at h
  have h1 : Y ≤ m := Nat.ceil_le.1 h.1
  have h2 : (m : ℝ) < 2 * Y := Nat.lt_ceil.1 h.2
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact ⟨by linarith, h1, h2⟩

theorem dyadic_subset_Icc (Y : ℝ) : dyadic Y ⊆ Icc 1 ⌊5 * Y / 2⌋₊ := by
  intro m hm
  obtain ⟨h0, h1, h2⟩ := mem_dyadic_bounds hm
  rw [Finset.mem_Icc]
  constructor
  · have : (0 : ℝ) < m := lt_of_lt_of_le h0 h1
    have : 0 < m := by exact_mod_cast this
    omega
  · exact Nat.le_floor (by linarith)

theorem psi_eq_one_of_mem_dyadic {ψ : ℝ → ℝ} (hψ : ∀ x, 1 ≤ x → x ≤ 2 → ψ x = 1)
    {Y : ℝ} {m : ℕ} (h : m ∈ dyadic Y) : ψ (m / Y) = 1 := by
  obtain ⟨h0, h1, h2⟩ := mem_dyadic_bounds h
  exact hψ _ ((le_div_iff₀ h0).2 (by linarith)) ((div_le_iff₀ h0).2 (by linarith))

theorem sq_le_tau_rpow {β : ℕ → ℝ} {B : ℝ} (hβ : ∀ m, |β m| ≤ tau m ^ B) (m : ℕ) :
    β m ^ 2 ≤ tau m ^ (2 * B) := by
  have ht : 0 ≤ tau m := Nat.cast_nonneg _
  have h1 : β m ^ 2 = |β m| ^ 2 := (sq_abs _).symm
  rw [h1, show 2 * B = B * (2 : ℕ) by push_cast; ring, Real.rpow_mul_natCast ht]
  exact pow_le_pow_left₀ (abs_nonneg _) (hβ m) 2

theorem dispSum_nonneg {ψ : ℝ → ℝ} (hψ0 : ∀ x, 0 ≤ ψ x) (N : ℕ) (U V Q S R : ℝ)
    (α γ₂ γ₃ : ℕ → ℝ) : 0 ≤ dispSum ψ N U V Q S R α γ₂ γ₃ :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hψ0 _) (hψ0 _)) (sq_nonneg _)

/-- **Step (1), proved: the first Cauchy inequality** (on `neqProdConv`, retaining `(q, N) = 1`). -/
theorem dispersion_cauchy {ψ : ℝ → ℝ} (hψ1 : ∀ x, 1 ≤ x → x ≤ 2 → ψ x = 1)
    (hψ0 : ∀ x, 0 ≤ ψ x) {B : ℝ} (N : ℕ) (U V Q S R : ℝ) (α β γ₁ γ₂ γ₃ : ℕ → ℝ)
    (hγ₁ : ∀ n, |γ₁ n| ≤ 1) (hγ₁_cop : ∀ n, γ₁ n ≠ 0 → n.Coprime N)
    (hβ : ∀ m, |β m| ≤ tau m ^ B) :
    neqProdConv N U V Q S R α β γ₁ γ₂ γ₃ ^ 2 ≤
      outerMoment Q V B * dispSum ψ N U V Q S R α γ₂ γ₃ := by
  set M := (dyadic Q).filter (fun q => q.Coprime N) ×ˢ dyadic V with hM_def
  have hrestrict : neqProdConv N U V Q S R α β γ₁ γ₂ γ₃ =
      ∑ qm ∈ M, (γ₁ qm.1 * β qm.2) * dispInner N U S R α γ₂ γ₃ qm.1 qm.2 := by
    unfold neqProdConv outerPairs
    symm
    refine Finset.sum_subset
      (Finset.product_subset_product (Finset.filter_subset _ _) Subset.rfl) ?_
    intro qm hqm hnot
    simp only [hM_def, Finset.mem_product, Finset.mem_filter] at hqm hnot
    have hq0 : γ₁ qm.1 = 0 := by
      by_contra hne
      exact hnot ⟨⟨hqm.1, hγ₁_cop qm.1 hne⟩, hqm.2⟩
    rw [hq0, zero_mul, zero_mul]
  rw [hrestrict]
  have hsub : M ⊆ smoothPairs N Q V := by
    refine Finset.product_subset_product ?_ (dyadic_subset_Icc V)
    intro q hq
    simp only [smoothQ, Finset.mem_filter] at hq ⊢
    exact ⟨dyadic_subset_Icc Q hq.1, hq.2⟩
  refine le_trans (cauchy_open M (smoothPairs N Q V) hsub (outerWeight ψ Q V)
    (fun qm => γ₁ qm.1 * β qm.2) (fun qm => dispInner N U S R α γ₂ γ₃ qm.1 qm.2)
    (fun i _ => mul_nonneg (hψ0 _) (hψ0 _)) ?_) ?_
  · intro qm hqm
    simp only [hM_def, Finset.mem_product, Finset.mem_filter] at hqm
    unfold outerWeight
    rw [psi_eq_one_of_mem_dyadic hψ1 hqm.1.1, psi_eq_one_of_mem_dyadic hψ1 hqm.2, one_mul]
  · refine mul_le_mul_of_nonneg_right ?_ (dispSum_nonneg hψ0 N U V Q S R α γ₂ γ₃)
    have hle_outer : ∑ qm ∈ M, (γ₁ qm.1 * β qm.2) ^ 2 ≤
        ∑ qm ∈ outerPairs Q V, (γ₁ qm.1 * β qm.2) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.product_subset_product (Finset.filter_subset _ _) Subset.rfl)
        (fun _ _ _ => sq_nonneg _)
    refine le_trans hle_outer ?_
    unfold outerPairs outerMoment betaMoment
    rw [Finset.sum_product, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    have hg : γ₁ q ^ 2 ≤ 1 := by
      have := sq_abs (γ₁ q)
      nlinarith [abs_nonneg (γ₁ q), hγ₁ q]
    have hb := sq_le_tau_rpow hβ m
    have hb0 : 0 ≤ β m ^ 2 := sq_nonneg _
    rw [mul_pow]
    simp only [Nat.cast_one, one_mul]
    nlinarith

/-- Pointwise bound on the equal-product part removed before Cauchy:
`|eqProdConv| ≤ #(dyadic Q) * #(dyadic S) * #(dyadic R) * τ(N)^(B+1)`. -/
theorem abs_eqProdConv_le {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 0 < N)
    (U V Q S R : ℝ) (α β γ₁ γ₂ γ₃ : ℕ → ℝ)
    (hα : ∀ n, |α n| ≤ 1) (hβ : ∀ m, |β m| ≤ tau m ^ B)
    (hγ₁ : ∀ n, |γ₁ n| ≤ 1) (hγ₂ : ∀ n, |γ₂ n| ≤ 1) (hγ₃ : ∀ n, |γ₃ n| ≤ 1) :
    |eqProdConv N U V Q S R α β γ₁ γ₂ γ₃| ≤
      ((dyadic Q).card : ℝ) * ((dyadic S).card : ℝ) * ((dyadic R).card : ℝ) *
        tau N ^ (B + 1) := by
  have hinner : |∑ n ∈ dyadic U, ∑ m ∈ dyadic V, α n * β m * (if n * m = N then 1 else 0)| ≤
      tau N ^ (B + 1) := by
    have htauN0 : 0 ≤ tau N := Nat.cast_nonneg _
    have hstep1 : |∑ n ∈ dyadic U, ∑ m ∈ dyadic V, α n * β m * (if n * m = N then 1 else 0)| ≤
        ∑ n ∈ dyadic U, ∑ m ∈ dyadic V, if n * m = N then tau N ^ B else 0 := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun n _ => ?_)
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ => ?_)
      by_cases hnm : n * m = N
      · simp only [hnm, ↓reduceIte, mul_one, abs_mul]
        have hm_dvd : m ∣ N := ⟨n, by rw [mul_comm, hnm]⟩
        have htau_le : tau m ≤ tau N := by
          unfold tau
          exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hN.ne' hm_dvd)
        have hb_le : |β m| ≤ tau N ^ B :=
          le_trans (hβ m) (Real.rpow_le_rpow (Nat.cast_nonneg _) htau_le hB)
        calc |α n| * |β m| ≤ 1 * tau N ^ B :=
              mul_le_mul (hα n) hb_le (abs_nonneg _) zero_le_one
          _ = tau N ^ B := one_mul _
      · simp only [hnm, ↓reduceIte, mul_zero, abs_zero, le_refl]
    have hstep2 : ∑ n ∈ dyadic U, ∑ m ∈ dyadic V, (if n * m = N then tau N ^ B else 0) ≤
        ∑ n ∈ N.divisors, tau N ^ B := by
      have hterm : ∀ n ∈ dyadic U,
          (∑ m ∈ dyadic V, if n * m = N then tau N ^ B else 0) ≤
            if n ∈ N.divisors then tau N ^ B else 0 := by
        intro n hn
        have hn0 : 0 < n := by
          have hb := mem_dyadic_bounds hn
          exact_mod_cast lt_of_lt_of_le hb.1 hb.2.1
        by_cases hnd : n ∈ N.divisors
        · simp only [hnd, ↓reduceIte]
          have hdiv : n ∣ N := Nat.dvd_of_mem_divisors hnd
          have huniq : ∀ m ∈ dyadic V, (if n * m = N then tau N ^ B else 0) =
              if m = N / n then tau N ^ B else 0 := fun m _ => by
            have hiff : n * m = N ↔ m = N / n :=
              ⟨fun h => by rw [← h, Nat.mul_div_cancel_left m hn0],
               fun h => by rw [h, Nat.mul_div_cancel' hdiv]⟩
            simp only [hiff]
          rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq']
          split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg htauN0 B]
        · simp only [hnd, ↓reduceIte]
          have hzero : ∀ m ∈ dyadic V, (if n * m = N then tau N ^ B else 0) = 0 := fun m _ => by
            have hne : n * m ≠ N := fun heq => hnd (Nat.mem_divisors.2 ⟨⟨m, heq.symm⟩, hN.ne'⟩)
            simp [hne]
          rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
      calc ∑ n ∈ dyadic U, ∑ m ∈ dyadic V, (if n * m = N then tau N ^ B else 0)
          ≤ ∑ n ∈ dyadic U, if n ∈ N.divisors then tau N ^ B else 0 := Finset.sum_le_sum hterm
        _ = ∑ n ∈ (dyadic U).filter (fun n => n ∈ N.divisors), tau N ^ B := by
            rw [Finset.sum_filter]
        _ ≤ ∑ n ∈ N.divisors, tau N ^ B :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.1 hn).2)
              (fun _ _ _ => Real.rpow_nonneg htauN0 B)
    have hstep3 : ∑ _n ∈ N.divisors, tau N ^ B = tau N ^ (B + 1) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have htau_pos : 0 < tau N := lt_of_lt_of_le zero_lt_one (one_le_tau hN)
      rw [Real.rpow_add htau_pos, Real.rpow_one, mul_comm]; rfl
    linarith
  unfold eqProdConv
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc ∑ q ∈ dyadic Q, _
      ≤ ∑ _q ∈ dyadic Q, (((dyadic S).card : ℝ) * (((dyadic R).card : ℝ) * tau N ^ (B + 1))) := by
        refine Finset.sum_le_sum fun q _ => le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        calc ∑ s ∈ dyadic S, _
            ≤ ∑ _s ∈ dyadic S, (((dyadic R).card : ℝ) * tau N ^ (B + 1)) := by
              refine Finset.sum_le_sum fun s _ => le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
              calc ∑ r ∈ dyadic R, _
                  ≤ ∑ _r ∈ dyadic R, tau N ^ (B + 1) := by
                    refine Finset.sum_le_sum fun r _ => ?_
                    rw [abs_mul, abs_mul, abs_mul]
                    have hγ : |γ₁ q| * |γ₂ s| * |γ₃ r| ≤ 1 := by
                      have h12 : |γ₁ q| * |γ₂ s| ≤ 1 := by
                        calc |γ₁ q| * |γ₂ s| ≤ 1 * 1 :=
                              mul_le_mul (hγ₁ q) (hγ₂ s) (abs_nonneg _) zero_le_one
                          _ = 1 := one_mul 1
                      calc |γ₁ q| * |γ₂ s| * |γ₃ r| ≤ 1 * 1 :=
                            mul_le_mul h12 (hγ₃ r) (abs_nonneg _) zero_le_one
                        _ = 1 := one_mul 1
                    calc |γ₁ q| * |γ₂ s| * |γ₃ r| * _
                        ≤ 1 * tau N ^ (B + 1) :=
                          mul_le_mul hγ hinner (abs_nonneg _) zero_le_one
                      _ = tau N ^ (B + 1) := one_mul _
                _ = ((dyadic R).card : ℝ) * tau N ^ (B + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((dyadic S).card : ℝ) * (((dyadic R).card : ℝ) * tau N ^ (B + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((dyadic Q).card : ℝ) * ((dyadic S).card : ℝ) * ((dyadic R).card : ℝ) *
          tau N ^ (B + 1) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end GoldbachBelowTwo.Distribution.R2
