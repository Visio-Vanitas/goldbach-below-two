import GoldbachBelowTwo.Core.Split
import GoldbachBelowTwo.External.AllEvenCellPremises
import GoldbachBelowTwo.External.Premises
import GoldbachBelowTwo.Certificates.AllEvenCells.ExpSound
import GoldbachBelowTwo.Analytic.EulerGamma

/-!
# The finite range of Theorem 4.1 from the fine premises (paper §4.1, §4.2)

* `cells_of_fine`     : `42.83 ≤ log N ≤ 980 → 0.00000775972 H_N < D_b(N)`;
* `bridge_of_fine`    : `980 ≤ log N ≤ 4600 → 0.003944384343 H_N < D_b(N)`;
* `half_line_of_fine` : `log N ≥ 4600 → 0.0004 H_N < D_b(N)`;
* `allEvenPremises_of_fine` : assembles `AllEvenPremises` from the fine premises and the
  Goldbach verification.

Proved here: the conversion to distinct primes (`availSum_le`, `countWith_le`), the
cancellation `C_N v(z) ≤ V_N(z) e^{L/((z-2)log z)}` (`CN_mul_vProd_le`), the soundness of
the cell checker against the real expressions `compBound`, `colBound` (`compBound_le`,
`colBound_le`), and the bridge/half-line arithmetic.
-/

open Real Finset

namespace GoldbachBelowTwo

open AllEvenCells

/-! ### Conversion to distinct primes -/

theorem sqfTwo_cases (b : ℝ) {m : ℕ} (h : SqfTwo m) : FactorOK b m ∨ ExclSqf b m := by
  rcases h with hp | ⟨r, q, hr, hq, hrq, hm⟩
  · exact Or.inl (Or.inl hp)
  · rcases le_or_gt (r : ℝ) ((q : ℝ) ^ b) with h | h
    · exact Or.inl (Or.inr ⟨r, q, hr, hq, hrq.le, hm, h⟩)
    · exact Or.inr ⟨r, q, hr, hq, hrq, hm, h⟩

open Classical in
/-- The weighted count of `D_b`-admissible primes is at most `D_b(N) · L sup f`, the rest is
excluded: `availSum ≤ D_b(N) (L s) + exclSum`. -/
theorem availSum_le (b : ℝ) (N : ℕ) (f : ℝ → ℝ) (s : ℝ)
    (hf : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ f x ∧ f x ≤ s) :
    availSum N f ≤ (D b N : ℝ) * (Real.log N * s) + exclSum b N f := by
  unfold availSum exclSum weightedCount
  set w : ℕ → ℝ := fun p => Real.log p * f (((N - p : ℕ) : ℝ) / N)
  set A := (range N).filter (fun p => p.Prime ∧ SqfTwo (N - p))
  set F := (range N).filter (fun p => p.Prime ∧ FactorOK b (N - p))
  set E := (range N).filter (fun p => p.Prime ∧ ExclSqf b (N - p))
  have hw : ∀ p ∈ range N, 0 ≤ w p ∧ w p ≤ Real.log N * s := by
    intro p hp
    rw [mem_range] at hp
    have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hx0 : 0 ≤ ((N - p : ℕ) : ℝ) / N := by positivity
    have hx1 : ((N - p : ℕ) : ℝ) / N ≤ 1 := by
      rw [div_le_one hN]; exact_mod_cast Nat.sub_le N p
    obtain ⟨h0, h1⟩ := hf _ hx0 hx1
    have hl0 : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have hl1 : Real.log p ≤ Real.log N := by
      rcases Nat.eq_zero_or_pos p with rfl | hp0
      · simp; exact Real.log_natCast_nonneg N
      · exact Real.log_le_log (by exact_mod_cast hp0) (by exact_mod_cast hp.le)
    refine ⟨mul_nonneg hl0 h0, ?_⟩
    calc w p ≤ Real.log N * f (((N - p : ℕ) : ℝ) / N) := by
          exact mul_le_mul_of_nonneg_right hl1 h0
      _ ≤ Real.log N * s := by
          exact mul_le_mul_of_nonneg_left h1 (hl0.trans hl1)
  have hsub : A ⊆ F ∪ E := by
    intro p hp
    simp only [A, mem_filter] at hp
    rcases sqfTwo_cases b hp.2.2 with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨hp.1, hp.2.1, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hp.1, hp.2.1, h⟩)
  have hFE : F ∪ E ⊆ range N := union_subset (filter_subset _ _) (filter_subset _ _)
  calc ∑ p ∈ A, w p ≤ ∑ p ∈ F ∪ E, w p :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => (hw p (hFE hp)).1)
    _ ≤ ∑ p ∈ F, w p + ∑ p ∈ E, w p := by
        rw [← sum_union_inter]
        have : 0 ≤ ∑ p ∈ F ∩ E, w p :=
          sum_nonneg (fun p hp => (hw p (filter_subset _ _ (mem_inter.1 hp).1)).1)
        linarith
    _ ≤ (F.card : ℝ) * (Real.log N * s) + ∑ p ∈ E, w p := by
        gcongr
        have := sum_le_card_nsmul F w (Real.log N * s)
          (fun p hp => (hw p (filter_subset _ _ hp)).2)
        simpa using this
    _ = (D b N : ℝ) * (Real.log N * s) + ∑ p ∈ E, w p := by
        congr 2

open Classical in
/-- Unweighted version: `#{SqfTwo} ≤ D_b(N) + #{ExclSqf}`. -/
theorem countWith_le (b : ℝ) (N : ℕ) :
    countWith N SqfTwo ≤ D b N + countWith N (ExclSqf b) := by
  unfold countWith D
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro p hp
  simp only [mem_filter] at hp
  rcases sqfTwo_cases b hp.2.2 with h | h
  · exact mem_union_left _ (mem_filter.2 ⟨hp.1, hp.2.1, h⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨hp.1, hp.2.1, h⟩)

/-! ### `C_N v(z) ≤ V_N(z) exp(L/((z-2) log z))` -/

theorem CN_mul_vProd_le (N : ℕ) (hN : 1 ≤ N) (t : ℝ) (ht : 1 ≤ t) (hz : 2 < Real.exp t) :
    CN N * vProd (Real.exp t) ≤
      VN N (Real.exp t) * Real.exp (Real.log N / ((Real.exp t - 2) * t)) := by
  classical
  set z := Real.exp t with hzdef
  set P := oddPrimesUpTo z
  set S := N.primeFactors.filter (fun ℓ => 2 < ℓ)
  set Sle := S.filter (fun ℓ => ℓ ≤ ⌊z⌋₊)
  set Sgt := S.filter (fun ℓ => ¬ ℓ ≤ ⌊z⌋₊)
  set r : ℕ → ℝ := fun ℓ => ((ℓ : ℝ) - 2) / ((ℓ : ℝ) - 1)
  set q : ℕ → ℝ := fun ℓ => ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)
  have hS3 : ∀ ℓ ∈ S, (3 : ℝ) ≤ ℓ := by
    intro ℓ hℓ; rw [mem_filter] at hℓ; exact_mod_cast hℓ.2
  have hPdvd : P.filter (fun ℓ => ℓ ∣ N) = Sle := by
    ext ℓ
    simp only [P, Sle, S, oddPrimesUpTo, mem_filter, mem_range, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨⟨h2, h4, by omega⟩, h3⟩, by omega⟩
    · rintro ⟨⟨⟨h2, h4, -⟩, h3⟩, h1⟩; exact ⟨⟨by omega, h2, h3⟩, h4⟩
  have hv : vProd z = VN N z * ∏ ℓ ∈ Sle, r ℓ := by
    unfold vProd VN
    rw [← hPdvd, mul_comm, prod_filter_mul_prod_filter_not]
  have hC : CN N = C2 * ((∏ ℓ ∈ Sle, q ℓ) * ∏ ℓ ∈ Sgt, q ℓ) := by
    unfold CN; rw [prod_filter_mul_prod_filter_not]
  have hqr : (∏ ℓ ∈ Sle, q ℓ) * ∏ ℓ ∈ Sle, r ℓ = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one (fun ℓ hℓ => ?_)
    have h3 := hS3 ℓ (filter_subset _ _ hℓ)
    simp only [q, r]
    field_simp [show (ℓ : ℝ) - 2 ≠ 0 by linarith, show (ℓ : ℝ) - 1 ≠ 0 by linarith]
  have hkey : CN N * vProd z = C2 * (∏ ℓ ∈ Sgt, q ℓ) * VN N z := by
    rw [hC, hv]
    calc C2 * ((∏ ℓ ∈ Sle, q ℓ) * ∏ ℓ ∈ Sgt, q ℓ) * (VN N z * ∏ ℓ ∈ Sle, r ℓ)
        = C2 * (∏ ℓ ∈ Sgt, q ℓ) * VN N z * ((∏ ℓ ∈ Sle, q ℓ) * ∏ ℓ ∈ Sle, r ℓ) := by ring
      _ = _ := by rw [hqr, mul_one]
  -- the primes above `z`
  have hgt : ∀ ℓ ∈ Sgt, z < ℓ := by
    intro ℓ hℓ
    rw [mem_filter, not_le] at hℓ
    exact (Nat.lt_floor_add_one z).trans_le (by exact_mod_cast hℓ.2)
  set k := Sgt.card
  have hz0 : 0 < z := by positivity
  have hq1 : ∀ ℓ ∈ Sgt, q ℓ ≤ Real.exp (1 / (z - 2)) := by
    intro ℓ hℓ
    have h3 := hS3 ℓ (filter_subset _ _ hℓ)
    have hl := hgt ℓ hℓ
    have hq : q ℓ = 1 / ((ℓ : ℝ) - 2) + 1 := by
      simp only [q]; field_simp [show (ℓ : ℝ) - 2 ≠ 0 by linarith]; ring
    rw [hq]
    refine (Real.add_one_le_exp _).trans (Real.exp_le_exp.2 ?_)
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hprod : ∏ ℓ ∈ Sgt, q ℓ ≤ Real.exp (k / (z - 2)) := by
    calc ∏ ℓ ∈ Sgt, q ℓ ≤ ∏ _ℓ ∈ Sgt, Real.exp (1 / (z - 2)) :=
          prod_le_prod₀ (fun ℓ hℓ => by
            have h3 := hS3 ℓ (filter_subset _ _ hℓ)
            simp only [q]; exact div_nonneg (by linarith) (by linarith)) hq1
      _ = Real.exp (k / (z - 2)) := by
          rw [prod_const, ← Real.exp_nat_mul]; congr 1; ring
  -- `z^k ≤ N`
  have hzk : z ^ k ≤ N := by
    have h1 : z ^ k ≤ ∏ ℓ ∈ Sgt, (ℓ : ℝ) := by
      rw [← prod_const]
      exact prod_le_prod₀ (fun _ _ => hz0.le) (fun ℓ hℓ => (hgt ℓ hℓ).le)
    have h2 : ∏ ℓ ∈ Sgt, ℓ ∣ N := by
      have hsub : Sgt ⊆ N.primeFactors := (filter_subset _ _).trans (filter_subset _ _)
      exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd N)
    have h3 : ∏ ℓ ∈ Sgt, ℓ ≤ N := Nat.le_of_dvd (by omega) h2
    calc z ^ k ≤ ∏ ℓ ∈ Sgt, (ℓ : ℝ) := h1
      _ = ((∏ ℓ ∈ Sgt, ℓ : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ N := by exact_mod_cast h3
  have hkt : (k : ℝ) * t ≤ Real.log N := by
    have := Real.log_le_log (by positivity) hzk
    rwa [Real.log_pow, hzdef, Real.log_exp] at this
  have hexp : Real.exp (k / (z - 2)) ≤ Real.exp (Real.log N / ((z - 2) * t)) := by
    apply Real.exp_le_exp.2
    rw [div_le_div_iff₀ (by linarith) (by nlinarith)]
    have : (0 : ℝ) < z - 2 := by linarith
    nlinarith
  rw [hkey]
  have hVN : 0 ≤ VN N z := by
    unfold VN
    refine prod_nonneg (fun ℓ hℓ => ?_)
    simp only [oddPrimesUpTo, mem_filter, mem_range] at hℓ
    have : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.1.2.2
    exact div_nonneg (by linarith) (by linarith)
  have hq0 : 0 ≤ ∏ ℓ ∈ Sgt, q ℓ := prod_nonneg (fun ℓ hℓ => by
    have h3 := hS3 ℓ (filter_subset _ _ hℓ)
    simp only [q]; exact div_nonneg (by linarith) (by linarith))
  have hC2 := C2_le_one
  have hC20 := C2_pos
  calc C2 * (∏ ℓ ∈ Sgt, q ℓ) * VN N z ≤ 1 * Real.exp (Real.log N / ((z - 2) * t)) * VN N z := by
        gcongr; exact hprod.trans hexp
    _ = _ := by ring

/-! ### Soundness of the cell checker -/

theorem qlt {x y : ℚ} (h : x < y) : (x : ℝ) < y := Rat.cast_lt.2 h
theorem qle {x y : ℚ} (h : x ≤ y) : (x : ℝ) ≤ y := Rat.cast_le.2 h

section cellsound

variable {C : Cell}

/-- The conditions shared by all cells. -/
theorem checkCell_common (h : checkCell gTable C = true) :
    0 < C.a ∧ C.a ≤ C.c ∧ 4 ≤ C.t ∧ 0 < C.v ∧ 0 < C.m ∧ 2 < qTay C.t 13 ∧ lossArg C < 1 ∧
      ratioQ C < 998870632 / 10 ^ 9 ∧ 775972 / 10 ^ 11 < coefQ C := by
  simp only [checkCell, Bool.and_eq_true, decide_eq_true_eq] at h
  tauto

theorem checkCell_ordinary (h : checkCell gTable C = true) (hs : C.special = false) :
    0 < C.g ∧ 9211 / 1000 < C.a ∧ checkG gTable C = true ∧ expPosLe (C.c / 4998) C.kU = true ∧
      expNegLe ((1 / 2 - 2 * C.θ) * C.a) C.n1U = true ∧ expNegLe ((1 - C.θ) * C.a) C.n2U = true ∧
      expNegLe ((1 - C.θ * (1 + 2500 / 2499)) * C.a) C.n3U = true := by
  simp only [checkCell, hs, Bool.and_eq_true, decide_eq_true_eq, ite_false, Bool.false_eq_true] at h
  tauto

theorem checkCell_special (h : checkCell gTable C = true) (hs : C.special = true) :
    C.quad = false ∧ expPosLe (3 / 10000) C.kU = true ∧ expPosLe (3 / 20000) C.k2U = true ∧
      expNegLe ((1 / 2 - 28 / 100) * C.a) C.n1U = true ∧
      expNegLe (2 * (1 - 47 / 100 * (1 + 2500 / 2499)) * C.a) C.n2U = true ∧
      expNegLe ((1 - 14 / 100) * C.a) C.n3U = true ∧
      0 < (14 / 100 * C.a - 1 / 2) / 2 + 45 / 100 := by
  simp only [checkCell, hs, Bool.and_eq_true, decide_eq_true_eq, ite_true, Bool.not_eq_true'] at h
  tauto

/-- `exp (c/((z-2) log z)) ≤ lossQ` and `z > 2`. -/
theorem loss_le (h : checkCell gTable C = true) :
    2 < Real.exp (C.t : ℝ) ∧ 0 < (lossQ C : ℝ) ∧
    Real.exp ((C.c : ℝ) / ((Real.exp (C.t : ℝ) - 2) * Real.log (Real.exp (C.t : ℝ)))) ≤ lossQ C := by
  obtain ⟨ha, hac, ht, -, -, he, hl, -⟩ := checkCell_common h
  rw [Real.log_exp]
  have ht' : (4 : ℝ) ≤ C.t := by exact_mod_cast ht
  have hel : ((qTay C.t 13 : ℚ) : ℝ) ≤ Real.exp C.t := by
    rw [qTay_cast]; exact Real.sum_le_exp_of_nonneg (by linarith) _
  have he' : (2 : ℝ) < (qTay C.t 13 : ℚ) := by exact_mod_cast he
  have hl' : ((lossArg C : ℚ) : ℝ) < 1 := by exact_mod_cast hl
  have hc : (0 : ℝ) ≤ C.c := by
    have : (0 : ℝ) < C.a := by exact_mod_cast ha
    have : (C.a : ℝ) ≤ C.c := by exact_mod_cast hac
    linarith
  have hlarg : ((lossArg C : ℚ) : ℝ) = C.c / (((qTay C.t 13 : ℚ) : ℝ) - 2) / C.t := by
    unfold lossArg; push_cast; rw [div_div]
  set x := (C.c : ℝ) / ((Real.exp C.t - 2) * C.t)
  have hx0 : 0 ≤ x := by
    apply div_nonneg hc; apply mul_nonneg <;> linarith
  have hxl : x ≤ (lossArg C : ℝ) := by
    rw [hlarg, div_div]
    apply div_le_div_of_nonneg_left hc (by nlinarith) (by nlinarith)
  have hx1 : x < 1 := hxl.trans_lt hl'
  refine ⟨by linarith, ?_, ?_⟩
  · unfold lossQ; push_cast
    have : (0 : ℝ) < 1 - (lossArg C : ℝ) := by linarith
    positivity
  · unfold lossQ; push_cast
    have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h2 : Real.exp x ≤ 1 / (1 - x) := by
      rw [le_div_iff₀ (by linarith)]
      calc Real.exp x * (1 - x) ≤ Real.exp x * Real.exp (-x) := by gcongr
        _ = 1 := by rw [← Real.exp_add]; simp
    refine h2.trans ?_
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

theorem jR_mono (quad : Bool) {a K K' : ℝ} (ha : 0 < 1 - 9211 / 1000 / a) (hK : K ≤ K') :
    jR quad a K ≤ jR quad a K' := by
  unfold jR
  apply min_le_min_left
  apply div_le_div_of_nonneg_right _ ha.le
  cases quad <;> simp <;> linarith

theorem jQ_cast (quad : Bool) (a K : ℚ) : ((jQ quad a K : ℚ) : ℝ) = jR quad a K := by
  unfold jQ jR
  cases quad <;> simp

theorem bAll_eq : bAll = 2499 / 2500 := rfl

theorem G_lower (P : AllEvenCellPremises) (hC : C ∈ allCells) (h : checkCell gTable C = true)
    (hs : C.special = false) : (C.g : ℝ) ≤ Gstar (Real.exp ((C.θ : ℝ) * C.a)) := by
  obtain ⟨-, -, hG, -⟩ := checkCell_ordinary h hs
  unfold checkG at hG
  split_ifs at hG with h0
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hG
    obtain ⟨h1, h2⟩ := hG
    have h1' : (845 / 1000 : ℝ) < (C.θ : ℝ) * C.a := by
      have := qlt h1; push_cast at this; exact this
    have hden := Gstar_ge' (Real.exp_pos ((C.θ : ℝ) * C.a)) (by rw [Real.log_exp]; exact h1')
    rw [Real.log_exp] at hden
    refine le_trans ?_ hden
    have : ((C.g : ℚ) : ℝ) ≤ ((3 * ((C.θ * C.a - 845 / 1000) ^ 2 / 8 + 45 / 100 *
      (C.θ * C.a - 845 / 1000)) : ℚ) : ℝ) := by exact_mod_cast h2
    push_cast at this; exact this
  · simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq, beq_iff_eq] at hG
    obtain ⟨⟨e, he, he1, he2⟩, hexp⟩ := hG
    have hn := le_exp_of hexp
    push_cast at hn
    have hT := P.den_table e he
    rw [he1] at hT
    have hmono : Gstar (C.gN : ℝ) ≤ Gstar (Real.exp ((C.θ : ℝ) * C.a)) := by
      unfold Gstar sqfreeSum
      apply sum_le_sum_of_subset_of_nonneg
      · intro d hd
        simp only [mem_filter, mem_Icc] at hd ⊢
        refine ⟨⟨hd.1.1, hd.1.2.trans (Nat.floor_le_floor ?_)⟩, hd.2⟩
        exact hn
      · intro d _ _
        refine prod_nonneg (fun ℓ hℓ => ?_)
        have hp := Nat.prime_of_mem_primeFactors hℓ
        unfold gStar
        split_ifs with h2
        · norm_num
        · have : (3 : ℝ) ≤ ℓ := by
            have := hp.two_le; exact_mod_cast (show 3 ≤ ℓ by omega)
          exact div_nonneg (by norm_num) (by linarith)
    have : (C.g : ℝ) ≤ e.2 := qle he2
    exact this.trans (hT.trans hmono)

/-- `(ae:comparison) ≤ upperQ` for an ordinary cell. -/
theorem compBound_le (P : AllEvenCellPremises) (hC : C ∈ allCells) (hs : C.special = false) :
    compBound C ≤ upperQ C := by
  have h := checkCell_of_mem hC
  obtain ⟨ha, -, -, hv, -, -, -, -⟩ := checkCell_common h
  obtain ⟨hg, ha9, -, hK, h1, h2, h3⟩ := checkCell_ordinary h hs
  obtain ⟨-, hL0, hL⟩ := loss_le h
  have hG := G_lower P hC h hs
  have hV := P.v_lower C hC
  have ha' : (0 : ℝ) < C.a := by exact_mod_cast ha
  have hv' : (0 : ℝ) < C.v := by exact_mod_cast hv
  have hg' : (0 : ℝ) < C.g := by exact_mod_cast hg
  have ha9' : (9211 / 1000 : ℝ) < C.a := by have := qlt ha9; push_cast at this; exact this
  have hden : (0 : ℝ) < 1 - 9211 / 1000 / C.a := by
    rw [sub_pos, div_lt_one ha']; exact ha9'
  have hK' := exp_le_of_pos hK
  have h1' := exp_neg_le_of h1
  have h2' := exp_neg_le_of h2
  have h3' := exp_neg_le_of h3
  have hD : (0 : ℝ) ≤ (Dconst C : ℝ) := by
    unfold Dconst; split_ifs <;> norm_num
  have hJ0 : 0 ≤ jR C.quad C.a (Real.exp ((1 - bAll) * C.c / (2 * bAll))) := by
    unfold jR
    apply le_min (by norm_num)
    apply div_nonneg _ hden.le
    have hK1 : 1 ≤ Real.exp ((1 - bAll) * C.c / (2 * bAll)) := by
      apply Real.one_le_exp
      rw [bAll_eq]
      have : (0 : ℝ) ≤ C.c := by
        have := (checkCell_common h).2.1; have : (C.a : ℝ) ≤ C.c := by exact_mod_cast this
        linarith
      positivity
    cases C.quad <;> simp <;> linarith
  have hJ : jR C.quad C.a (Real.exp ((1 - bAll) * C.c / (2 * bAll))) ≤ jR C.quad C.a C.kU := by
    apply jR_mono _ hden
    refine le_trans (le_of_eq ?_) hK'
    rw [bAll_eq]; push_cast; ring_nf
  have e1 : Real.exp ((2 * (C.θ : ℝ) - 1 / 2) * C.a) ≤ C.n1U := by
    refine le_trans (le_of_eq ?_) h1'; push_cast; ring_nf
  have e2 : Real.exp (-(1 - (C.θ : ℝ)) * C.a) ≤ C.n2U := by
    refine le_trans (le_of_eq ?_) h2'; push_cast; ring_nf
  have e3 : Real.exp (-(1 - (C.θ : ℝ) * (1 + 1 / bAll)) * C.a) ≤ C.n3U := by
    refine le_trans (le_of_eq ?_) h3'; rw [bAll_eq]; push_cast; ring_nf
  have hvP : 0 < vProd (Real.exp C.t) := hv'.trans_le hV
  have hGP : 0 < Gstar (Real.exp ((C.θ : ℝ) * C.a)) := hg'.trans_le hG
  have hDb : (Dconst C : ℝ) * (1 - bAll) / bAll = (Dconst C : ℝ) / 2499 := by
    rw [bAll_eq]; ring
  unfold compBound
  simp only
  rw [hDb]
  set T := Real.exp ((C.c : ℝ) / ((Real.exp C.t - 2) * Real.log (Real.exp C.t)))
  set vP := vProd (Real.exp C.t)
  set G := Gstar (Real.exp ((C.θ : ℝ) * C.a))
  set J := jR C.quad C.a (Real.exp ((1 - bAll) * C.c / (2 * bAll)))
  set J' := jR C.quad C.a C.kU
  set E1 := Real.exp ((2 * (C.θ : ℝ) - 1 / 2) * C.a)
  have hT1 : T / (vP * G) ≤ (lossQ C : ℝ) / ((C.v : ℝ) * C.g) :=
    div_le_div₀ hL0.le hL (by positivity) (mul_le_mul hV hG hg'.le hvP.le)
  have hB : (Dconst C : ℝ) / 2499 + 1000001 / 1000000 * J / C.a * E1 ≤
      (Dconst C : ℝ) / 2499 + 1000001 / 1000000 * J' / C.a * C.n1U := by
    have hE1 : 0 ≤ E1 := (Real.exp_pos _).le
    have : 1000001 / 1000000 * J / C.a ≤ 1000001 / 1000000 * J' / C.a := by gcongr
    have h0 : 0 ≤ 1000001 / 1000000 * J' / C.a :=
      div_nonneg (mul_nonneg (by norm_num) (hJ0.trans hJ)) ha'.le
    nlinarith [mul_le_mul this e1 hE1 h0]
  have hB0 : 0 ≤ (Dconst C : ℝ) / 2499 + 1000001 / 1000000 * J / C.a * E1 := by
    have hE1 : 0 ≤ E1 := (Real.exp_pos _).le
    exact add_nonneg (div_nonneg hD (by norm_num))
      (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hJ0) ha'.le) hE1)
  have hx2 := Real.exp_pos (-(1 - (C.θ : ℝ)) * C.a)
  have hx3 := Real.exp_pos (-(1 - (C.θ : ℝ) * (1 + 1 / bAll)) * C.a)
  have hE : (Real.exp (-(1 - (C.θ : ℝ)) * C.a) + Real.exp (-(1 - (C.θ : ℝ) * (1 + 1 / bAll)) * C.a)) / vP
      ≤ ((C.n2U : ℝ) + C.n3U) / C.v :=
    div_le_div₀ (by linarith) (add_le_add e2 e3) hv' hV
  calc T / (vP * G) * ((Dconst C : ℝ) / 2499 + 1000001 / 1000000 * J / C.a * E1) +
        (Real.exp (-(1 - (C.θ : ℝ)) * C.a) + Real.exp (-(1 - (C.θ : ℝ) * (1 + 1 / bAll)) * C.a)) / vP
      ≤ (lossQ C : ℝ) / ((C.v : ℝ) * C.g) *
          ((Dconst C : ℝ) / 2499 + 1000001 / 1000000 * J' / C.a * C.n1U) +
        ((C.n2U : ℝ) + C.n3U) / C.v :=
        add_le_add (mul_le_mul hT1 hB hB0 (div_nonneg hL0.le (mul_pos hv' hg').le)) hE
    _ = upperQ C := by
        unfold upperQ; push_cast; rw [jQ_cast]; simp only [J']; field_simp; ring

/-- The two-column bound `≤ colQ` for the special cells. -/
theorem colBound_le (hC : C ∈ allCells) (hs : C.special = true) : colBound C ≤ colQ C := by
  have h := checkCell_of_mem hC
  obtain ⟨ha, hac, -, -, -, -, -, -⟩ := checkCell_common h
  obtain ⟨-, hk1, hk2, h1, h2, h3, hd⟩ := checkCell_special h hs
  obtain ⟨-, -, hL⟩ := loss_le h
  have ha' : (0 : ℝ) < C.a := by exact_mod_cast ha
  have hc' : (0 : ℝ) < C.c := by
    have : (C.a : ℝ) ≤ C.c := by exact_mod_cast hac
    linarith
  have hd' : (0 : ℝ) < (14 / 100 * (C.a : ℝ) - 1 / 2) / 2 + 45 / 100 := by
    have := qlt hd; push_cast at this; exact this
  have k1 : Real.exp (3 * (1 / 10000 : ℝ)) ≤ C.kU := by
    refine le_trans (le_of_eq ?_) (exp_le_of_pos hk1); norm_num
  have k2 : Real.exp (3 * (1 / 10000 : ℝ) / 2) ≤ C.k2U := by
    refine le_trans (le_of_eq ?_) (exp_le_of_pos hk2); norm_num
  have e1 : Real.exp (-(1 / 2 - 28 / 100) * (C.a : ℝ)) ≤ C.n1U := by
    refine le_trans (le_of_eq ?_) (exp_neg_le_of h1); push_cast; ring_nf
  have e2 : Real.exp (-2 * (1 - 47 / 100 * (1 + 1 / bAll)) * (C.a : ℝ)) ≤ C.n2U := by
    refine le_trans (le_of_eq ?_) (exp_neg_le_of h2); rw [bAll_eq]; push_cast; ring_nf
  have e3 : Real.exp (-(86 / 100) * (C.a : ℝ)) ≤ C.n3U := by
    refine le_trans (le_of_eq ?_) (exp_neg_le_of h3); push_cast; ring_nf
  have hb : (1 - bAll) / bAll = 1 / 2499 := by rw [bAll_eq]; norm_num
  unfold colBound
  simp only
  rw [hb]
  obtain ⟨-, hL0, -⟩ := loss_le h
  set W := (1 + 1 / 10 ^ 7 : ℝ) ^ 2 * (1 + 1 / (188 / 100 * (C.a : ℝ))) /
      (15 / 10 * ((14 / 100 * (C.a : ℝ) - 1 / 2) / 2 + 45 / 100)) *
      (1 / 2499 + 6 * (1 / 10000) / (94 / 100 * (C.a : ℝ)))
  have hW : 0 ≤ W := by
    have h1a : 0 ≤ 1 / (188 / 100 * (C.a : ℝ)) := div_nonneg (by norm_num) (by linarith)
    have h2a : 0 ≤ 6 * (1 / 10000) / (94 / 100 * (C.a : ℝ)) := div_nonneg (by norm_num) (by linarith)
    exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (by linarith))
      (mul_nonneg (by norm_num) hd'.le)) (by linarith)
  set Y := 98 * (1 + 3 / 100 * (C.c : ℝ) / (1 / 10000)) * (C.c : ℝ) ^ 3
  have hY : 0 ≤ Y := mul_nonneg (mul_nonneg (by norm_num) (by
    have : 0 ≤ 3 / 100 * (C.c : ℝ) / (1 / 10000) := by positivity
    linarith)) (pow_pos hc' 3).le
  have s1 : Real.exp ((C.c : ℝ) / ((Real.exp C.t - 2) * Real.log (Real.exp C.t))) *
      (1 + 1 / 10 ^ 7) ^ 2 * Real.exp (3 * (1 / 10000)) * (1 + 1 / (188 / 100 * (C.a : ℝ))) /
      (15 / 10 * ((14 / 100 * (C.a : ℝ) - 1 / 2) / 2 + 45 / 100)) *
      (1 / 2499 + 6 * (1 / 10000) / (94 / 100 * (C.a : ℝ))) ≤
      ((lossQ C : ℝ) * C.kU) * W := by
    calc _ = (Real.exp ((C.c : ℝ) / ((Real.exp C.t - 2) * Real.log (Real.exp C.t))) *
          Real.exp (3 * (1 / 10000))) * W := by simp only [W]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul hL k1 (Real.exp_pos _).le hL0.le) hW
  have s2 : 98 * Real.exp (3 * (1 / 10000) / 2) * (1 + 3 / 100 * (C.c : ℝ) / (1 / 10000)) *
      (C.c : ℝ) ^ 3 * Real.exp (-(1 / 2 - 28 / 100) * (C.a : ℝ)) ≤ (C.k2U * C.n1U) * Y := by
    calc _ = (Real.exp (3 * (1 / 10000) / 2) * Real.exp (-(1 / 2 - 28 / 100) * (C.a : ℝ))) * Y := by
          simp only [Y]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul k2 e1 (Real.exp_pos _).le ((Real.exp_pos _).le.trans k2)) hY
  have s3 : 15 / (C.a : ℝ) * Real.exp (-2 * (1 - 47 / 100 * (1 + 1 / bAll)) * (C.a : ℝ)) ≤
      15 / (C.a : ℝ) * C.n2U := mul_le_mul_of_nonneg_left e2 (div_nonneg (by norm_num) ha'.le)
  have s4 : 2 * (C.c : ℝ) * Real.exp (-(86 / 100) * (C.a : ℝ)) ≤ 2 * (C.c : ℝ) * C.n3U :=
    mul_le_mul_of_nonneg_left e3 (by linarith)
  calc _ ≤ ((lossQ C : ℝ) * C.kU) * W + (C.k2U * C.n1U) * Y + 15 / (C.a : ℝ) * C.n2U +
        2 * (C.c : ℝ) * C.n3U := by
        have := add_le_add (add_le_add (add_le_add s1 s2) s3) s4
        exact this
    _ = colQ C := by unfold colQ; simp only [W, Y]; push_cast; ring

end cellsound

/-! ### One cell -/

theorem first_cell_check :
    allCells.all (fun C => !(decide (C.a = 4283 / 100)) ||
      (decide (C.c = 43) && decide (C.t = 65 / 16) && C.quad && decide (C.m ≤ 8 / 1000))) = true := by
  decide +kernel

/-- The available lower bound on every cell (the initial cell from `avail_first`). -/
theorem avail_cell (P : AllEvenCellPremises) {C : Cell} (hC : C ∈ allCells) {N : ℕ}
    (hN : Even N) (haL : (C.a : ℝ) ≤ Real.log N) (hLc : Real.log N ≤ C.c) :
    (C.m : ℝ) * N * VN N (Real.exp C.t) * (if C.quad then 1 / 6 else 1 / 2) ≤
      availSum N (cellWeight C.quad) := by
  by_cases h0 : C.a = 4283 / 100
  · have := List.all_eq_true.1 first_cell_check C hC
    simp only [h0, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at this
    obtain ⟨⟨⟨hc, ht⟩, hq⟩, hm⟩ := this
    have hm' : (C.m : ℝ) ≤ 8 / 1000 := by have := qle hm; push_cast at this; exact this
    rw [h0] at haL; rw [hc] at hLc
    have h1 := P.avail_first N hN (by have := haL; push_cast at this; linarith)
      (by have := hLc; push_cast at this; linarith)
    rw [ht, hq]
    simp only [ite_true]
    have hV : 0 ≤ VN N (Real.exp (65 / 16)) := by
      unfold VN
      refine prod_nonneg (fun ℓ hℓ => ?_)
      simp only [oddPrimesUpTo, mem_filter, mem_range] at hℓ
      have : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.1.2.2
      exact div_nonneg (by linarith) (by linarith)
    push_cast
    refine le_trans ?_ h1
    have : (0 : ℝ) ≤ N * VN N (Real.exp (65 / 16)) := by positivity
    nlinarith
  · exact P.avail_lower C hC h0 N hN haL hLc

/-- From `D_b(N) L ≥ N V_N(z) norm (1 - ρ)` to the coefficient `coefQ`. -/
theorem finish_cell {C : Cell} (hC : C ∈ allCells) (P : AllEvenCellPremises) {N : ℕ}
    (hN : 2 ≤ N) (haL : (C.a : ℝ) ≤ Real.log N) (hLc : Real.log N ≤ C.c)
    (hmain : (normQ C : ℝ) * (1 - ratioQ C) * (N * VN N (Real.exp C.t)) ≤
      (D bAll N : ℝ) * Real.log N) :
    (775972 / 10 ^ 11 : ℝ) * H N < D bAll N := by
  have h := checkCell_of_mem hC
  obtain ⟨ha, -, ht, hv, hm, -, -, hρ, hcoef⟩ := checkCell_common h
  obtain ⟨hz, hL0, hLs⟩ := loss_le h
  have ha' : (0 : ℝ) < C.a := by exact_mod_cast ha
  have hL : 0 < Real.log N := ha'.trans_le haL
  have hv' : (0 : ℝ) < C.v := by exact_mod_cast hv
  have hρ' : (ratioQ C : ℝ) < 1 := by
    have : ((ratioQ C : ℚ) : ℝ) < ((998870632 / 10 ^ 9 : ℚ) : ℝ) := by exact_mod_cast hρ
    push_cast at this; linarith
  have hnorm : (0 : ℝ) < normQ C := by
    have : (0 : ℝ) < C.m := by exact_mod_cast hm
    unfold normQ; push_cast; split_ifs <;> positivity
  have ht' : (1 : ℝ) ≤ C.t := by
    have : (4 : ℝ) ≤ C.t := by exact_mod_cast ht
    linarith
  -- cancellation
  have hcan := CN_mul_vProd_le N (by omega) C.t ht' hz
  have hexp : Real.exp (Real.log N / ((Real.exp C.t - 2) * C.t)) ≤ lossQ C := by
    refine le_trans (Real.exp_le_exp.2 ?_) (by simpa [Real.log_exp] using hLs)
    apply div_le_div_of_nonneg_right hLc
    have : (0 : ℝ) < Real.exp C.t - 2 := by linarith
    nlinarith
  have hVP := P.v_lower C hC
  have hVN0 : 0 ≤ VN N (Real.exp C.t) := by
    unfold VN
    refine prod_nonneg (fun ℓ hℓ => ?_)
    simp only [oddPrimesUpTo, mem_filter, mem_range] at hℓ
    have : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.1.2.2
    exact div_nonneg (by linarith) (by linarith)
  have hCN := CN_pos N
  have hV : CN N * C.v ≤ VN N (Real.exp C.t) * lossQ C := by
    calc CN N * C.v ≤ CN N * vProd (Real.exp C.t) := by gcongr
      _ ≤ _ := hcan
      _ ≤ _ := by gcongr
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hH : H N * Real.log N ^ 2 = CN N * N := by
    unfold H; field_simp
  have hHpos := H_pos hN
  -- assemble
  have hcoefR : (775972 / 10 ^ 11 : ℝ) < coefQ C := by
    have := qlt hcoef; push_cast at this; exact this
  have hcoefE : (coefQ C : ℝ) = (1 - ratioQ C) * normQ C * C.a * C.v / lossQ C := by
    unfold coefQ; push_cast; ring
  have key : (coefQ C : ℝ) * H N * Real.log N ≤ D bAll N * Real.log N := by
    rw [hcoefE]
    have hpos : 0 ≤ (1 - (ratioQ C : ℝ)) * normQ C := by
      apply mul_nonneg <;> linarith
    calc (1 - (ratioQ C : ℝ)) * normQ C * C.a * C.v / lossQ C * H N * Real.log N
        ≤ (1 - (ratioQ C : ℝ)) * normQ C * Real.log N * C.v / lossQ C * H N * Real.log N := by
          gcongr
      _ = (1 - (ratioQ C : ℝ)) * normQ C * N * (CN N * C.v) / lossQ C := by
          unfold H; field_simp
      _ ≤ (1 - (ratioQ C : ℝ)) * normQ C * N * (VN N (Real.exp C.t) * lossQ C) / lossQ C := by
          gcongr
      _ = (normQ C : ℝ) * (1 - ratioQ C) * (N * VN N (Real.exp C.t)) := by
          field_simp
      _ ≤ _ := hmain
  have : (coefQ C : ℝ) * H N ≤ D bAll N := le_of_mul_le_mul_right key hL
  calc (775972 / 10 ^ 11 : ℝ) * H N < coefQ C * H N := by gcongr
    _ ≤ _ := this

theorem weight_bounds (quad : Bool) :
    ∀ x : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ cellWeight quad x ∧ cellWeight quad x ≤ supWeight quad := by
  intro x h0 h1
  cases quad <;> simp [cellWeight, supWeight]
  · exact ⟨h0, h1⟩
  · constructor
    · exact mul_nonneg h0 (by linarith)
    · nlinarith [sq_nonneg (x - 1 / 2)]

theorem cell_bound (P : AllEvenCellPremises) {C : Cell} (hC : C ∈ allCells) {N : ℕ}
    (hN : Even N) (haL : (C.a : ℝ) ≤ Real.log N) (hLc : Real.log N ≤ C.c) :
    (775972 / 10 ^ 11 : ℝ) * H N < D bAll N := by
  have h := checkCell_of_mem hC
  obtain ⟨ha, -, -, hv, hm, -, -, -, -⟩ := checkCell_common h
  have ha' : (0 : ℝ) < C.a := by exact_mod_cast ha
  have hL : 0 < Real.log N := ha'.trans_le haL
  have hN2 : 2 ≤ N := by
    by_contra hc
    interval_cases N <;> simp at hL
  apply finish_cell hC P hN2 haL hLc
  have hconv := availSum_le bAll N (cellWeight C.quad) (supWeight C.quad) (weight_bounds C.quad)
  have hav := avail_cell P hC hN haL hLc
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hVN0 : 0 ≤ VN N (Real.exp C.t) := by
    unfold VN
    refine prod_nonneg (fun ℓ hℓ => ?_)
    simp only [oddPrimesUpTo, mem_filter, mem_range] at hℓ
    have : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.1.2.2
    exact div_nonneg (by linarith) (by linarith)
  set V := VN N (Real.exp C.t)
  cases hs : C.special
  · -- ordinary cell: `(ae:comparison)`
    have hex := P.exclusion C hC hs N hN haL hLc
    have hcb := compBound_le P hC hs
    have hc : (C.a : ℝ) ≤ C.c := haL.trans hLc
    have hU0 : (0 : ℝ) ≤ upperQ C := by
      obtain ⟨hg, -⟩ := checkCell_ordinary h hs
      obtain ⟨-, hl0, -⟩ := loss_le h
      have h1 := (exp_neg_le_of (checkCell_ordinary h hs).2.2.2.2.1)
      have h2 := (exp_neg_le_of (checkCell_ordinary h hs).2.2.2.2.2.1)
      have h3 := (exp_neg_le_of (checkCell_ordinary h hs).2.2.2.2.2.2)
      have := Real.exp_pos (-(((1 / 2 - 2 * C.θ) * C.a : ℚ) : ℝ))
      have := Real.exp_pos (-(((1 - C.θ) * C.a : ℚ) : ℝ))
      have := Real.exp_pos (-(((1 - C.θ * (1 + 2500 / 2499)) * C.a : ℚ) : ℝ))
      have hv' : (0 : ℝ) < C.v := by exact_mod_cast hv
      have hg' : (0 : ℝ) < C.g := by exact_mod_cast hg
      have ha9 : (9211 / 1000 : ℝ) < C.a := by
        have := qlt (checkCell_ordinary h hs).2.1; push_cast at this; exact this
      have hden : (0 : ℝ) < 1 - 9211 / 1000 / C.a := by
        rw [sub_pos, div_lt_one ha']; exact ha9
      have hK := exp_le_of_pos (checkCell_ordinary h hs).2.2.2.1
      have hK1 : (1 : ℝ) ≤ C.kU := by
        refine le_trans (Real.one_le_exp ?_) hK
        have : (0 : ℝ) ≤ C.c := by linarith
        push_cast; positivity
      have hJ : (0 : ℝ) ≤ jQ C.quad C.a C.kU := by
        rw [jQ_cast]; unfold jR
        apply le_min (by norm_num)
        apply div_nonneg _ hden.le
        cases C.quad <;> simp <;> linarith
      have hD : (0 : ℝ) ≤ (Dconst C : ℝ) := by unfold Dconst; split_ifs <;> norm_num
      have n1 : (0 : ℝ) ≤ (C.n1U : ℝ) := by linarith
      have n2 : (0 : ℝ) ≤ (C.n2U : ℝ) := by linarith
      have n3 : (0 : ℝ) ≤ (C.n3U : ℝ) := by linarith
      have hq : ((upperQ C : ℚ) : ℝ) = ((lossQ C : ℝ) * ((Dconst C : ℝ) / 2499 +
          1000001 / 1000000 * (jQ C.quad C.a C.kU : ℝ) * C.n1U / C.a) / C.g + C.n2U + C.n3U) / C.v := by
        unfold upperQ; push_cast; ring
      rw [hq]
      refine div_nonneg (add_nonneg (add_nonneg (div_nonneg (mul_nonneg hl0.le
        (add_nonneg (div_nonneg hD (by norm_num)) (div_nonneg (mul_nonneg (mul_nonneg
        (by norm_num) hJ) n1) ha'.le))) hg'.le) n2) n3) hv'.le
    have hρE : (ratioQ C : ℝ) = upperQ C * C.c / normQ C := by
      unfold ratioQ; rw [hs]; push_cast; simp
    have hnorm : (0 : ℝ) < normQ C := by
      have : (0 : ℝ) < C.m := by exact_mod_cast hm
      unfold normQ; push_cast; split_ifs <;> positivity
    have hmw : (C.m : ℝ) * (if C.quad then 1 / 6 else 1 / 2) = normQ C * supWeight C.quad := by
      unfold normQ supWeight; cases C.quad <;> simp <;> ring
    have hs0 : (0 : ℝ) < supWeight C.quad := by unfold supWeight; split_ifs <;> norm_num
    -- `D L s ≥ N V s (norm - L U)`
    have h1 : (D bAll N : ℝ) * (Real.log N * supWeight C.quad) ≥
        N * V * supWeight C.quad * (normQ C - Real.log N * upperQ C) := by
      have hx : exclSum bAll N (cellWeight C.quad) ≤
          N * V * Real.log N * supWeight C.quad * upperQ C :=
        hex.trans (by gcongr)
      have : (C.m : ℝ) * N * V * (if C.quad then 1 / 6 else 1 / 2) =
          N * V * (normQ C * supWeight C.quad) := by rw [← hmw]; ring
      nlinarith
    have h2 : (D bAll N : ℝ) * Real.log N ≥ N * V * (normQ C - Real.log N * upperQ C) := by
      have := h1
      rw [show (D bAll N : ℝ) * (Real.log N * supWeight C.quad) =
        ((D bAll N : ℝ) * Real.log N) * supWeight C.quad by ring,
        show (N : ℝ) * V * supWeight C.quad * (normQ C - Real.log N * upperQ C) =
        ((N : ℝ) * V * (normQ C - Real.log N * upperQ C)) * supWeight C.quad by ring] at this
      exact le_of_mul_le_mul_right this hs0
    have h3 : (normQ C : ℝ) * (1 - ratioQ C) ≤ normQ C - Real.log N * upperQ C := by
      rw [hρE, mul_sub, mul_one, mul_div_cancel₀ _ hnorm.ne']
      nlinarith
    calc (normQ C : ℝ) * (1 - ratioQ C) * (N * V) ≤ (normQ C - Real.log N * upperQ C) * (N * V) := by
          gcongr
      _ ≤ _ := by linarith
  · -- special cell: Selberg square
    obtain ⟨hq, -⟩ := checkCell_special h hs
    have hex := P.selberg_square C hC hs N hN haL hLc
    have hcb := colBound_le hC hs
    have hVP := P.v_lower C hC
    have hv' : (0 : ℝ) < C.v := by exact_mod_cast hv
    have hm' : (0 : ℝ) < C.m := by exact_mod_cast hm
    have hρE : (ratioQ C : ℝ) = colQ C / (C.m * C.v) := by
      unfold ratioQ; rw [hs]; push_cast; simp
    have hnE : (normQ C : ℝ) = C.m / 2 := by
      unfold normQ; rw [hq]; push_cast; norm_num; ring
    rw [hq] at hconv hav hex
    simp only [supWeight, ite_false, Bool.false_eq_true, mul_one] at hconv hav
    have hcol0 : 0 ≤ colBound C := by
      unfold colBound
      have hd := (checkCell_special h hs).2.2.2.2.2.2
      have hd' : (0 : ℝ) < (14 / 100 * (C.a : ℝ) - 1 / 2) / 2 + 45 / 100 := by
        have := qlt hd; push_cast at this; exact this
      have hc : (0 : ℝ) ≤ C.c := by linarith [haL.trans hLc]
      have hb : (0 : ℝ) ≤ (1 - bAll) / bAll := by rw [bAll_eq]; norm_num
      simp only
      positivity
    have hx : exclSum bAll N (cellWeight false) ≤ N / 2 * (V / C.v) * colQ C := by
      refine hex.trans ?_
      have hvP : 0 < vProd (Real.exp C.t) := hv'.trans_le hVP
      calc (N : ℝ) / 2 * (V / vProd (Real.exp C.t)) * colBound C
          ≤ N / 2 * (V / C.v) * colBound C := by gcongr
        _ ≤ N / 2 * (V / C.v) * colQ C := by gcongr
    rw [hnE, hρE]
    have : (C.m : ℝ) / 2 * (1 - colQ C / (C.m * C.v)) * (N * V) =
        C.m * N * V * (1 / 2) - N / 2 * (V / C.v) * colQ C := by
      field_simp
    rw [this]
    linarith

/-! ### Main theorems -/

/-- Theorem 4.1 on `42.83 ≤ log N ≤ 980` (1,904 cells), from the fine premises. -/
theorem cells_of_fine (P : AllEvenCellPremises) :
    ∀ N : ℕ, Even N → (4283 / 100 : ℝ) ≤ Real.log N → Real.log N ≤ 980 →
      (775972 / 10 ^ 11 : ℝ) * H N < D bAll N := by
  intro N hN h1 h2
  obtain ⟨C, hC, ha, hc⟩ := exists_cell (Real.log N) h1 h2
  exact cell_bound P hC hN ha hc

/-! ### The triangular bridge and the unweighted half-line (§4.2) -/

/-- `L² e^{-κL}` is decreasing once `κ L₀ ≥ 2`. -/
theorem sq_mul_exp_neg_le {κ L₀ L : ℝ} (hL₀ : 0 < L₀) (hκ : 2 ≤ κ * L₀) (hL : L₀ ≤ L) :
    L ^ 2 * Real.exp (-κ * L) ≤ L₀ ^ 2 * Real.exp (-κ * L₀) := by
  set u := L / L₀
  have hu : 1 ≤ u := by rw [le_div_iff₀ hL₀]; linarith
  have hLu : L = L₀ * u := by simp only [u]; field_simp
  have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
  have h2 : u ^ 2 ≤ Real.exp (2 * (u - 1)) := by
    calc u ^ 2 ≤ Real.exp (u - 1) ^ 2 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : 2 * (u - 1) + -κ * L ≤ -κ * L₀ := by
    rw [hLu]
    have : 2 * (u - 1) ≤ κ * L₀ * (u - 1) := by nlinarith
    nlinarith
  calc L ^ 2 * Real.exp (-κ * L) = L₀ ^ 2 * (u ^ 2 * Real.exp (-κ * L)) := by rw [hLu]; ring
    _ ≤ L₀ ^ 2 * (Real.exp (2 * (u - 1)) * Real.exp (-κ * L)) := by gcongr
    _ = L₀ ^ 2 * Real.exp (2 * (u - 1) + -κ * L) := by rw [Real.exp_add]
    _ ≤ L₀ ^ 2 * Real.exp (-κ * L₀) := by gcongr

theorem two_exp_neg_gamma : 1 ≤ 2 * Real.exp (-eulerMascheroniConstant) := by
  have hγ := Real.eulerMascheroniConstant_lt_two_thirds
  have hl := Real.log_two_gt_d9
  have : Real.exp (-Real.log 2) ≤ Real.exp (-eulerMascheroniConstant) :=
    Real.exp_le_exp.2 (by linarith)
  rw [Real.exp_neg, Real.exp_log (by norm_num)] at this
  linarith

/-- `G_*(e^{.245L}) ≥ .372 (.245 L)²` for `L ≥ 980`, from `(ae:den)`. -/
theorem Gstar_tail (P : AllEvenCellPremises) {L : ℝ} (hL : 980 ≤ L) :
    372 / 1000 * (245 / 1000 * L) ^ 2 ≤ Gstar (Real.exp (245 / 1000 * L)) := by
  have hy : (845 / 1000 : ℝ) < 245 / 1000 * L := by linarith
  have hden := Gstar_ge' (Real.exp_pos (245 / 1000 * L)) (by rw [Real.log_exp]; exact hy)
  rw [Real.log_exp] at hden
  refine le_trans ?_ hden
  set y := 245 / 1000 * L
  have hy2 : 240 ≤ y := by simp only [y]; linarith
  nlinarith

/-- Uniform bound for the §4.2 display on `L ≥ L₀ ≥ 980`. -/
theorem tailBound_le (P : AllEvenCellPremises) {D L L₀ u₂ u₃ u₄ : ℝ} (hD : 0 ≤ D)
    (hL₀ : 980 ≤ L₀) (hL : L₀ ≤ L)
    (h₂ : Real.exp (-(1 / 100) * L₀) ≤ u₂) (h₃ : Real.exp (-(755 / 1000) * L₀) ≤ u₃)
    (h₄ : Real.exp (-(1 - 245 / 1000 * (1 + 1 / bAll)) * L₀) ≤ u₄) :
    tailBound D L ≤
      (D / 2499 + 1000001 / 1000000 * (251012 / 100000) * u₂ / L₀) /
          (65 / 100 * (372 / 1000) * (245 / 1000) ^ 2)
        + L₀ ^ 2 / (65 / 100) * (u₃ + u₄) := by
  have hC2 := C2_gt_065
  have hG := Gstar_tail P (hL₀.trans hL)
  have hLpos : 0 < L := by linarith
  have hL₀pos : 0 < L₀ := by linarith
  have hb : D * (1 - bAll) / bAll = D / 2499 := by rw [bAll_eq]; ring
  unfold tailBound
  rw [hb]
  set G := Gstar (Real.exp (245 / 1000 * L))
  have hGpos : 0 < G := lt_of_lt_of_le (by positivity) hG
  -- first term
  have hX : D / 2499 + 1000001 / 1000000 * (251012 / 100000) * Real.exp (-(1 / 100) * L) / L ≤
      D / 2499 + 1000001 / 1000000 * (251012 / 100000) * u₂ / L₀ := by
    have he : Real.exp (-(1 / 100) * L) ≤ u₂ :=
      (Real.exp_le_exp.2 (by nlinarith)).trans h₂
    have hu₂ : 0 ≤ u₂ := (Real.exp_pos _).le.trans h₂
    have : Real.exp (-(1 / 100) * L) / L ≤ u₂ / L₀ :=
      div_le_div₀ hu₂ he hL₀pos hL
    have : 1000001 / 1000000 * (251012 / 100000) * Real.exp (-(1 / 100) * L) / L ≤
        1000001 / 1000000 * (251012 / 100000) * u₂ / L₀ := by
      rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left this (by norm_num)
    linarith
  have hX0 : 0 ≤ D / 2499 + 1000001 / 1000000 * (251012 / 100000) * Real.exp (-(1 / 100) * L) / L := by
    have := Real.exp_pos (-(1 / 100) * L); positivity
  have hfrac : L ^ 2 / (C2 * G) ≤ 1 / (65 / 100 * (372 / 1000) * (245 / 1000) ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 65 / 100 * (372 / 1000 * (245 / 1000 * L) ^ 2) ≤ C2 * G :=
      mul_le_mul hC2.le hG (by positivity) (by linarith)
    nlinarith
  have t1 : (D / 2499 + 1000001 / 1000000 * (251012 / 100000) * Real.exp (-(1 / 100) * L) / L) *
      L ^ 2 / (C2 * G) ≤ (D / 2499 + 1000001 / 1000000 * (251012 / 100000) * u₂ / L₀) /
          (65 / 100 * (372 / 1000) * (245 / 1000) ^ 2) := by
    rw [mul_div_assoc, div_eq_mul_one_div _ (65 / 100 * (372 / 1000) * (245 / 1000) ^ 2)]
    exact mul_le_mul hX hfrac (by positivity) (hX0.trans hX)
  -- second term
  set κ := 1 - 245 / 1000 * (1 + 1 / bAll)
  have hκ : 2 ≤ κ * L₀ := by
    simp only [κ]; rw [bAll_eq]; nlinarith
  have hκ' : 2 ≤ 755 / 1000 * L₀ := by nlinarith
  have s3 := sq_mul_exp_neg_le hL₀pos hκ' hL
  have s4 := sq_mul_exp_neg_le hL₀pos hκ hL
  have t2 : L ^ 2 / C2 * (Real.exp (-(755 / 1000) * L) + Real.exp (-κ * L)) ≤
      L₀ ^ 2 / (65 / 100) * (u₃ + u₄) := by
    have e3 : L ^ 2 * Real.exp (-(755 / 1000) * L) ≤ L₀ ^ 2 * u₃ :=
      s3.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
    have e4 : L ^ 2 * Real.exp (-κ * L) ≤ L₀ ^ 2 * u₄ :=
      s4.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))
    have hsum : L ^ 2 * (Real.exp (-(755 / 1000) * L) + Real.exp (-κ * L)) ≤ L₀ ^ 2 * (u₃ + u₄) := by
      nlinarith
    have h0 : 0 ≤ L ^ 2 * (Real.exp (-(755 / 1000) * L) + Real.exp (-κ * L)) := by
      have := Real.exp_pos (-(755 / 1000) * L); have := Real.exp_pos (-κ * L); positivity
    calc L ^ 2 / C2 * (Real.exp (-(755 / 1000) * L) + Real.exp (-κ * L))
        = L ^ 2 * (Real.exp (-(755 / 1000) * L) + Real.exp (-κ * L)) / C2 := by ring
      _ ≤ L₀ ^ 2 * (u₃ + u₄) / (65 / 100) := div_le_div₀ (h0.trans hsum) hsum (by norm_num) hC2.le
      _ = _ := by ring
  linarith

theorem exp_neg_le_q {s U : ℚ} (h : expNegLe s U = true) {x : ℝ} (hx : x = -(s : ℝ)) :
    Real.exp x ≤ U := hx ▸ exp_neg_le_of h

set_option maxRecDepth 100000 in
/-- Theorem 4.1 on `980 ≤ log N ≤ 4600` (triangular bridge), from the fine premises. -/
theorem bridge_of_fine (P : AllEvenCellPremises) :
    ∀ N : ℕ, Even N → (980 : ℝ) ≤ Real.log N → Real.log N ≤ 4600 →
      (3944384343 / 10 ^ 12 : ℝ) * H N < D bAll N := by
  intro N hN h1 h2
  have hconv := availSum_le bAll N (cellWeight false) 1 (by simpa [supWeight] using weight_bounds false)
  have hav := P.bridge_lower N hN h1 h2
  have hex := P.bridge_exclusion N hN h1 h2
  have hN2 : 2 ≤ N := by
    by_contra hc
    have : (N : ℝ) ≤ 1 := by exact_mod_cast (show N ≤ 1 by omega)
    have := Real.log_nonpos (Nat.cast_nonneg N) this
    linarith
  simp only [mul_one] at hconv
  set L := Real.log N
  have hL : 0 < L := by linarith
  have u1 : Real.exp (301 / 100 - 20 / 1000 * 980) ≤
      (623813178392502449957812241118359 / 10 ^ 40 : ℚ) :=
    exp_neg_le_q (s := 1659 / 100) (by decide +kernel) (by push_cast; norm_num)
  have u2 : Real.exp (-(1 / 100) * 980) ≤ (443612795457415854471020355723 / (8 * 10 ^ 33) : ℚ) :=
    exp_neg_le_q (s := 49 / 5) (by decide +kernel) (by push_cast; norm_num)
  have u3 : Real.exp (-(755 / 1000) * 980) ≤ (1 / 10 ^ 100 : ℚ) :=
    exp_neg_le_q (s := 7399 / 10) (by decide +kernel) (by push_cast; norm_num)
  have u4 : Real.exp (-(1 - 245 / 1000 * (1 + 1 / bAll)) * 980) ≤ (1 / 10 ^ 100 : ℚ) :=
    exp_neg_le_q (s := (1 - 245 / 1000 * (1 + 2500 / 2499)) * 980) (by decide +kernel)
      (by rw [bAll_eq]; push_cast; norm_num)
  push_cast at u1 u2 u3 u4
  have ht := tailBound_le P (D := 2501 / 10000) (by norm_num) (le_refl 980) h1 u2 u3 u4
  have hlam : (112273 / 10000 - 903054 / 100000 - 216659 / 100000
      - 25 / 1000 * 980 ^ 2 * (623813178392502449957812241118359 / 10 ^ 40)
      - 325 / 100000 - 306 / 100000 - 66 / 100000 - 3 / 1000000 - 1 / 10000000) / 2 ≤ bridgeLower := by
    unfold bridgeLower; linarith
  have hγ := two_exp_neg_gamma
  have hCN := CN_pos N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set U := CN N * N / L
  have hU : 0 < U := by positivity
  have hlam0 : 0 ≤ bridgeLower := le_trans (by norm_num) hlam
  -- `D L ≥ (λ - τ) U`
  have hDL : (bridgeLower - tailBound (2501 / 10000) L) * U ≤ (D bAll N : ℝ) * L := by
    have : bridgeLower * U ≤ bridgeLower * (2 * Real.exp (-eulerMascheroniConstant)) * CN N * N / L := by
      simp only [U]
      have := mul_le_mul_of_nonneg_left hγ hlam0
      calc bridgeLower * (CN N * N / L) = bridgeLower * 1 * (CN N * N / L) := by ring
        _ ≤ bridgeLower * (2 * Real.exp (-eulerMascheroniConstant)) * (CN N * N / L) := by gcongr
        _ = _ := by ring
    simp only [U] at this ⊢
    have e1 : tailBound (2501 / 10000) L * CN N * N / L = tailBound (2501 / 10000) L * (CN N * N / L) := by
      ring
    have e2 : (bridgeLower - tailBound (2501 / 10000) L) * (CN N * N / L) =
      bridgeLower * (CN N * N / L) - tailBound (2501 / 10000) L * (CN N * N / L) := by ring
    linarith
  have hnum : (3944384343 / 10 ^ 12 : ℝ) < bridgeLower - tailBound (2501 / 10000) L := by
    have := sub_le_sub hlam ht
    refine lt_of_lt_of_le ?_ this
    norm_num
  have hUL : U = H N * L := by simp only [U, H, L]; field_simp
  have hHpos := H_pos hN2
  have key : (3944384343 / 10 ^ 12 : ℝ) * H N * L < D bAll N * L := by
    calc (3944384343 / 10 ^ 12 : ℝ) * H N * L
        < (bridgeLower - tailBound (2501 / 10000) L) * (H N * L) := by
          rw [← mul_assoc]; gcongr
      _ = (bridgeLower - tailBound (2501 / 10000) L) * U := by rw [hUL]
      _ ≤ _ := hDL
  exact lt_of_mul_lt_mul_right key hL.le

set_option maxRecDepth 100000 in
/-- Theorem 4.1 on `log N ≥ 4600` (unweighted half-line), from the fine premises. -/
theorem half_line_of_fine (P : AllEvenCellPremises) :
    ∀ N : ℕ, Even N → (4600 : ℝ) ≤ Real.log N →
      (4 / 10 ^ 4 : ℝ) * H N < D bAll N := by
  intro N hN h1
  have hN2 : 2 ≤ N := by
    by_contra hc
    have : (N : ℝ) ≤ 1 := by exact_mod_cast (show N ≤ 1 by omega)
    have := Real.log_nonpos (Nat.cast_nonneg N) this
    linarith
  have hHpos := H_pos hN2
  have hcnt : ((countWith N SqfTwo : ℕ) : ℝ) ≤ D bAll N + countWith N (ExclSqf bAll) := by
    exact_mod_cast countWith_le bAll N
  have hlow := P.halfline_lower N hN h1
  have hex := P.halfline_exclusion N hN h1
  set L := Real.log N
  have hL : 0 < L := by linarith
  have u2 : Real.exp (-(1 / 100) * 4600) ≤ (1 / 10 ^ 19 : ℚ) :=
    exp_neg_le_q (s := 46) (by decide +kernel) (by push_cast; norm_num)
  have u3 : Real.exp (-(755 / 1000) * 4600) ≤ (1 / 10 ^ 100 : ℚ) :=
    exp_neg_le_q (s := 3473) (by decide +kernel) (by push_cast; norm_num)
  have u4 : Real.exp (-(1 - 245 / 1000 * (1 + 1 / bAll)) * 4600) ≤ (1 / 10 ^ 100 : ℚ) :=
    exp_neg_le_q (s := (1 - 245 / 1000 * (1 + 2500 / 2499)) * 4600) (by decide +kernel)
      (by rw [bAll_eq]; push_cast; norm_num)
  push_cast at u2 u3 u4
  have ht := tailBound_le P (D := 501 / 1000) (by norm_num) (by norm_num) h1 u2 u3 u4
  have hγ := EulerGamma.two_exp_neg_gamma_ge
  have hnum : (4 / 10 ^ 4 : ℝ) < 127 / 10000 * (1122914 / 1000000) - tailBound (501 / 1000) L := by
    have : (4 / 10 ^ 4 : ℝ) < 127 / 10000 * (1122914 / 1000000) -
      ((501 / 1000 / 2499 + 1000001 / 1000000 * (251012 / 100000) * (1 / 10 ^ 19) / 4600) /
          (65 / 100 * (372 / 1000) * (245 / 1000) ^ 2)
        + 4600 ^ 2 / (65 / 100) * (1 / 10 ^ 100 + 1 / 10 ^ 100)) := by norm_num
    linarith
  have hlow' : 127 / 10000 * (1122914 / 1000000) * H N ≤ countWith N SqfTwo := by
    refine le_trans ?_ hlow
    have := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hγ (show (0 : ℝ) ≤ 127 / 10000 by norm_num)) hHpos.le
    linarith
  have := mul_lt_mul_of_pos_right hnum hHpos
  have e : (127 / 10000 * (1122914 / 1000000) - tailBound (501 / 1000) L) * H N =
    127 / 10000 * (1122914 / 1000000) * H N - tailBound (501 / 1000) L * H N := by ring
  linarith

/-- `AllEvenPremises` from the Goldbach verification and the fine premises. -/
theorem allEvenPremises_of_fine (P : AllEvenCellPremises)
    (hG : ∀ N : ℕ, Even N → 4 ≤ N → N ≤ 4 * 10 ^ 18 →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = N) : AllEvenPremises where
  goldbach_verified := hG
  cells := cells_of_fine P
  bridge := bridge_of_fine P
  half_line := half_line_of_fine P

end GoldbachBelowTwo
