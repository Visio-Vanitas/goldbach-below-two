import GoldbachBelowTwo.External.AllEvenCellPremises
import GoldbachBelowTwo.External.MertensDusart
import GoldbachBelowTwo.Certificates.AllEvenCells.VProdCheck
import GoldbachBelowTwo.Analytic.EulerGamma

/-!
# `v(z) ≥ Vlo` for the 1,904 cells (field `v_lower`, paper §4.1)

`v(z) = ∏_{2<ℓ≤z} (ℓ-2)/(ℓ-1)`, `z = e^t`.

* `log z ≤ 10.375` (1,354 cells): exact products over the primes `≤ 32050`, recomputed by trial
  division in the kernel (`VProdCheck.lean`), `e^t < M + 1` by `exp_bound'`.
* `10.375 < log z < 12.875` and `log z > 18` (332 cells): `v(z) = 2 ∏_{p≤z}(1-1/p) · ∏_{2<ℓ≤z}
  (1 - 1/(ℓ-1)²)`, Dusart's Mertens bound (`DusartMertensPremise`), `2e^{-γ} ≥ 1.122914`, and the
  twin product `≥ ∏_{2<ℓ≤30000}(1-1/(ℓ-1)²) · (1 - 1/29999)` (kernel-checked head, telescoping
  tail).
* `12.875 ≤ log z ≤ 18` (218 cells): there the Li–Shen values `Vlo` come from an exact sieve up
  to `e^{18}` (≈ 6.6·10⁷) and lie above Dusart's bound; they remain a premise (`hband`).

Main result: `v_lower_of`.
-/

open Real Finset

namespace GoldbachBelowTwo

open AllEvenCells

/-! ### Real-side lemmas on `PP` -/

theorem list_prod_le_one : ∀ l : List ℝ, (∀ x ∈ l, 0 ≤ x ∧ x ≤ 1) → 0 ≤ l.prod ∧ l.prod ≤ 1
  | [], _ => by simp
  | x :: l, h => by
    have hx := h x (List.mem_cons_self ..)
    have hl := list_prod_le_one l (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.prod_cons]
    exact ⟨mul_nonneg hx.1 hl.1, by nlinarith⟩

/-- Weierstrass: `∏ (1 - aᵢ) ≥ 1 - ∑ aᵢ` for `aᵢ ∈ [0,1]` (lists). -/
theorem list_one_sub_sum_le_prod (a : ℕ → ℝ) :
    ∀ l : List ℕ, (∀ n ∈ l, 0 ≤ a n ∧ a n ≤ 1) →
      1 - (l.map a).sum ≤ (l.map (fun n => 1 - a n)).prod
  | [], _ => by simp
  | n :: l, h => by
    have hn := h n (List.mem_cons_self ..)
    have hl := list_one_sub_sum_le_prod a l (fun m hm => h m (List.mem_cons_of_mem _ hm))
    have hS : 0 ≤ (l.map a).sum := List.sum_nonneg (fun x hx => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
      exact (h m (List.mem_cons_of_mem _ hm)).1)
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    nlinarith

theorem PP_nonneg (r : ℕ → ℝ) (hr : ∀ n, n.Prime → 2 < n → 0 ≤ r n) (M : ℕ) : 0 ≤ PP r M := by
  unfold PP
  exact prod_nonneg (fun n hn => by
    simp only [mem_filter] at hn; exact hr n hn.2.1 hn.2.2)

/-- Larger range, smaller product (factors in `[0,1]`). -/
theorem PP_anti (r : ℕ → ℝ) (hr : ∀ n, n.Prime → 2 < n → 0 ≤ r n ∧ r n ≤ 1) {m M : ℕ}
    (h : m ≤ M) : PP r M ≤ PP r m := by
  classical
  have e := PP_add r m (M - m)
  rw [show m + (M - m) = M by omega] at e
  rw [e]
  have hl := list_prod_le_one ((List.range' (m + 1) (M - m)).map (PPfac r)) (fun x hx => by
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
    unfold PPfac
    split_ifs with hn
    · exact hr n hn.1 hn.2
    · norm_num)
  have h0 := PP_nonneg r (fun n hp h2 => (hr n hp h2).1) m
  nlinarith [hl.1, hl.2]

theorem vr_cast (n : ℕ) : ((vr n : ℚ) : ℝ) = ((n : ℝ) - 2) / ((n : ℝ) - 1) := by
  unfold vr; push_cast; ring

theorem twr_cast (n : ℕ) : ((twr n : ℚ) : ℝ) = 1 - 1 / ((n : ℝ) - 1) ^ 2 := by
  unfold twr; push_cast; ring

theorem vProd_eq_PP (z : ℝ) : vProd z = PP (fun n => ((vr n : ℚ) : ℝ)) ⌊z⌋₊ := by
  unfold vProd PP oddPrimesUpTo
  exact prod_congr rfl (fun n _ => (vr_cast n).symm)

theorem vr_mem {n : ℕ} (h : 2 < n) : 0 ≤ ((vr n : ℚ) : ℝ) ∧ ((vr n : ℚ) : ℝ) ≤ 1 := by
  rw [vr_cast]
  have : (3 : ℝ) ≤ n := by exact_mod_cast h
  constructor
  · exact div_nonneg (by linarith) (by linarith)
  · rw [div_le_one (by linarith)]; linarith

theorem twr_mem {n : ℕ} (h : 2 < n) : 0 ≤ ((twr n : ℚ) : ℝ) ∧ ((twr n : ℚ) : ℝ) ≤ 1 := by
  have h0 : (0 : ℝ) ≤ (twr n : ℚ) := by exact_mod_cast twr_nonneg n h
  refine ⟨h0, ?_⟩
  rw [twr_cast]
  have : (3 : ℝ) ≤ n := by exact_mod_cast h
  have : 0 ≤ 1 / ((n : ℝ) - 1) ^ 2 := by positivity
  linarith

theorem PP_vr_one : PP (fun n => ((vr n : ℚ) : ℝ)) 2 = 1 := by
  unfold PP; rw [show (range (2 + 1)).filter (fun ℓ => ℓ.Prime ∧ 2 < ℓ) = ∅ by decide]; simp

theorem PP_twr_one : PP (fun n => ((twr n : ℚ) : ℝ)) 2 = 1 := by
  unfold PP; rw [show (range (2 + 1)).filter (fun ℓ => ℓ.Prime ∧ 2 < ℓ) = ∅ by decide]; simp

/-! ### The kernel tables, read back -/

theorem chainLast_cons (s s' : ℕ × ℚ) (e : ℕ × ℚ) (l : List (ℕ × ℚ)) :
    chainLast s (e :: l) = chainLast s' (e :: l) := rfl

/-- One table piece: from a sound start, every entry is sound and so is the last checkpoint. -/
theorem piece_sound (r : ℕ → ℚ) (hr : ∀ n, 2 < n → 0 ≤ r n) (s : ℕ × ℚ) (l : List (ℕ × ℚ))
    (h : chainOK r s.1 s.2 l = true) (hs : (s.2 : ℝ) ≤ PP (fun n => (r n : ℝ)) s.1) :
    (∀ e ∈ l, (e.2 : ℝ) ≤ PP (fun n => (r n : ℝ)) e.1) ∧
      ((chainLast s l).2 : ℝ) ≤ PP (fun n => (r n : ℝ)) (chainLast s l).1 :=
  ⟨chainOK_sound r hr l s.1 s.2 h hs, chainLast_sound r hr l s h hs⟩

theorem tab_exp {l : List (ℚ × ℕ × ℚ)} (h : tabOK l = true) :
    ∀ e ∈ l, Real.exp (e.1 : ℝ) < (e.2.1 : ℝ) + 1 := by
  intro e he
  unfold tabOK at h
  have := List.all_eq_true.1 h e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at this
  obtain ⟨⟨h0, h1⟩, h2⟩ := this
  refine (exp_le_expUpQ h0 h1).trans_lt ?_
  exact_mod_cast h2

theorem mem_toChain {l : List (ℚ × ℕ × ℚ)} {e : ℚ × ℕ × ℚ} (he : e ∈ l) :
    (e.2.1, e.2.2) ∈ toChain l := List.mem_map_of_mem he

/-- All exact entries. -/
def vTabAll : List (ℚ × ℕ × ℚ) := vPiece1 ++ vPiece2 ++ vPiece3 ++ vPiece4 ++ vPiece5

theorem vTabAll_sound : ∀ e ∈ vTabAll,
    (e.2.2 : ℝ) ≤ PP (fun n => ((vr n : ℚ) : ℝ)) e.2.1 ∧ Real.exp (e.1 : ℝ) < (e.2.1 : ℝ) + 1 := by
  have hr := vr_nonneg
  have s1 := piece_sound vr hr (2, 1) _ vPiece1_ok.1 (by
    simp only [Rat.cast_one]; rw [PP_vr_one])
  have s2 := piece_sound vr hr _ _ vPiece2_ok.1 s1.2
  have s3 := piece_sound vr hr _ _ vPiece3_ok.1 (by
    rw [show chainLast (2, 1) (toChain vPiece2) = chainLast (chainLast (2, 1) (toChain vPiece1))
      (toChain vPiece2) from rfl]; exact s2.2)
  have s4 := piece_sound vr hr _ _ vPiece4_ok.1 (by
    rw [show chainLast (2, 1) (toChain vPiece3) = chainLast (chainLast (2, 1) (toChain vPiece2))
      (toChain vPiece3) from rfl]; exact s3.2)
  have s5 := piece_sound vr hr _ _ vPiece5_ok.1 (by
    rw [show chainLast (2, 1) (toChain vPiece4) = chainLast (chainLast (2, 1) (toChain vPiece3))
      (toChain vPiece4) from rfl]; exact s4.2)
  intro e he
  simp only [vTabAll, List.mem_append] at he
  rcases he with (((he | he) | he) | he) | he
  · exact ⟨s1.1 _ (mem_toChain he), tab_exp vPiece1_ok.2 e he⟩
  · exact ⟨s2.1 _ (mem_toChain he), tab_exp vPiece2_ok.2 e he⟩
  · exact ⟨s3.1 _ (mem_toChain he), tab_exp vPiece3_ok.2 e he⟩
  · exact ⟨s4.1 _ (mem_toChain he), tab_exp vPiece4_ok.2 e he⟩
  · exact ⟨s5.1 _ (mem_toChain he), tab_exp vPiece5_ok.2 e he⟩

/-- The twin-product lower bound at `30000`. -/
def twinW : ℚ := (chainLast (2, 1) twinPiece5).2

theorem twinW_le : (twinW : ℝ) ≤ PP (fun n => ((twr n : ℚ) : ℝ)) 30000 := by
  have hr := twr_nonneg
  have s1 := piece_sound twr hr (2, 1) _ twin1_ok (by simp only [Rat.cast_one]; rw [PP_twr_one])
  have s2 := piece_sound twr hr _ _ twin2_ok s1.2
  have s3 := piece_sound twr hr _ _ twin3_ok (by
    rw [show chainLast (2, 1) twinPiece2 = chainLast (chainLast (2, 1) twinPiece1) twinPiece2
      from rfl]; exact s2.2)
  have s4 := piece_sound twr hr _ _ twin4_ok (by
    rw [show chainLast (2, 1) twinPiece3 = chainLast (chainLast (2, 1) twinPiece2) twinPiece3
      from rfl]; exact s3.2)
  have s5 := piece_sound twr hr _ _ twin5_ok (by
    rw [show chainLast (2, 1) twinPiece4 = chainLast (chainLast (2, 1) twinPiece3) twinPiece4
      from rfl]; exact s4.2)
  have h := s5.2
  rw [show chainLast (chainLast (2, 1) twinPiece4) twinPiece5 = chainLast (2, 1) twinPiece5
    from rfl] at h
  have hM : (chainLast (2, 1) twinPiece5).1 = 30000 := rfl
  rw [hM] at h
  exact h

/-! ### The twin tail -/

/-- Telescoping: `∑_{n ∈ [s, s+k)} 1/(n-1)² ≤ 1/(s-2) - 1/(s+k-2)` for `s ≥ 3`. -/
theorem tail_inv_sq (s : ℕ) (hs : 3 ≤ s) : ∀ k,
    ((List.range' s k).map (fun n : ℕ => 1 / ((n : ℝ) - 1) ^ 2)).sum ≤
      1 / ((s : ℝ) - 2) - 1 / ((s : ℝ) + k - 2)
  | 0 => by simp
  | k + 1 => by
    have ih := tail_inv_sq s hs k
    rw [List.range'_concat, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have hs' : (3 : ℝ) ≤ s := by exact_mod_cast hs
    push_cast
    have hk : (0 : ℝ) ≤ k := by positivity
    have key : 1 / ((s : ℝ) + 1 * k - 1) ^ 2 ≤
        1 / ((s : ℝ) + k - 2) - 1 / ((s : ℝ) + (k + 1) - 2) := by
      rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by nlinarith)
        (by nlinarith)]
      nlinarith
    linarith

theorem twin_tail_gen (P : ℕ) (hP : 3 ≤ P) (M : ℕ) (hM : P ≤ M) :
    PP (fun n => ((twr n : ℚ) : ℝ)) P * (1 - 1 / ((P : ℝ) - 1)) ≤ PP (fun n => ((twr n : ℚ) : ℝ)) M := by
  classical
  have e := PP_add (fun n => ((twr n : ℚ) : ℝ)) P (M - P)
  rw [show P + (M - P) = M by omega] at e
  rw [e]
  set a : ℕ → ℝ := fun n => if n.Prime ∧ 2 < n then 1 / ((n : ℝ) - 1) ^ 2 else 0
  have hfac : ∀ n, PPfac (fun n => ((twr n : ℚ) : ℝ)) n = 1 - a n := by
    intro n; unfold PPfac; simp only [a]
    split_ifs <;> simp [twr_cast]
  have hl : (List.range' (P + 1) (M - P)).map (PPfac (fun n => ((twr n : ℚ) : ℝ))) =
      (List.range' (P + 1) (M - P)).map (fun n => 1 - a n) :=
    List.map_congr_left (fun n _ => hfac n)
  rw [hl]
  have ha : ∀ n ∈ List.range' (P + 1) (M - P), 0 ≤ a n ∧ a n ≤ 1 := by
    intro n hn
    rw [List.mem_range'_1] at hn
    have : (P : ℝ) + 1 ≤ n := by exact_mod_cast hn.1
    have : (3 : ℝ) ≤ P := by exact_mod_cast hP
    simp only [a]
    split_ifs
    · refine ⟨by positivity, ?_⟩
      rw [div_le_one (by nlinarith)]; nlinarith
    · norm_num
  have hW := list_one_sub_sum_le_prod a _ ha
  have hsum : ((List.range' (P + 1) (M - P)).map a).sum ≤ 1 / ((P : ℝ) - 1) := by
    calc ((List.range' (P + 1) (M - P)).map a).sum
        ≤ ((List.range' (P + 1) (M - P)).map (fun n : ℕ => 1 / ((n : ℝ) - 1) ^ 2)).sum := by
          apply List.sum_le_sum
          intro n hn
          simp only [a]
          split_ifs
          · rfl
          · positivity
      _ ≤ 1 / (((P + 1 : ℕ) : ℝ) - 2) - 1 / (((P + 1 : ℕ) : ℝ) + (M - P : ℕ) - 2) :=
          tail_inv_sq _ (by omega) _
      _ ≤ 1 / ((P : ℝ) - 1) := by
          have h3 : (3 : ℝ) ≤ P := by exact_mod_cast hP
          have : (0 : ℝ) ≤ 1 / (((P + 1 : ℕ) : ℝ) + (M - P : ℕ) - 2) := by
            apply div_nonneg zero_le_one; push_cast; linarith [(Nat.cast_nonneg (M - P) : (0:ℝ) ≤ _)]
          have e : ((P + 1 : ℕ) : ℝ) - 2 = (P : ℝ) - 1 := by push_cast; ring
          rw [e] at *; linarith
  have h0 := PP_nonneg (fun n => ((twr n : ℚ) : ℝ)) (fun n _ h2 => (twr_mem h2).1) P
  apply mul_le_mul_of_nonneg_left _ h0
  linarith

theorem twin_tail (M : ℕ) (hM : 30000 ≤ M) :
    PP (fun n => ((twr n : ℚ) : ℝ)) 30000 * (1 - 1 / 29999) ≤ PP (fun n => ((twr n : ℚ) : ℝ)) M := by
  have := twin_tail_gen 30000 (by norm_num) M hM
  norm_num at this ⊢; exact this

/-! ### `v(z) = 2 ∏_{p≤z}(1-1/p) · ∏_{2<ℓ≤z}(1-1/(ℓ-1)²)` -/

theorem vProd_split (z : ℝ) (hz : 2 ≤ ⌊z⌋₊) :
    vProd z = 2 * (∏ p ∈ (range (⌊z⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))) *
      PP (fun n => ((twr n : ℚ) : ℝ)) ⌊z⌋₊ := by
  classical
  have hins : (range (⌊z⌋₊ + 1)).filter Nat.Prime =
      insert 2 ((range (⌊z⌋₊ + 1)).filter (fun ℓ => ℓ.Prime ∧ 2 < ℓ)) := by
    ext p
    simp only [mem_filter, mem_insert, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      rcases h2.two_le.eq_or_lt with h | h
      · left; exact h.symm
      · right; exact ⟨h1, h2, h⟩
    · rintro (rfl | ⟨h1, h2, -⟩)
      · exact ⟨by omega, Nat.prime_two⟩
      · exact ⟨h1, h2⟩
  rw [hins, prod_insert (by simp)]
  unfold vProd oddPrimesUpTo PP
  rw [show (2 : ℝ) * ((1 - 1 / ((2 : ℕ) : ℝ)) *
      ∏ p ∈ (range (⌊z⌋₊ + 1)).filter (fun ℓ => ℓ.Prime ∧ 2 < ℓ), (1 - 1 / (p : ℝ))) *
      ∏ ℓ ∈ (range (⌊z⌋₊ + 1)).filter (fun ℓ => ℓ.Prime ∧ 2 < ℓ), ((twr ℓ : ℚ) : ℝ) =
      ∏ p ∈ (range (⌊z⌋₊ + 1)).filter (fun ℓ => ℓ.Prime ∧ 2 < ℓ),
        ((1 - 1 / (p : ℝ)) * ((twr p : ℚ) : ℝ)) by
    rw [prod_mul_distrib]; push_cast; ring]
  refine prod_congr rfl (fun ℓ hℓ => ?_)
  simp only [mem_filter] at hℓ
  have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.2.2
  rw [twr_cast]
  have e1 : (ℓ : ℝ) - 1 ≠ 0 := by linarith
  have e0 : (ℓ : ℝ) ≠ 0 := by linarith
  field_simp
  ring

/-! ### The per-cell check -/

/-- Lower bound for the twin product beyond `30000`. -/
def twinLo : ℚ := twinW * (1 - 1 / 29999)

/-- The `v`-check of one cell: exact table (`t ≤ 10.375`), band (premise), or Dusart. -/
def vCellOK (C : Cell) : Bool :=
  if C.t ≤ 83 / 8 then vTabAll.any (fun e => decide (e.1 = C.t) && decide (C.v ≤ e.2.2))
  else if 103 / 8 ≤ C.t ∧ C.t ≤ 18 then true
  else decide (C.v ≤ 1122914 / 1000000 / C.t * (1 - 1 / (5 * C.t ^ 3)) * twinLo) &&
    expGe C.t 30001


theorem v_lower_cell (hD : DusartMertensPremise) {C : Cell} (hC : vCellOK C = true)
    (hband : 103 / 8 ≤ C.t → C.t ≤ 18 → (C.v : ℝ) ≤ vProd (Real.exp C.t)) :
    (C.v : ℝ) ≤ vProd (Real.exp C.t) := by
  unfold vCellOK at hC
  split_ifs at hC with h1 h2
  · -- exact table
    obtain ⟨e, he, hee⟩ := List.any_eq_true.1 hC
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hee
    obtain ⟨het, hev⟩ := hee
    obtain ⟨hW, hexp⟩ := vTabAll_sound e he
    rw [het] at hexp
    have hfl : ⌊Real.exp (C.t : ℝ)⌋₊ ≤ e.2.1 := by
      have := (Nat.floor_lt (Real.exp_pos _).le).2 (by exact_mod_cast hexp :
        Real.exp (C.t : ℝ) < ((e.2.1 + 1 : ℕ) : ℝ))
      omega
    rw [vProd_eq_PP]
    calc (C.v : ℝ) ≤ e.2.2 := by exact_mod_cast hev
      _ ≤ _ := hW
      _ ≤ _ := PP_anti _ (fun n _ h => vr_mem h) hfl
  · exact hband h2.1 h2.2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
    obtain ⟨hv, hz⟩ := hC
    have hz' := le_exp_of hz
    push_cast at hz'
    set t : ℝ := ((C.t : ℚ) : ℝ) with htdef
    have ht : (83 / 8 : ℝ) < t := by
      have : (83 / 8 : ℚ) < C.t := not_le.mp h1
      have := (Rat.cast_lt (K := ℝ)).2 this
      rw [htdef]; push_cast at this; exact this
    have hfl : 30001 ≤ ⌊Real.exp t⌋₊ := Nat.le_floor (by exact_mod_cast hz')
    have hsplit := vProd_split (Real.exp t) (by omega)
    have hmert := hD (Real.exp t) (by linarith)
    rw [Real.log_exp] at hmert
    have htw := twin_tail _ (show 30000 ≤ ⌊Real.exp t⌋₊ by omega)
    have hW := twinW_le
    have hg := EulerGamma.two_exp_neg_gamma_ge
    have ht0 : 0 < t := by linarith
    have hcube : (1 : ℝ) / (5 * t ^ 3) ≤ 1 := by
      have h1t : (1 : ℝ) ≤ t := by linarith
      have : (1 : ℝ) ≤ t ^ 3 := one_le_pow₀ h1t
      rw [div_le_one (by positivity)]; linarith
    have hf0 : 0 ≤ 1 - 1 / (5 * t ^ 3) := by linarith
    have htw0 : (0 : ℝ) ≤ twinW := by
      have : (0 : ℚ) ≤ twinW := by simp only [twinW, chainLast, twinPiece5]; norm_num
      exact_mod_cast this
    have hTlo : ((twinLo : ℚ) : ℝ) ≤ PP (fun n => ((twr n : ℚ) : ℝ)) ⌊Real.exp t⌋₊ := by
      unfold twinLo; push_cast
      calc (twinW : ℝ) * (1 - 1 / 29999) ≤ PP (fun n => ((twr n : ℚ) : ℝ)) 30000 * (1 - 1 / 29999) :=
            mul_le_mul_of_nonneg_right hW (by norm_num)
        _ ≤ _ := htw
    have hTlo0 : (0 : ℝ) ≤ (twinLo : ℚ) := by
      unfold twinLo; push_cast; positivity
    have hv' : (C.v : ℝ) ≤ 1122914 / 1000000 / t * (1 - 1 / (5 * t ^ 3)) * (twinLo : ℚ) := by
      have := (Rat.cast_le (K := ℝ)).2 hv; push_cast at this; exact this
    rw [hsplit]
    set Mp := ∏ p ∈ (range (⌊Real.exp t⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))
    set Tw := PP (fun n => ((twr n : ℚ) : ℝ)) ⌊Real.exp t⌋₊
    have hA : 1122914 / 1000000 / t * (1 - 1 / (5 * t ^ 3)) ≤ 2 * Mp := by
      calc 1122914 / 1000000 / t * (1 - 1 / (5 * t ^ 3))
          ≤ 2 * Real.exp (-eulerMascheroniConstant) / t * (1 - 1 / (5 * t ^ 3)) := by
            apply mul_le_mul_of_nonneg_right _ hf0
            exact div_le_div_of_nonneg_right hg ht0.le
        _ = 2 * (Real.exp (-eulerMascheroniConstant) / t * (1 - 1 / (5 * t ^ 3))) := by ring
        _ ≤ 2 * Mp := by linarith
    have hA0 : 0 ≤ 1122914 / 1000000 / t * (1 - 1 / (5 * t ^ 3)) := by positivity
    calc (C.v : ℝ) ≤ 1122914 / 1000000 / t * (1 - 1 / (5 * t ^ 3)) * (twinLo : ℚ) := hv'
      _ ≤ 2 * Mp * Tw := mul_le_mul hA hTlo hTlo0 (by linarith)

/-- **`v_lower`** from Dusart's Mertens product and the band premise. -/
theorem v_lower_of (hD : DusartMertensPremise) (hok : allCells.all vCellOK = true)
    (hband : ∀ C ∈ allCells, 103 / 8 ≤ C.t → C.t ≤ 18 → (C.v : ℝ) ≤ vProd (Real.exp C.t)) :
    ∀ C ∈ allCells, (C.v : ℝ) ≤ vProd (Real.exp C.t) := fun C hC =>
  v_lower_cell hD (List.all_eq_true.1 hok C hC) (hband C hC)

end GoldbachBelowTwo
