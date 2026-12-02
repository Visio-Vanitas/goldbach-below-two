import Mathlib

/-!
# Certified prime products `∏_{2<ℓ≤M} r(ℓ)` (for `v(z)` of paper §4.1)

* `primeB n` : trial division by the primes below `191`; equals `n.Prime` for `n < 191²`.
* `segQ r s k` : `∏_{n ∈ [s, s+k), n odd prime} r n` (rational, kernel-computable).
* `PP r M = ∏_{ℓ ≤ M, ℓ prime, 2 < ℓ} r ℓ` (real) and `PP_add`: `PP r (s+k) = PP r s · segQ`.
* `chainOK` : a chain of rounded-down checkpoints `(Mᵢ, Wᵢ)` with
  `Wᵢ₊₁ ≤ Wᵢ · segQ r (Mᵢ+1) (Mᵢ₊₁-Mᵢ)`; `chainOK_sound` gives `Wᵢ ≤ PP r Mᵢ`.
-/

open Finset

namespace GoldbachBelowTwo.AllEvenCells

/-- The primes below `191`. -/
def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
    97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181]

/-- Trial division by the primes below `191`. -/
def primeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes.all (fun p => decide (n < p * p) || n % p != 0)

/-- Bound of validity of `primeB`. -/
def primeBound : ℕ := 191 * 191

theorem smallPrimes_complete : ∀ m < 191, m.Prime → m ∈ smallPrimes := by
  decide +kernel

theorem primeB_iff {n : ℕ} (hn : n < primeBound) : primeB n = true ↔ n.Prime := by
  unfold primeB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hnp
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hlt : n.minFac < 191 := by
      by_contra h
      have : 191 * 191 ≤ n.minFac ^ 2 := by nlinarith
      unfold primeBound at hn; omega
    have hmem := smallPrimes_complete _ hlt hm
    rcases hall _ hmem with h | h
    · rw [sq] at hsq; omega
    · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))
  · intro hp
    refine ⟨hp.two_le, fun p hpmem => ?_⟩
    by_cases hd : n % p = 0
    · left
      have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero hd
      have hp2 : 2 ≤ p := by
        have : ∀ q ∈ smallPrimes, 2 ≤ q := by decide
        exact this p hpmem
      rcases (Nat.prime_def.mp hp).2 p hdvd with h | h
      · omega
      · subst h; nlinarith
    · right; exact hd

/-- The real product `∏_{ℓ ≤ M, ℓ odd prime} r ℓ`. -/
noncomputable def PP (r : ℕ → ℝ) (M : ℕ) : ℝ :=
  ∏ ℓ ∈ (range (M + 1)).filter (fun ℓ => ℓ.Prime ∧ 2 < ℓ), r ℓ

/-- One factor, classically. -/
noncomputable def PPfac (r : ℕ → ℝ) (n : ℕ) : ℝ := by
  classical exact if n.Prime ∧ 2 < n then r n else 1

theorem PP_succ (r : ℕ → ℝ) (M : ℕ) : PP r (M + 1) = PP r M * PPfac r (M + 1) := by
  classical
  unfold PP PPfac
  rw [Finset.range_add_one, filter_insert]
  split_ifs with h
  · rw [prod_insert (by simp), mul_comm]
  · rw [mul_one]

theorem PP_add (r : ℕ → ℝ) (s : ℕ) :
    ∀ k, PP r (s + k) = PP r s * ((List.range' (s + 1) k).map (PPfac r)).prod := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, PP_succ, ih, List.range'_concat, List.map_append, List.prod_append,
      mul_assoc]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [show s + 1 + 1 * k = s + k + 1 by omega]

/-- The rational factor: `r n` at odd primes `n`, else `1`. -/
def segFac (r : ℕ → ℚ) (n : ℕ) : ℚ := if primeB n && decide (2 < n) then r n else 1

/-- `∏_{n ∈ [s, s+k)} segFac r n`. -/
def segQ (r : ℕ → ℚ) (s k : ℕ) : ℚ := ((List.range' s k).map (segFac r)).prod

theorem segQ_cast (r : ℕ → ℚ) (s k : ℕ) (hk : s + k ≤ primeBound) :
    ((segQ r s k : ℚ) : ℝ) = ((List.range' s k).map (PPfac (fun n => (r n : ℝ)))).prod := by
  classical
  unfold segQ
  rw [Rat.cast_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left (fun n hn => ?_)
  rw [List.mem_range'_1] at hn
  have hb := primeB_iff (n := n) (by omega)
  simp only [Function.comp_apply, segFac, PPfac]
  by_cases hp : n.Prime <;> by_cases h2 : 2 < n <;> simp [hp, h2, hb]

theorem segQ_nonneg (r : ℕ → ℚ) (hr : ∀ n, 2 < n → 0 ≤ r n) (s k : ℕ) : 0 ≤ segQ r s k := by
  unfold segQ
  apply List.prod_nonneg
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨n, -, rfl⟩ := hx
  unfold segFac
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact hr n h.2
  · norm_num

/-- `segQ` by binary splitting (the kernel evaluates short lists only). -/
def segBin (r : ℕ → ℚ) : ℕ → ℕ → ℕ → ℚ
  | 0, s, k => segQ r s k
  | d + 1, s, k => if k ≤ 256 then segQ r s k else segBin r d s (k / 2) * segBin r d (s + k / 2) (k - k / 2)

theorem segBin_eq (r : ℕ → ℚ) : ∀ d s k, segBin r d s k = segQ r s k
  | 0, s, k => rfl
  | d + 1, s, k => by
    unfold segBin
    split_ifs
    · rfl
    · rw [segBin_eq r d, segBin_eq r d]
      unfold segQ
      rw [← List.prod_append, ← List.map_append, List.range'_append_1,
        show k / 2 + (k - k / 2) = k by omega]

/-- A chain of rounded-down checkpoints starting from `(M, W)`. -/
def chainOK (r : ℕ → ℚ) : ℕ → ℚ → List (ℕ × ℚ) → Bool
  | _, _, [] => true
  | M, W, e :: l =>
    decide (M ≤ e.1) && decide (e.1 < primeBound) && decide (0 ≤ e.2) &&
      decide (e.2 ≤ W * segBin r 30 (M + 1) (e.1 - M)) && chainOK r e.1 e.2 l

theorem chainOK_sound (r : ℕ → ℚ) (hr : ∀ n, 2 < n → 0 ≤ r n) :
    ∀ (l : List (ℕ × ℚ)) (M : ℕ) (W : ℚ), chainOK r M W l = true →
      (W : ℝ) ≤ PP (fun n => (r n : ℝ)) M → ∀ e ∈ l, (e.2 : ℝ) ≤ PP (fun n => (r n : ℝ)) e.1
  | [], _, _, _, _ => by simp
  | e :: l, M, W, h, hW => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hM, hb⟩, -⟩, he⟩, hl⟩ := h
    rw [segBin_eq] at he
    have hstep : (e.2 : ℝ) ≤ PP (fun n => (r n : ℝ)) e.1 := by
      have hk : e.1 = M + (e.1 - M) := by omega
      have hseg := segQ_cast r (M + 1) (e.1 - M) (by omega)
      have hnn : (0 : ℝ) ≤ (segQ r (M + 1) (e.1 - M) : ℚ) := by
        exact_mod_cast segQ_nonneg r hr _ _
      calc (e.2 : ℝ) ≤ ((W * segQ r (M + 1) (e.1 - M) : ℚ) : ℝ) := by exact_mod_cast he
        _ = (W : ℝ) * ((segQ r (M + 1) (e.1 - M) : ℚ) : ℝ) := by push_cast; ring
        _ ≤ PP (fun n => (r n : ℝ)) M * ((segQ r (M + 1) (e.1 - M) : ℚ) : ℝ) :=
            mul_le_mul_of_nonneg_right hW hnn
        _ = PP (fun n => (r n : ℝ)) e.1 := by
            rw [hseg, ← PP_add]; congr 1; omega
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | he'
    · exact hstep
    · exact chainOK_sound r hr l e.1 e.2 hl hstep e' he'

/-- The last checkpoint of a chain (or the start). -/
def chainLast : ℕ × ℚ → List (ℕ × ℚ) → ℕ × ℚ
  | s, [] => s
  | _, e :: l => chainLast e l

theorem chainLast_sound (r : ℕ → ℚ) (hr : ∀ n, 2 < n → 0 ≤ r n) :
    ∀ (l : List (ℕ × ℚ)) (s : ℕ × ℚ), chainOK r s.1 s.2 l = true →
      (s.2 : ℝ) ≤ PP (fun n => (r n : ℝ)) s.1 →
      ((chainLast s l).2 : ℝ) ≤ PP (fun n => (r n : ℝ)) (chainLast s l).1
  | [], s, _, hs => hs
  | e :: l, s, h, hs => by
    have h' := h
    simp only [chainOK, Bool.and_eq_true] at h'
    have he := chainOK_sound r hr (e :: l) s.1 s.2 h hs e (List.mem_cons_self ..)
    exact chainLast_sound r hr l e h'.2 he

end GoldbachBelowTwo.AllEvenCells
