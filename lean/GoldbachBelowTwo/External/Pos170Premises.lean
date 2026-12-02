import GoldbachBelowTwo.Certificates.Pos170
import GoldbachBelowTwo.External.Rows170Premises

/-!
# Per-pattern premises for the positive part of `1 + 1.70` (paper §3.5)

`SignedSievePremises.positive_upper` is one coarse inequality. Here it is split into one upper
bound per positive angular pattern, one per band-15 subinterval, and one for the remaining
remainders; the aggregation (`Σ cost = Cert.positiveCost`, `Σ pen·fee = Cert.microCharge`) and
the pointwise inequality behind the subinterval deductions are *proved*.

## Objects

For `m = N - p` let `sortedLabels N m` be the sorted band labels of its distinct prime factors.
For a band-15 subinterval `s = (lo, hi, pen, fee)` of `Pos170.segs`,
`segCount s N m = #{q ∣ m prime : lo ≤ log q / log N < hi}` (the marked positions in `s`), and
`microDed N m = Σ_s pen_s · segCount s N m` is the subinterval deduction of `m` (paper §2.6:
"a further nonnegative deduction for each factor, constant on each of twenty subintervals").
For a positive pattern `e` (weight `w = W/10^7 > 0`, `r = #15 in b`)
`phi e N m = w - Σ_s (segCount s N m / r) · min(w, r · pen_s)`
is the weight whose sum over the pattern the replay bounds above by `cost e` (for `r = 0`,
`phi = w`). By convexity (`convexity`, `posPart_sub_le_phi`), `phi ≥ max(w - microDed, 0)`
whenever the band-15 positions number at most `r` (paper: `min(W₊, j d) ≥ (j/k) min(W₊, k d)`);
this justifies `phi` as the upper-sieve weight, but is not needed for the aggregation, which
only uses the trivial `w ≤ phi + microDed` (`le_phi_add_microDed`).

All sums run over primes `p < N` with `N - p` rough and *not* a prime or a product of two
primes (as in `positivePartSum`):
* `patSum e N = Σ_{sortedLabels = e.b} phi e N (N-p)`;
* `microSum s N = Σ segCount s N (N-p)`;
* `restSum N = Σ_{sortedLabels ∉ posPats} max(signedWeight, 0)` — remainders whose label
  pattern is none of the 15,629 positive ones. By the certificate (`advance-replay.py`,
  `extended/mass.txt`: the other 16,415 of the 32,044 angular patterns have `raw_weight = 0`,
  i.e. `patternUnits ≤ 0`; re-checked in Python by `scripts/export_pos170.py`, *not*
  kernel-checked here), only the square-divisor exceptions (at most two distinct prime
  factors) contribute.

## Premises (`Pos170Premises`)

* `pattern_upper e` (each of the 15,629 `e ∈ posPats`): `patSum e N ≤ (cost e + errPat e.b) H_N`;
* `micro_upper s` (each of the 20 subintervals): `microSum s N ≤ (fee_s + errMic s) H_N`;
* `rest_upper`: `restSum N ≤ eRest · H_N`;
* `err_budget`: `Σ errPat + Σ pen_s · errMic s + eRest ≤ 18 · ePos`.

`Pos170Premises.positive_upper` then has exactly the type of
`SignedSievePremises.positive_upper`.
-/

open Real

namespace GoldbachBelowTwo

open SignedWeight Pos170

namespace Pos170

/-- Sorted band labels of the distinct prime factors of `m`. -/
noncomputable def sortedLabels (N m : ℕ) : List ℕ := (labels N m).insertionSort (· ≤ ·)

open Classical in
/-- Number of distinct prime factors `q` of `m` with `lo ≤ log q / log N < hi`. -/
noncomputable def segCount (s : ℚ × ℚ × ℚ × ℚ) (N m : ℕ) : ℕ :=
  (m.primeFactors.filter fun q => ((s.1 : ℚ) : ℝ) ≤ logRatio N q ∧ logRatio N q < ((s.2.1 : ℚ) : ℝ)).card

/-- The band-15 subinterval deduction of `m`. -/
noncomputable def microDed (N m : ℕ) : ℝ :=
  (segs.map fun s => ((s.2.2.1 : ℚ) : ℝ) * (segCount s N m : ℝ)).sum

/-- The weight bounded per pattern: `w - Σ_s (j_s / r) min(w, r pen_s)`. -/
noncomputable def phi (e : PosPat) (N m : ℕ) : ℝ :=
  ((e.w : ℚ) : ℝ) - (segs.map fun s =>
    ((segCount s N m : ℝ) / (e.r : ℝ)) * min ((e.w : ℚ) : ℝ) ((e.r : ℝ) * ((s.2.2.1 : ℚ) : ℝ))).sum

/-- Primes `p < N` whose remainder is not a prime or a product of two primes. -/
noncomputable def primesNT (N : ℕ) : Finset ℕ :=
  open Classical in (Finset.range N).filter (fun p => p.Prime ∧ ¬ TwoFactor (N - p))

open Classical in
noncomputable def patSum (e : PosPat) (N : ℕ) : ℝ :=
  ∑ p ∈ primesNT N, if IsRough N (N - p) ∧ sortedLabels N (N - p) = e.b then phi e N (N - p) else 0

open Classical in
noncomputable def microSum (s : ℚ × ℚ × ℚ × ℚ) (N : ℕ) : ℝ :=
  ∑ p ∈ primesNT N, if IsRough N (N - p) then (segCount s N (N - p) : ℝ) else 0

open Classical in
noncomputable def restSum (N : ℕ) : ℝ :=
  ∑ p ∈ primesNT N, if IsRough N (N - p) ∧ sortedLabels N (N - p) ∉ posPats.map PosPat.b
    then max (signedWeight N (N - p)) 0 else 0

/-! ## Convexity -/

/-- Paper §3.5: for `j` of `k > 0` marked positions in a subinterval with deduction `d ≥ 0`,
`min(W₊, j d) ≥ (j/k) min(W₊, k d)`. -/
theorem convexity (W d : ℝ) (j k : ℕ) (hjk : j ≤ k) (hk : 0 < k) (_hd : 0 ≤ d) :
    ((j : ℝ) / k) * min (max W 0) (k * d) ≤ min (max W 0) (j * d) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hq0 : 0 ≤ (j : ℝ) / k := by positivity
  have hq1 : (j : ℝ) / k ≤ 1 := (div_le_one hk').2 hjk'
  have hW : 0 ≤ max W 0 := le_max_right _ _
  apply le_min
  · calc ((j : ℝ) / k) * min (max W 0) (k * d) ≤ ((j : ℝ) / k) * max W 0 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hq0
      _ ≤ 1 * max W 0 := mul_le_mul_of_nonneg_right hq1 hW
      _ = max W 0 := one_mul _
  · calc ((j : ℝ) / k) * min (max W 0) (k * d) ≤ ((j : ℝ) / k) * (k * d) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hq0
      _ = j * d := by field_simp

theorem segs_pen_nonneg' : ∀ s ∈ segs, (0 : ℝ) ≤ ((s.2.2.1 : ℚ) : ℝ) := by
  intro s hs; exact_mod_cast segs_pen_nonneg s hs

theorem microDed_nonneg (N m : ℕ) : 0 ≤ microDed N m := by
  unfold microDed
  apply List.sum_nonneg
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
  exact mul_nonneg (segs_pen_nonneg' s hs) (Nat.cast_nonneg _)

/-- Each subinterval term of `phi` is at most the deduction it accounts for. -/
theorem term_le (w : ℝ) (r j : ℕ) (pen : ℝ) (hp : 0 ≤ pen) :
    ((j : ℝ) / r) * min w (r * pen) ≤ pen * j := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr; simp only [Nat.cast_zero, div_zero, zero_mul]; exact mul_nonneg hp (Nat.cast_nonneg _)
  · have hr' : (0 : ℝ) < r := by exact_mod_cast hr
    calc ((j : ℝ) / r) * min w (r * pen) ≤ ((j : ℝ) / r) * (r * pen) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = pen * j := by field_simp

/-- The pointwise inequality used in the aggregation: `w ≤ phi + microDed`. -/
theorem le_phi_add_microDed (e : PosPat) (N m : ℕ) :
    ((e.w : ℚ) : ℝ) ≤ phi e N m + microDed N m := by
  unfold phi microDed
  have := List.sum_le_sum (l := segs)
    (f := fun s => ((segCount s N m : ℝ) / (e.r : ℝ)) * min ((e.w : ℚ) : ℝ) ((e.r : ℝ) * ((s.2.2.1 : ℚ) : ℝ)))
    (g := fun s => ((s.2.2.1 : ℚ) : ℝ) * (segCount s N m : ℝ))
    (fun s hs => term_le _ _ _ _ (segs_pen_nonneg' s hs))
  linarith

/-- Convexity: if the marked band-15 positions number at most `r > 0`, then `phi` dominates
the positive part of the deducted weight, `max(w - microDed, 0) ≤ phi`. -/
theorem posPart_sub_le_phi (e : PosPat) (N m : ℕ) (hr : 0 < e.r) (hw : 0 ≤ ((e.w : ℚ) : ℝ))
    (hj : (segs.map fun s => (segCount s N m : ℝ)).sum ≤ e.r) :
    max (((e.w : ℚ) : ℝ) - microDed N m) 0 ≤ phi e N m := by
  have hr' : (0 : ℝ) < e.r := by exact_mod_cast hr
  set w : ℝ := ((e.w : ℚ) : ℝ)
  have h1 : (segs.map fun s => ((segCount s N m : ℝ) / (e.r : ℝ)) * min w ((e.r : ℝ) * ((s.2.2.1 : ℚ) : ℝ))).sum
      ≤ (segs.map fun s => (segCount s N m : ℝ) * (w / e.r)).sum := by
    apply List.sum_le_sum
    intro s _
    calc ((segCount s N m : ℝ) / (e.r : ℝ)) * min w ((e.r : ℝ) * ((s.2.2.1 : ℚ) : ℝ))
        ≤ ((segCount s N m : ℝ) / (e.r : ℝ)) * w :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = (segCount s N m : ℝ) * (w / e.r) := by ring
  have h2 : (segs.map fun s => (segCount s N m : ℝ) * (w / e.r)).sum
      = (segs.map fun s => (segCount s N m : ℝ)).sum * (w / e.r) := by
    rw [List.sum_map_mul_right]
  have h3 : (segs.map fun s => (segCount s N m : ℝ)).sum * (w / e.r) ≤ w := by
    calc (segs.map fun s => (segCount s N m : ℝ)).sum * (w / e.r) ≤ (e.r : ℝ) * (w / e.r) :=
          mul_le_mul_of_nonneg_right hj (by positivity)
      _ = w := by field_simp
  have h4 := le_phi_add_microDed e N m
  unfold phi at h4 ⊢
  apply max_le
  · linarith
  · linarith

/-! ## Sums over the pattern list -/

theorem sum_ite_eq_of_mem {L : List PosPat} (hL : (L.map PosPat.b).Nodup) (f : PosPat → ℝ)
    (k : List ℕ) (e₀ : PosPat) (he : e₀ ∈ L) (hk : e₀.b = k) :
    (L.map fun e => if e.b = k then f e else 0).sum = f e₀ := by
  induction L with
  | nil => simp at he
  | cons x L ih =>
    rw [List.map_cons, List.nodup_cons] at hL
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 he with rfl | he'
    · rw [ite_eq_left hk]
      have : (L.map fun e => if e.b = k then f e else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
        have : e.b ≠ k := by
          intro h; exact hL.1 (List.mem_map.2 ⟨e, he, by rw [h, hk]⟩)
        simp [this]
      rw [this, add_zero]
    · have hx : x.b ≠ k := by
        intro h; exact hL.1 (List.mem_map.2 ⟨e₀, he', by rw [hk, h]⟩)
      rw [ite_eq_right hx, zero_add, ih hL.2 he']

theorem sum_ite_eq_zero {L : List PosPat} (f : PosPat → ℝ) (k : List ℕ)
    (hk : ∀ e ∈ L, e.b ≠ k) : (L.map fun e => if e.b = k then f e else 0).sum = 0 := by
  apply List.sum_eq_zero
  intro y hy
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
  simp [hk e he]

theorem patternUnits_sort (l : List ℕ) :
    patternUnits l = patternUnits (l.insertionSort (· ≤ ·)) := by
  have hs : (l.insertionSort (· ≤ ·)).insertionSort (· ≤ ·) = l.insertionSort (· ≤ ·) :=
    List.Pairwise.insertionSort_eq (List.pairwise_insertionSort _ l)
  unfold patternUnits
  rw [hs]

open Classical in
/-- Pointwise bound for one prime `p`, with `m = N - p`. -/
theorem pointwise (N m : ℕ) :
    max (signedWeight N m) 0 ≤
      (posPats.map fun e => if IsRough N m ∧ sortedLabels N m = e.b then phi e N m else 0).sum
      + (segs.map fun s => ((s.2.2.1 : ℚ) : ℝ) * (if IsRough N m then (segCount s N m : ℝ) else 0)).sum
      + (if IsRough N m ∧ sortedLabels N m ∉ posPats.map PosPat.b then max (signedWeight N m) 0 else 0) := by
  by_cases hR : IsRough N m
  · have hD : (segs.map fun s => ((s.2.2.1 : ℚ) : ℝ) * (if IsRough N m then (segCount s N m : ℝ) else 0)).sum
        = microDed N m := by simp only [hR, ite_true]; rfl
    rw [hD]
    simp only [hR, true_and]
    by_cases hM : sortedLabels N m ∈ posPats.map PosPat.b
    · obtain ⟨e₀, he₀, hk⟩ := List.mem_map.1 hM
      have hsum : (posPats.map fun e => if sortedLabels N m = e.b then phi e N m else 0).sum
          = phi e₀ N m := by
        have := sum_ite_eq_of_mem posPats_b_nodup (fun e => phi e N m) (sortedLabels N m) e₀ he₀ hk
        rw [← this]
        apply congrArg List.sum
        apply List.map_congr_left
        intro e _
        by_cases h : e.b = sortedLabels N m
        · simp [h]
        · have h' : ¬ sortedLabels N m = e.b := fun h'' => h h''.symm
          simp [h, h']
      rw [hsum, ite_eq_right (not_not.2 hM), add_zero]
      obtain ⟨hU, hW, -⟩ := posPats_spec e₀ he₀
      have hsw : signedWeight N m = ((e₀.w : ℚ) : ℝ) := by
        unfold signedWeight
        rw [ite_eq_left hR, patternUnits_sort]
        change (patternUnits (sortedLabels N m) : ℝ) / _ = _
        rw [← hk, hU]
        unfold PosPat.w weightDen
        push_cast
        ring
      have hw0 : 0 ≤ ((e₀.w : ℚ) : ℝ) := by
        rw [← hsw]; unfold signedWeight; rw [ite_eq_left hR]
        apply div_nonneg _ (by norm_num [weightDen])
        rw [patternUnits_sort]
        change (0 : ℝ) ≤ (patternUnits (sortedLabels N m) : ℝ)
        rw [← hk, hU]; exact_mod_cast hW.le
      rw [hsw, max_eq_left hw0]
      exact le_phi_add_microDed e₀ N m
    · have hsum : (posPats.map fun e => if sortedLabels N m = e.b then phi e N m else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro y hy
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hy
        have : ¬ sortedLabels N m = e.b := fun h => hM (List.mem_map.2 ⟨e, he, h.symm⟩)
        simp [this]
      rw [hsum, ite_eq_left hM, zero_add]
      linarith [microDed_nonneg N m]
  · have h0 : signedWeight N m = 0 := by unfold signedWeight; rw [ite_eq_right hR]
    simp only [hR, false_and, ite_false, mul_zero, h0, max_self]
    simp

end Pos170

/-- Per-pattern premises for the positive part of the `1 + 1.70` certificate
(see the module docstring). -/
structure Pos170Premises where
  /-- total positive-part error per unit `H_N`, after division by 18 -/
  ePos : ℝ
  /-- error of each pattern bound (indexed by the pattern), per unit `H_N` -/
  errPat : List ℕ → ℝ
  /-- error of each subinterval count, per unit `H_N` -/
  errMic : ℚ × ℚ × ℚ × ℚ → ℝ
  /-- the square-divisor exceptions, per unit `H_N` -/
  eRest : ℝ
  err_budget : (posPats.map fun e => errPat e.b).sum
    + (segs.map fun s => ((s.2.2.1 : ℚ) : ℝ) * errMic s).sum + eRest ≤ 18 * ePos
  /-- §3.5: the joint upper estimate on each of the 15,629 positive angular patterns. -/
  pattern_upper : ∀ e ∈ posPats, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    Pos170.patSum e N ≤ ((e.cost : ℝ) + errPat e.b) * H N
  /-- §3.5: the number of prime factors in each of the twenty band-15 subintervals. -/
  micro_upper : ∀ s ∈ segs, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    Pos170.microSum s N ≤ (((s.2.2.2 : ℚ) : ℝ) + errMic s) * H N
  /-- §3.5 (finite error): remainders outside the 15,629 positive patterns (nonpositive
  patterns contribute `0`; what remains are the square-divisor exceptions). -/
  rest_upper : ∀ N : ℕ, Even N → E 7 14000 ≤ N → Pos170.restSum N ≤ eRest * H N

namespace Pos170Premises

open Pos170

theorem two_le_E7 : 2 ≤ E 7 14000 := by
  have h : ∀ j t, 10 ≤ E (j + 2) t := by
    intro j t
    rw [E.eq_2 t (j + 1)]
    have h6 : 1 ≤ E (j + 1) t := by
      rw [E.eq_2 t j]; exact Nat.one_le_pow _ _ (by norm_num)
    exact Nat.le_self_pow (by omega) 10
  exact le_trans (by norm_num) (h 5 14000)

theorem cost_cast : (posPats.map fun e => ((e.cost : ℚ) : ℝ)).sum = Cert.positiveCost := by
  rw [← positiveCostQ_cast, ← posPats_cost, Rat.cast_list_sum, List.map_map]
  rfl

theorem charge_cast :
    (segs.map fun s => ((s.2.2.1 : ℚ) : ℝ) * ((s.2.2.2 : ℚ) : ℝ)).sum = Cert.microCharge := by
  rw [← microChargeQ_cast, ← segs_charge, Rat.cast_list_sum, List.map_map]
  congr 1

theorem list_sum_add_mul {α : Type*} (L : List α) (c e : α → ℝ) (H : ℝ) :
    (L.map fun r => (c r + e r) * H).sum = ((L.map c).sum + (L.map e).sum) * H := by
  induction L with
  | nil => simp
  | cons r L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem list_sum_pen_add_mul (L : List (ℚ × ℚ × ℚ × ℚ)) (c e : ℚ × ℚ × ℚ × ℚ → ℝ) (H : ℝ) :
    (L.map fun s => ((s.2.2.1 : ℚ) : ℝ) * ((c s + e s) * H)).sum
      = ((L.map fun s => ((s.2.2.1 : ℚ) : ℝ) * c s).sum
          + (L.map fun s => ((s.2.2.1 : ℚ) : ℝ) * e s).sum) * H := by
  induction L with
  | nil => simp
  | cons r L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- The coarse premise `SignedSievePremises.positive_upper`, proved from the per-pattern,
per-subinterval and exception premises. -/
theorem positive_upper (P : Pos170Premises) : ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    positivePartSum N (SignedWeight.signedWeight N)
      ≤ (Cert.positiveCost + Cert.microCharge + 18 * P.ePos) * H N := by
  classical
  intro N hN hN0
  have hH : 0 ≤ H N := (H_pos (le_trans two_le_E7 hN0)).le
  -- pointwise, then sum over `p`
  have hpt : positivePartSum N (SignedWeight.signedWeight N)
      ≤ (posPats.map fun e => patSum e N).sum
        + (segs.map fun s => ((s.2.2.1 : ℚ) : ℝ) * microSum s N).sum + restSum N := by
    unfold positivePartSum patSum microSum restSum
    have hset : (Finset.range N).filter (fun p => p.Prime ∧ ¬ TwoFactor (N - p)) = primesNT N := by
      unfold primesNT; congr
    rw [hset]
    calc ∑ p ∈ primesNT N, max (signedWeight N (N - p)) 0
        ≤ ∑ p ∈ primesNT N,
            ((posPats.map fun e => if IsRough N (N - p) ∧ sortedLabels N (N - p) = e.b
                then phi e N (N - p) else 0).sum
            + (segs.map fun s => ((s.2.2.1 : ℚ) : ℝ) *
                (if IsRough N (N - p) then (segCount s N (N - p) : ℝ) else 0)).sum
            + (if IsRough N (N - p) ∧ sortedLabels N (N - p) ∉ posPats.map PosPat.b
                then max (signedWeight N (N - p)) 0 else 0)) :=
          Finset.sum_le_sum (fun p _ => pointwise N (N - p))
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            Rows170Premises.finset_sum_list_sum, Rows170Premises.finset_sum_list_sum]
          congr 2
          apply congrArg List.sum
          apply List.map_congr_left
          intro s _
          rw [Finset.mul_sum]
  have hpat : (posPats.map fun e => patSum e N).sum
      ≤ (posPats.map fun e => ((e.cost : ℝ) + P.errPat e.b) * H N).sum :=
    List.sum_le_sum (fun e he => P.pattern_upper e he N hN hN0)
  have hmic : (segs.map fun s => ((s.2.2.1 : ℚ) : ℝ) * microSum s N).sum
      ≤ (segs.map fun s => ((s.2.2.1 : ℚ) : ℝ) * ((((s.2.2.2 : ℚ) : ℝ) + P.errMic s) * H N)).sum :=
    List.sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left (P.micro_upper s hs N hN hN0)
      (segs_pen_nonneg' s hs))
  have hrest := P.rest_upper N hN hN0
  rw [list_sum_add_mul, cost_cast] at hpat
  rw [list_sum_pen_add_mul, charge_cast] at hmic
  have hb := mul_le_mul_of_nonneg_right P.err_budget hH
  clear hN0 hN
  nlinarith

/-- Assemble `SignedSievePremises` from the per-row and per-pattern premises. -/
def toSignedSievePremises (R : Rows170Premises) (P : Pos170Premises) (eBad : ℝ)
    (eRow_le : R.eRow ≤ eRowBudget) (ePosBad_le : P.ePos + eBad ≤ ePosBadBudget)
    (excluded_upper : ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      (B b170 N : ℝ) ≤ (Cert.badPrice * Real.log (500000 / 349999) + eBad) * H N) :
    SignedSievePremises :=
  R.toSignedSievePremises P.ePos eBad eRow_le ePosBad_le P.positive_upper excluded_upper

end Pos170Premises

end GoldbachBelowTwo
