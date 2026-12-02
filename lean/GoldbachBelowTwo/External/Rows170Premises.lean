import GoldbachBelowTwo.Certificates.Rows170
import GoldbachBelowTwo.External.Premises

/-!
# Row-by-row premises for the signed sieve of `1 + 1.70` (paper §2.6, §3)

`SignedSievePremises.rows_lower` is one coarse inequality for the whole weighted sum. Here it
is split into one analytic lower bound per row of the certificate, plus the roughness count;
the aggregation `18·rough + Σ amp_i · price_i = Cert.rowsLower` and the decomposition of the
signed weight into its rows are *proved*.

## What a row counts

For a label pattern `l` (the band labels of the distinct prime factors of a rough remainder,
`SignedWeight.labels`), sorted to `s`, with `tagged = labels of s below 16`,
`rowValueAt key l` is
* the number of unordered sets of `1..4` positions of `tagged` whose labels (sorted) are `key`
  (rows `[i]`, `[i,j]`, `[i,j,k]`, `[i,j,k,l]`);
* plus the number of unordered pairs of positions of `tagged` whose coarse keys
  `100 + par t` are `key` (rows `[100+c, 100+d]`);
* plus the number of positions with label in `[16,24)` equal to the single entry of `key`
  (rows `[j]`, `16 ≤ j < 24`; none in this certificate);
* minus `1` if `key = [2001]` and label `0` occurs (the roughness-difference row: on the
  rough set it is `-1_{0 occurs}`, entering with its positive coefficient).

The rows with other shapes get value `0` from the families they do not belong to, so for
each row of the certificate this is exactly its count. `patternUnits_eq` proves
`patternUnits l = 18·10^7 + Σ_rows (sign·units) · rowValueAt key l`, so
`signedWeight N m = 18 + Σ_rows amp · sign · rowValueAt key (labels N m)` on rough `m`.

`rowSum key N = Σ_{p<N prime, N-p rough} rowValueAt key (labels N (N-p))` and
`roughCount N = #{p<N prime : N-p rough}`.

## The premises

* `rough_lower` : `roughCount N ≥ (roughPrice - eRough) · H_N`;
* `row_lower r` (one for each of the 190 rows `r ∈ Rows170.rows`, Table-1 prices included):
  `sign_r · rowSum key_r N ≥ (price_r - err key_r) · H_N` — for `sign = +1` a lower bound,
  for `sign = -1` an upper bound `rowSum ≤ (|price| + err) H_N` for the row count;
* `err_budget` : `18·eRough + Σ amp_r · err_r ≤ 18 · eRow`.

`Rows170Premises.rows_lower` then has exactly the type of `SignedSievePremises.rows_lower`.
-/

open Real

namespace GoldbachBelowTwo

namespace SignedWeight

/-- Value of the row with key `key` on the label pattern `l` (see the module docstring). -/
def rowValueAt (key : List ℕ) (l : List ℕ) : ℤ :=
  let s := l.insertionSort (· ≤ ·)
  let tagged := s.filter (fun x => decide (x < 16))
  ([1, 2, 3, 4].map fun t => ((tagged.sublistsLen t).count key : ℤ)).sum
    + (((tagged.map coarseKey).sublistsLen 2).count key : ℤ)
    + (((s.filter (fun j => decide (16 ≤ j ∧ j < 24))).map fun j => [j]).count key : ℤ)
    + (if 0 ∈ s ∧ key = [2001] then -1 else 0)

theorem filter_sum_eq {α : Type*} [DecidableEq α] (rows : List (α × ℤ)) (key : α) :
    ((rows.filter (fun r => decide (r.1 = key))).map Prod.snd).sum
      = (rows.map fun r => r.2 * if key = r.1 then 1 else 0).sum := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    by_cases h : r.1 = key
    · simp [h, ih]
    · have h' : ¬ key = r.1 := fun e => h e.symm
      simp [h, h', ih]

theorem coeff_eq_sum (key : List ℕ) :
    coeff key = (signedRows.map fun r => r.2 * if key = r.1 then 1 else 0).sum :=
  filter_sum_eq signedRows key

theorem sum_map_coeff (L : List (List ℕ)) :
    (L.map coeff).sum = (signedRows.map fun r => r.2 * (L.count r.1 : ℤ)).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, List.sum_cons, ih, coeff_eq_sum, ← List.sum_map_add]
    congr 1
    apply List.map_congr_left
    intro r _
    rw [List.count_cons]
    by_cases h : x = r.1
    · subst h; simp; ring
    · have : (x == r.1) = false := by simpa using h
      simp [h, this]

theorem sum_map_rows_add (f g : List ℕ × ℤ → ℤ) :
    (signedRows.map fun r => r.2 * (f r + g r)).sum
      = (signedRows.map fun r => r.2 * f r).sum + (signedRows.map fun r => r.2 * g r).sum := by
  rw [← List.sum_map_add]; congr 1; apply List.map_congr_left; intro r _; ring

/-- The signed weight is `18` plus the signed rows, each counted by `rowValueAt`. -/
theorem patternUnits_eq (l : List ℕ) :
    patternUnits l = 18 * (weightDen : ℤ) + (signedRows.map fun r => r.2 * rowValueAt r.1 l).sum := by
  unfold patternUnits rowValueAt
  simp only [sum_map_rows_add]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, sum_map_coeff]
  simp only [mul_add, List.sum_map_add]
  have h2001 : (signedRows.map fun r => r.2 *
      (if 0 ∈ l.insertionSort (· ≤ ·) ∧ r.1 = [2001] then (-1 : ℤ) else 0)).sum
      = -(if 0 ∈ l.insertionSort (· ≤ ·) then coeff [2001] else 0) := by
    by_cases h0 : 0 ∈ l.insertionSort (· ≤ ·)
    · simp only [h0, true_and, ite_true, coeff_eq_sum]
      rw [eq_neg_iff_add_eq_zero, ← List.sum_map_add]
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
      by_cases h : r.1 = [2001]
      · simp [h]
      · have h' : ¬ [2001] = r.1 := fun e => h e.symm
        simp [h, h']
    · simp [h0]
  have hsub : ∀ (L : List (List ℕ)),
      ((L.map fun j => j).map coeff).sum = (L.map coeff).sum := by intro L; simp
  have hupper : ∀ (L : List ℕ), (L.map fun j => coeff [j]).sum = ((L.map fun j => [j]).map coeff).sum := by
    intro L; simp [List.map_map, Function.comp_def]
  rw [h2001, hupper, sum_map_coeff]
  ring

end SignedWeight

open SignedWeight Rows170

open Classical in
/-- `#{p < N prime : N - p rough}`. -/
noncomputable def roughCount (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range N).filter Nat.Prime, if IsRough N (N - p) then (1 : ℝ) else 0

open Classical in
/-- The row count `Σ_{p<N prime, N-p rough} rowValueAt key (labels N (N-p))`. -/
noncomputable def rowSum (key : List ℕ) (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.range N).filter Nat.Prime,
    if IsRough N (N - p) then (rowValueAt key (labels N (N - p)) : ℝ) else 0

/-- Per-row premises for the 190 rows of the `1 + 1.70` certificate (see module docstring). -/
structure Rows170Premises where
  /-- total row error per unit `H_N`, after division by 18 (as in `SignedSievePremises`) -/
  eRow : ℝ
  /-- error of the roughness count, per unit `H_N` -/
  eRough : ℝ
  /-- error of each row (indexed by its key), per unit `H_N` -/
  err : List ℕ → ℝ
  err_budget : 18 * eRough + (Rows170.rows.map fun r => (r.amp : ℝ) * err r.1).sum ≤ 18 * eRow
  /-- §3: lower bound for the rough remainders (start weight 18). -/
  rough_lower : ∀ N : ℕ, Even N → E 7 14000 ≤ N → ((roughPrice : ℝ) - eRough) * H N ≤ roughCount N
  /-- §2.6, Table 1, §3: one analytic bound per row `r` (price after the Table-1 replacement). -/
  row_lower : ∀ r ∈ Rows170.rows, ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    ((r.price : ℝ) - err r.1) * H N ≤ (r.sign : ℝ) * rowSum r.1 N

namespace Rows170Premises

private theorem two_le_E7 : 2 ≤ E 7 14000 := by
  have h : ∀ j t, 10 ≤ E (j + 2) t := by
    intro j t
    rw [E.eq_2 t (j + 1)]
    have h6 : 1 ≤ E (j + 1) t := by
      rw [E.eq_2 t j]; exact Nat.one_le_pow _ _ (by norm_num)
    exact Nat.le_self_pow (by omega) 10
  exact le_trans (by norm_num) (h 5 14000)

theorem finset_sum_list_sum {ι α : Type*} (s : Finset ι) (L : List α) (f : α → ι → ℝ) :
    ∑ p ∈ s, (L.map fun r => f r p).sum = (L.map fun r => ∑ p ∈ s, f r p).sum := by
  induction L with
  | nil => simp
  | cons r L ih => simp [Finset.sum_add_distrib, ih]

open Classical in
/-- Pointwise decomposition of the signed weight into its rows. -/
theorem signedWeight_eq (N m : ℕ) :
    signedWeight N m = 18 * (if IsRough N m then (1 : ℝ) else 0)
      + (Rows170.rows.map fun r => (r.amp : ℝ) * ((r.sign : ℝ) *
          (if IsRough N m then (rowValueAt r.1 (labels N m) : ℝ) else 0))).sum := by
  classical
  unfold signedWeight
  split_ifs with h
  · rw [patternUnits_eq, ← rows_coeffs, List.map_map]
    have hd : (0 : ℝ) < (weightDen : ℝ) := by norm_num [weightDen]
    rw [div_eq_iff hd.ne', add_mul, mul_one, ← List.sum_map_mul_right]
    push_cast [Int.cast_list_sum, List.map_map]
    rw [add_right_inj]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply, Row.amp, Row.sign, Row.units]
    push_cast
    field_simp
  · simp

/-- The weighted sum over primes, split into the roughness count and the 190 row sums. -/
theorem primeSum_eq (N : ℕ) :
    primeSum N (signedWeight N) = 18 * roughCount N
      + (Rows170.rows.map fun r => (r.amp : ℝ) * ((r.sign : ℝ) * rowSum r.1 N)).sum := by
  classical
  unfold primeSum roughCount rowSum
  simp only [signedWeight_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [finset_sum_list_sum, add_right_inj]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  rw [Finset.mul_sum, Finset.mul_sum]

theorem list_sum_sub_mul {α : Type*} (L : List α) (a p e : α → ℝ) (H : ℝ) :
    (L.map fun r => a r * ((p r - e r) * H)).sum
      = ((L.map fun r => a r * p r).sum - (L.map fun r => a r * e r).sum) * H := by
  induction L with
  | nil => simp
  | cons r L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- `Cert.rowsLower` is the Lean combination of the row prices. -/
theorem rowsLower_eq :
    Cert.rowsLower = 18 * (roughPrice : ℝ) + (Rows170.rows.map fun r => (r.amp : ℝ) * (r.price : ℝ)).sum := by
  rw [← total_rows_cast]
  unfold total
  rw [Rat.cast_add, Rat.cast_mul, Rat.cast_list_sum, List.map_map, Rat.cast_ofNat]
  congr 2

/-- The coarse premise `SignedSievePremises.rows_lower`, proved from the per-row premises. -/
theorem rows_lower (P : Rows170Premises) : ∀ N : ℕ, Even N → E 7 14000 ≤ N →
    (Cert.rowsLower - 18 * P.eRow) * H N ≤ primeSum N (SignedWeight.signedWeight N) := by
  intro N hN hN0
  have hH : 0 ≤ H N := (H_pos (le_trans two_le_E7 hN0)).le
  have hrough := P.rough_lower N hN hN0
  have hrows : (Rows170.rows.map fun r => (r.amp : ℝ) * (((r.price : ℝ) - P.err r.1) * H N)).sum
      ≤ (Rows170.rows.map fun r => (r.amp : ℝ) * ((r.sign : ℝ) * rowSum r.1 N)).sum := by
    apply List.sum_le_sum
    intro r hr
    have ha : (0 : ℝ) ≤ (r.amp : ℝ) := by
      have := rows_units_pos r hr
      unfold Row.amp; positivity
    exact mul_le_mul_of_nonneg_left (P.row_lower r hr N hN hN0) ha
  rw [list_sum_sub_mul] at hrows
  rw [primeSum_eq, rowsLower_eq]
  have hb := mul_le_mul_of_nonneg_right P.err_budget hH
  clear hN0 hN
  linarith

/-- Assemble `SignedSievePremises` from the per-row premises and the remaining fields. -/
def toSignedSievePremises (P : Rows170Premises) (ePos eBad : ℝ)
    (eRow_le : P.eRow ≤ eRowBudget) (ePosBad_le : ePos + eBad ≤ ePosBadBudget)
    (positive_upper : ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      positivePartSum N (SignedWeight.signedWeight N) ≤ (Cert.positiveCost + Cert.microCharge + 18 * ePos) * H N)
    (excluded_upper : ∀ N : ℕ, Even N → E 7 14000 ≤ N →
      (B b170 N : ℝ) ≤ (Cert.badPrice * Real.log (500000 / 349999) + eBad) * H N) :
    SignedSievePremises where
  eRow := P.eRow
  ePos := ePos
  eBad := eBad
  eRow_le := eRow_le
  ePosBad_le := ePosBad_le
  rows_lower := P.rows_lower
  positive_upper := positive_upper
  excluded_upper := excluded_upper

end Rows170Premises

end GoldbachBelowTwo
