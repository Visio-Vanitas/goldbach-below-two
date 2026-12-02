import GoldbachBelowTwo.External.Rows170Premises

/-!
# The value of a marked row on a label pattern

For a *marked* key (`1..4` sorted labels, all `< 16`), `rowValueAt key l` is the number of
sub-multisets of size `|key|` of the labels `< 16` of `l` equal to `key`:

`rowValueAt key l = count key (powersetCard |key| (filter (· < 16) l))`.

This is the combinatorial step turning a row sum into a sum over marked prime sets
(the `decomp` field of `SieveDecomp`): with `l = labels N m` the sub-multisets are the images
of the sets of distinct prime factors of `m` (`Multiset.powersetCard_map`).
-/

namespace GoldbachBelowTwo.Lower170

open GoldbachBelowTwo SignedWeight

/-- A marked key: `1..4` sorted labels, all `< 16`. -/
def MarkedKey (key : List ℕ) : Prop :=
  key.Pairwise (· ≤ ·) ∧ 1 ≤ key.length ∧ key.length ≤ 4 ∧ ∀ x ∈ key, x < 16

theorem count_sublistsLen_sorted {l key : List ℕ} (hl : l.Pairwise (· ≤ ·))
    (hk : key.Pairwise (· ≤ ·)) (t : ℕ) :
    (l.sublistsLen t).count key
      = Multiset.count (key : Multiset ℕ) (Multiset.powersetCard t (l : Multiset ℕ)) := by
  rw [Multiset.powersetCard_coe, Multiset.coe_count, List.count_eq_countP, List.count_eq_countP,
    List.countP_map]
  apply List.countP_congr
  intro u hu
  have hus : u.Pairwise (· ≤ ·) := hl.sublist (List.mem_sublistsLen.1 hu).1
  simp only [beq_iff_eq, Function.comp_apply, Multiset.coe_eq_coe]
  constructor
  · rintro rfl; exact List.Perm.refl _
  · intro h; exact List.Perm.eq_of_pairwise' hus hk h

theorem rowValueAt_marked {key : List ℕ} (hk : MarkedKey key) (l : List ℕ) :
    rowValueAt key l = (Multiset.count (key : Multiset ℕ)
      (Multiset.powersetCard key.length ((l : Multiset ℕ).filter (· < 16))) : ℤ) := by
  obtain ⟨hks, h1, h4, h16⟩ := hk
  have hss : (l.insertionSort (· ≤ ·)).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hperm : List.Perm (l.insertionSort (· ≤ ·)) l := List.perm_insertionSort _ _
  unfold rowValueAt
  dsimp only
  generalize l.insertionSort (· ≤ ·) = s at hss hperm
  have hts : (s.filter (fun x => decide (x < 16))).Pairwise (· ≤ ·) := hss.filter _
  have htag : ((s.filter (fun x => decide (x < 16)) : List ℕ) : Multiset ℕ)
      = (l : Multiset ℕ).filter (· < 16) := by
    rw [← Multiset.filter_coe]
    exact Multiset.coe_eq_coe.2 (hperm.filter _)
  have hz : ∀ t, t ≠ key.length →
      (((s.filter (fun x => decide (x < 16))).sublistsLen t).count key : ℤ) = 0 := by
    intro t ht
    rw [Nat.cast_eq_zero, List.count_eq_zero]
    intro hm
    exact ht (List.mem_sublistsLen.1 hm).2.symm
  have hsum : ([1, 2, 3, 4].map fun t =>
      (((s.filter (fun x => decide (x < 16))).sublistsLen t).count key : ℤ)).sum
      = (((s.filter (fun x => decide (x < 16))).sublistsLen key.length).count key : ℤ) := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rcases (by omega : key.length = 1 ∨ key.length = 2 ∨ key.length = 3 ∨ key.length = 4)
      with h | h | h | h
    · rw [hz 2 (by omega), hz 3 (by omega), hz 4 (by omega), h]; ring
    · rw [hz 1 (by omega), hz 3 (by omega), hz 4 (by omega), h]; ring
    · rw [hz 1 (by omega), hz 2 (by omega), hz 4 (by omega), h]; ring
    · rw [hz 1 (by omega), hz 2 (by omega), hz 3 (by omega), h]; ring
  have hc : (((s.filter (fun x => decide (x < 16))).map coarseKey).sublistsLen 2).count key = 0 := by
    rw [List.count_eq_zero]
    intro hm
    have hsub := (List.mem_sublistsLen.1 hm).1
    obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos (by omega : 0 < key.length)
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (hsub.subset hx)
    have := h16 _ hx
    unfold coarseKey at this
    omega
  have hu : ((s.filter (fun j => decide (16 ≤ j ∧ j < 24))).map fun j => [j]).count key = 0 := by
    rw [List.count_eq_zero]
    intro hm
    obtain ⟨j, hj, hjk⟩ := List.mem_map.1 hm
    have hj16 := (List.mem_filter.1 hj).2
    simp only [decide_eq_true_eq] at hj16
    have := h16 j (by rw [← hjk]; simp)
    omega
  have h2 : ¬ key = [2001] := fun h => by
    have := h16 2001 (by simp [h])
    omega
  rw [hsum, hc, hu, if_neg (fun h => h2 h.2), count_sublistsLen_sorted hts hks, htag]
  simp

end GoldbachBelowTwo.Lower170
