import GoldbachBelowTwo.Lower170.RowValueMarked

/-!
# Marked rows count sets of distinct prime factors

For a marked key and any `m`, `rowValueAt key (labels N m)` is the number of sets `S` of
`|key|` distinct prime factors of `m` (with labels `< 16`) whose multiset of band labels is
`key`. Summed over `p` this turns `rowSum key N` into a sum over marked prime sets of counts
of `p` with `∏ S ∣ N - p` (the `decomp` field of `SieveDecomp`).
-/

namespace GoldbachBelowTwo.Lower170

open GoldbachBelowTwo SignedWeight

theorem rowValueAt_labels {key : List ℕ} (hk : MarkedKey key) (N m : ℕ) :
    rowValueAt key (labels N m) = (Multiset.card (Multiset.filter
      (fun S => (key : Multiset ℕ) = S.map (bandLabel N))
      (Multiset.powersetCard key.length
        (m.primeFactors.val.filter (fun p => bandLabel N p < 16)))) : ℤ) := by
  rw [rowValueAt_marked hk]
  unfold labels
  rw [← Multiset.map_coe, Multiset.filter_map, Multiset.powersetCard_map, Multiset.count_map]
  rfl

end GoldbachBelowTwo.Lower170
