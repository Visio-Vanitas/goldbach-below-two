import GoldbachBelowTwo.Distribution.WP57.T10.ResidueCount
import GoldbachBelowTwo.Distribution.WP57.T10.RhoMult

/-!
# T10 (remainder `|R_d| ≤ ρ(d)`)

`|#{m < b : d ∣ m(N − D m) in ZMod d} − b ρ(d)/d| ≤ ρ(d)`.
-/

namespace GoldbachBelowTwo.Distribution.WP57.T10

open Finset

/-- `ρ(d)` as a count of residues in `[0, d)`. -/
theorem rhoTwoForm_eq_range (N D d : ℕ) [NeZero d] :
    rhoTwoForm N D d = ((range d).filter
      (fun r : ℕ => (r : ZMod d) * ((N : ZMod d) - (D : ZMod d) * (r : ZMod d)) = 0)).card := by
  unfold rhoTwoForm
  symm
  apply card_bij (fun (r : ℕ) _ => (r : ZMod d))
  · intro r hr; simpa using (mem_filter.1 hr).2
  · intro a ha b hb hab
    have ha' := mem_range.1 (mem_filter.1 ha).1
    have hb' := mem_range.1 (mem_filter.1 hb).1
    have := congrArg ZMod.val hab
    rwa [ZMod.val_cast_of_lt ha', ZMod.val_cast_of_lt hb'] at this
  · intro x hx
    refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
    simp only [mem_filter, mem_range, ZMod.natCast_zmod_val]
    exact ⟨ZMod.val_lt x, (mem_filter.1 hx).2⟩

/-- **`|R_d| ≤ ρ(d)`.** -/
theorem remainder_le_rho (N D d b : ℕ) [NeZero d] :
    |((range b).filter
        (fun m : ℕ => (m : ZMod d) * ((N : ZMod d) - (D : ZMod d) * (m : ZMod d)) = 0)).card -
      (b : ℝ) * rhoTwoForm N D d / d| ≤ rhoTwoForm N D d := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  set S := (range d).filter
      (fun r : ℕ => (r : ZMod d) * ((N : ZMod d) - (D : ZMod d) * (r : ZMod d)) = 0) with hSdef
  have hfilt : (range b).filter
        (fun m : ℕ => (m : ZMod d) * ((N : ZMod d) - (D : ZMod d) * (m : ZMod d)) = 0) =
      (range b).filter (fun x => x % d ∈ S) := by
    apply filter_congr
    intro x _
    rw [hSdef, mem_filter, mem_range, ← ZMod.natCast_mod x d]
    exact ⟨fun h => ⟨Nat.mod_lt _ hd, h⟩, fun h => h.2⟩
  rw [hfilt, rhoTwoForm_eq_range]
  exact count_residueSet_err b d hd S (fun v hv => mem_range.1 (mem_filter.1 hv).1)

end GoldbachBelowTwo.Distribution.WP57.T10
