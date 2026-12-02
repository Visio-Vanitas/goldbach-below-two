import Mathlib

/-!
# T10 (CRT multiplicativity of the root count `ρ`)

`rhoTwoForm N D d = #{r ∈ ZMod d : r (N − D r) = 0}`; for coprime `m, n`,
`ρ(mn) = ρ(m) ρ(n)` (Chinese remainder theorem).
-/

namespace GoldbachBelowTwo.Distribution.WP57.T10

open Finset

/-- The two-form root count modulo `d`. -/
def rhoTwoForm (N D d : ℕ) [NeZero d] : ℕ :=
  (univ.filter (fun r : ZMod d => r * ((N : ZMod d) - (D : ZMod d) * r) = 0)).card

theorem rhoTwoForm_mul (N D m n : ℕ) [NeZero m] [NeZero n] (h : m.Coprime n) :
    haveI : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
    rhoTwoForm N D (m * n) = rhoTwoForm N D m * rhoTwoForm N D n := by
  haveI : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  unfold rhoTwoForm
  rw [← card_product]
  let e := ZMod.chineseRemainder h
  apply card_equiv e.toEquiv
  intro r
  simp only [mem_filter, mem_univ, true_and, mem_product, RingEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe]
  have key : e (r * ((N : ZMod (m * n)) - (D : ZMod (m * n)) * r)) =
      ((e r).1 * ((N : ZMod m) - (D : ZMod m) * (e r).1),
        (e r).2 * ((N : ZMod n) - (D : ZMod n) * (e r).2)) := by
    rw [map_mul, map_sub, map_mul, map_natCast, map_natCast]
    rfl
  constructor
  · intro hr
    have := key.symm.trans (by rw [hr, map_zero])
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · rintro ⟨h1, h2⟩
    apply e.injective
    rw [key, map_zero, h1, h2]
    rfl

/-- `ρ(1) = 1`. -/
theorem rhoTwoForm_one (N D : ℕ) : rhoTwoForm N D 1 = 1 := by
  unfold rhoTwoForm
  rw [card_eq_one]
  refine ⟨0, ?_⟩
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩

/-- Prime level: `ρ(p) = 1` if `p ∣ N`, `2` otherwise, for `p ∤ D`. -/
theorem rhoTwoForm_prime (N D p : ℕ) (hp : p.Prime) (hD : ¬ p ∣ D) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    rhoTwoForm N D p = if p ∣ N then 1 else 2 := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hD' : (D : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hroots : (univ.filter (fun r : ZMod p => r * ((N : ZMod p) - (D : ZMod p) * r) = 0)) =
      {0, (N : ZMod p) * (D : ZMod p)⁻¹} := by
    ext r
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, mul_eq_zero,
      sub_eq_zero]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · right; rw [h, mul_comm (D : ZMod p) r, mul_assoc, mul_inv_cancel₀ hD', mul_one]
    · rintro (h | h)
      · exact Or.inl h
      · right; rw [h, mul_comm (N : ZMod p), ← mul_assoc, mul_inv_cancel₀ hD', one_mul]
  unfold rhoTwoForm
  rw [hroots]
  by_cases hN : p ∣ N
  · have : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hN
    simp [this, hN]
  · have hN' : (N : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
    have : (0 : ZMod p) ≠ (N : ZMod p) * (D : ZMod p)⁻¹ :=
      (mul_ne_zero hN' (inv_ne_zero hD')).symm
    rw [card_insert_of_notMem (by simpa using this), card_singleton]
    simp [hN]

/-- `ρ(p) ≤ 2` at primes `p ∤ D`. -/
theorem rhoTwoForm_prime_le_two (N D p : ℕ) (hp : p.Prime) (hD : ¬ p ∣ D) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    rhoTwoForm N D p ≤ 2 := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rw [rhoTwoForm_prime N D p hp hD]; split_ifs <;> norm_num

end GoldbachBelowTwo.Distribution.WP57.T10
