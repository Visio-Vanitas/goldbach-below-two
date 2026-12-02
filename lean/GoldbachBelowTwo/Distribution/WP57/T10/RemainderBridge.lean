import GoldbachBelowTwo.Distribution.WP57.T10.SieveBridge
import GoldbachBelowTwo.Distribution.WP57.T10.RemainderRho
import GoldbachBelowTwo.Distribution.WP57.T10.RemainderRhoSum
import GoldbachBelowTwo.Distribution.WP57.T10.RootCount

/-!
# T10 (remainder of the two-form sequence: `|R_L| ≤ ρ(L) + 1`)
-/

namespace GoldbachBelowTwo.Distribution.WP57.T10

open Finset GoldbachBelowTwo GoldbachBelowTwo.Sieve

theorem rhoTot_eq (N D d : ℕ) [NeZero d] : rhoTot N D d = rhoTwoForm N D d := by
  unfold rhoTot; rw [dif_neg (NeZero.ne d)]

/-- `ρ(d) ≤ d`. -/
theorem rhoTwoForm_le (N D d : ℕ) [NeZero d] : rhoTwoForm N D d ≤ d := by
  unfold rhoTwoForm
  exact (card_filter_le _ _).trans (by simp [ZMod.card])

/-- Multiplicativity over products of distinct primes, for the total `ρ`. -/
theorem rhoTot_prod (N D : ℕ) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    rhoTot N D (∏ p ∈ s, p) = ∏ p ∈ s, rhoTot N D p := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    haveI : NeZero 1 := ⟨one_ne_zero⟩
    rw [rhoTot_eq, rhoTwoForm_one]
  | insert a s ha ih =>
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (mem_insert_of_mem hp)
    have hA := hs a (mem_insert_self a s)
    haveI : NeZero a := ⟨hA.ne_zero⟩
    haveI : NeZero (∏ p ∈ s, p) := ⟨prod_primes_ne_zero s hs'⟩
    haveI : NeZero (a * ∏ p ∈ s, p) := ⟨Nat.mul_ne_zero hA.ne_zero (prod_primes_ne_zero s hs')⟩
    have hcop : a.Coprime (∏ p ∈ s, p) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hA (hs' q hq)).2 (fun h => ha (h ▸ hq))
    rw [prod_insert ha, prod_insert ha, ← ih hs', rhoTot_eq, rhoTot_eq, rhoTot_eq,
      rhoTwoForm_mul N D a _ hcop]

/-- Remainder bound for the two-form sequence, at `L = ∏ S` with `S` a set of primes:
`|sieveRem I a (gProd g) L| ≤ ρ(L) + 1` for `g p = ρ(p)/p`. -/
theorem twoForm_sieveRem_le (N D₁ : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    |sieveRem (twoFormI N D₁) (twoFormA N D₁)
        (gProd (fun p => (rhoTot N D₁ p : ℝ) / p)) (∏ p ∈ S, p)| ≤
      (rhoTot N D₁ (∏ p ∈ S, p) : ℝ) + 1 := by
  set L := ∏ p ∈ S, p with hLdef
  have hL0 : L ≠ 0 := prod_primes_ne_zero S hS
  haveI : NeZero L := ⟨hL0⟩
  set X := N / D₁ with hX
  have hg : gProd (fun p => (rhoTot N D₁ p : ℝ) / p) L = (rhoTot N D₁ L : ℝ) / L := by
    unfold gProd
    rw [hLdef, Nat.primeFactors_prod hS, prod_div_distrib, rhoTot_prod N D₁ S hS]
    push_cast; rfl
  unfold sieveRem
  rw [twoForm_sieveDivMass, twoForm_sieveMass, hg, rhoTot_eq]
  -- count over `[1, X]` vs `range (X+1)`
  have hroot : ∀ m ∈ twoFormM N D₁,
      (L ∣ twoFormF N D₁ m ↔
        ((m : ZMod L) * ((N : ZMod L) - (D₁ : ZMod L) * (m : ZMod L)) = 0)) := by
    intro m hm
    have hmX : m ≤ X := (mem_Icc.1 hm).2
    have : D₁ * m ≤ N := by
      calc D₁ * m ≤ D₁ * (N / D₁) := Nat.mul_le_mul_left _ hmX
        _ ≤ N := Nat.mul_div_le N D₁
    exact dvd_twoForm_iff L N D₁ m this
  have hsplit : (range (X + 1)).filter
        (fun m : ℕ => (m : ZMod L) * ((N : ZMod L) - (D₁ : ZMod L) * (m : ZMod L)) = 0) =
      insert 0 ((twoFormM N D₁).filter (fun m => L ∣ twoFormF N D₁ m)) := by
    ext m
    simp only [mem_filter, mem_range, mem_insert]
    constructor
    · rintro ⟨hm, hr⟩
      rcases Nat.eq_zero_or_pos m with h | h
      · exact Or.inl h
      · right
        have hmM : m ∈ twoFormM N D₁ := mem_Icc.2 ⟨h, Nat.lt_succ_iff.1 hm⟩
        exact ⟨hmM, (hroot m hmM).2 hr⟩
    · rintro (rfl | ⟨hmM, hd⟩)
      · exact ⟨Nat.succ_pos _, by simp⟩
      · exact ⟨Nat.lt_succ_of_le (mem_Icc.1 hmM).2, (hroot m hmM).1 hd⟩
  have h0 : 0 ∉ (twoFormM N D₁).filter (fun m => L ∣ twoFormF N D₁ m) := by
    intro h; have := (mem_Icc.1 (mem_filter.1 h).1).1; omega
  have hcard := card_insert_of_notMem h0
  rw [← hsplit] at hcard
  have hR := remainder_le_rho N D₁ L (X + 1)
  rw [hcard] at hR
  have hρL : (rhoTwoForm N D₁ L : ℝ) ≤ L := by exact_mod_cast rhoTwoForm_le N D₁ L
  have hLpos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL0
  have hq0 : 0 ≤ (rhoTwoForm N D₁ L : ℝ) / L := by positivity
  have hq1 : (rhoTwoForm N D₁ L : ℝ) / L ≤ 1 := (div_le_one hLpos).2 hρL
  have e : ((X : ℝ) + 1) * (rhoTwoForm N D₁ L : ℝ) / L =
      (rhoTwoForm N D₁ L : ℝ) / L * X + (rhoTwoForm N D₁ L : ℝ) / L := by ring
  push_cast at hR ⊢
  rw [abs_le] at hR ⊢
  constructor <;> linarith [hR.1, hR.2]

end GoldbachBelowTwo.Distribution.WP57.T10
