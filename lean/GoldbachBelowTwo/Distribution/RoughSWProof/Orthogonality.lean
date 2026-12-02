import GoldbachBelowTwo.Distribution.Defs

/-!
# Orthogonality step of Lemma `dist-rough-sw` (WP-2)

The principal character reproduces exactly the coprime mean `φ(j)⁻¹ ∑_{(n,kj)=1} α_n`, so
the discrepancy `apDisc` is `φ(j)⁻¹ ∑_{χ ≠ χ₀} χ̄(h) ∑_{(n,k)=1} α_n χ(n)`, and is bounded by
the largest nonprincipal character sum (`abs_apDisc_le_of_charSum`). No premise.
-/

open Finset

namespace GoldbachBelowTwo.Distribution.RoughSWProof

open GoldbachBelowTwo.Distribution

/-- `∑_{n ∈ s, (n,k)=1} α_n χ(n)`. -/
noncomputable def charSum (s : Finset ℕ) (α : ℕ → ℝ) (k : ℕ) {j : ℕ}
    (χ : DirichletCharacter ℂ j) : ℂ :=
  ∑ n ∈ s, ((if n.Coprime k then α n else 0 : ℝ) : ℂ) * χ n

theorem apSum_eq_sum_characters (s : Finset ℕ) (α : ℕ → ℝ) {j h : ℕ} [NeZero j]
    (hh : h.Coprime j) (k : ℕ) :
    ((apSum s α j h k : ℝ) : ℂ) = (Nat.totient j : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ j, χ (h : ZMod j)⁻¹ * charSum s α k χ := by
  have hj : 0 < j := Nat.pos_of_ne_zero (NeZero.ne j)
  have hφ : (Nat.totient j : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hj).ne'
  have hu : IsUnit (h : ZMod j) := (ZMod.isUnit_iff_coprime h j).2 hh
  have this : ∀ n ∈ s, ∑ χ : DirichletCharacter ℂ j,
      χ (h : ZMod j)⁻¹ * (((if n.Coprime k then α n else 0 : ℝ) : ℂ) * χ n) =
      (if (h : ZMod j) = (n : ZMod j) then (Nat.totient j : ℂ) else 0) *
        ((if n.Coprime k then α n else 0 : ℝ) : ℂ) := by
    intro n _
    rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu (n : ZMod j), Finset.sum_mul]
    exact Finset.sum_congr rfl (fun χ _ => by ring)
  have hR : ∑ χ : DirichletCharacter ℂ j, χ (h : ZMod j)⁻¹ * charSum s α k χ =
      ∑ n ∈ s, (if (h : ZMod j) = (n : ZMod j) then (Nat.totient j : ℂ) else 0) *
        ((if n.Coprime k then α n else 0 : ℝ) : ℂ) := by
    unfold charSum
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl this
  rw [hR, Finset.mul_sum]
  unfold apSum
  rw [Finset.sum_filter, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have hiff : (h : ZMod j) = (n : ZMod j) ↔ n ≡ h [MOD j] := by
    rw [eq_comm]; exact ZMod.natCast_eq_natCast_iff n h j
  by_cases h1 : n ≡ h [MOD j] <;> by_cases h2 : n.Coprime k <;>
    simp [h1, h2, hiff, hφ]

theorem charSum_one (s : Finset ℕ) (α : ℕ → ℝ) {j : ℕ} [NeZero j] (k : ℕ) :
    charSum s α k (1 : DirichletCharacter ℂ j) = ((copSum s α (k * j) : ℝ) : ℂ) := by
  unfold charSum copSum
  rw [Finset.sum_filter, Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have hc : n.Coprime (k * j) ↔ n.Coprime k ∧ n.Coprime j := Nat.coprime_mul_iff_right
  rw [if_congr hc rfl rfl]
  by_cases h2 : n.Coprime j
  · have hu : IsUnit (n : ZMod j) := (ZMod.isUnit_iff_coprime n j).2 h2
    rw [MulChar.one_apply hu]
    by_cases h1 : n.Coprime k
    · rw [if_pos h1, if_pos ⟨h1, h2⟩]; simp
    · rw [if_neg h1, if_neg (fun h => h1 h.1)]; simp
  · have hu : ¬ IsUnit (n : ZMod j) := fun h => h2 ((ZMod.isUnit_iff_coprime n j).1 h)
    rw [MulChar.map_nonunit _ hu]
    simp [h2]

/-- The discrepancy is the nonprincipal part of the character expansion. -/
theorem apDisc_eq_sum_nonprincipal (s : Finset ℕ) (α : ℕ → ℝ) {j h : ℕ} [NeZero j]
    (hh : h.Coprime j) (k : ℕ) :
    ((apDisc s α j h k : ℝ) : ℂ) = (Nat.totient j : ℂ)⁻¹ *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ j)).erase 1,
        χ (h : ZMod j)⁻¹ * charSum s α k χ := by
  have hj : 0 < j := Nat.pos_of_ne_zero (NeZero.ne j)
  have hφ : (Nat.totient j : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hj).ne'
  have hu : IsUnit (h : ZMod j) := (ZMod.isUnit_iff_coprime h j).2 hh
  have hu' : IsUnit ((h : ZMod j)⁻¹) := ⟨⟨(h : ZMod j)⁻¹, h, ZMod.inv_mul_of_unit _ hu, ZMod.mul_inv_of_unit _ hu⟩, rfl⟩
  unfold apDisc
  push_cast
  rw [apSum_eq_sum_characters s α hh k,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ j)),
    MulChar.one_apply hu', charSum_one]
  field_simp
  ring

theorem card_dirichletCharacter_le (j : ℕ) [NeZero j] :
    ((Finset.univ : Finset (DirichletCharacter ℂ j)).erase 1).card ≤ Nat.totient j := by
  refine le_trans (Finset.card_erase_le) (le_of_eq ?_)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ j

/-- **Orthogonality reduction.** A uniform bound `M` for the nonprincipal character sums
bounds the discrepancy. -/
theorem abs_apDisc_le_of_charSum (s : Finset ℕ) (α : ℕ → ℝ) {j h : ℕ} [NeZero j]
    (hh : h.Coprime j) (k : ℕ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ χ : DirichletCharacter ℂ j, χ ≠ 1 → ‖charSum s α k χ‖ ≤ M) :
    |apDisc s α j h k| ≤ M := by
  have hj : 0 < j := Nat.pos_of_ne_zero (NeZero.ne j)
  have hφpos : (0 : ℝ) < Nat.totient j := by exact_mod_cast Nat.totient_pos.2 hj
  have e := congrArg norm (apDisc_eq_sum_nonprincipal s α hh k)
  rw [Complex.norm_real, Real.norm_eq_abs] at e
  rw [e, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum : ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ j)).erase 1,
      χ (h : ZMod j)⁻¹ * charSum s α k χ‖ ≤ (Nat.totient j : ℝ) * M := by
    refine le_trans (norm_sum_le _ _) ?_
    have : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ j)).erase 1,
        ‖χ (h : ZMod j)⁻¹ * charSum s α k χ‖ ≤ M := by
      intro χ hχ
      rw [norm_mul]
      have h1 := DirichletCharacter.norm_le_one χ ((h : ZMod j)⁻¹)
      have h2 := hM χ (Finset.ne_of_mem_erase hχ)
      calc ‖χ (h : ZMod j)⁻¹‖ * ‖charSum s α k χ‖ ≤ 1 * M :=
            mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    refine le_trans (Finset.sum_le_sum this) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_dirichletCharacter_le j) hM0
  calc (Nat.totient j : ℝ)⁻¹ * ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ j)).erase 1,
        χ (h : ZMod j)⁻¹ * charSum s α k χ‖ ≤ (Nat.totient j : ℝ)⁻¹ * ((Nat.totient j : ℝ) * M) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = M := by field_simp

end GoldbachBelowTwo.Distribution.RoughSWProof
