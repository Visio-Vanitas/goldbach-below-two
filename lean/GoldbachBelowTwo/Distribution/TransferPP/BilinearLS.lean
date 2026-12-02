import GoldbachBelowTwo.Distribution.TransferPP.AtomBounds
import GoldbachBelowTwo.Distribution.RoughSWProof.Orthogonality
import GoldbachBelowTwo.Sieve.LargeSieve.MultiplicativeLargeSieve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Bilinear progression error, conductor reduction, and multiplicative large sieve

Establishes the shared analytic engine used by both `CaseOne` (`k = 1`, Type II Heath–Brown
boxes) and `CaseMulti` (`k ≥ 2`, interior log-grid boxes):
* `bilinearError`: signed progression error of a bilinear sum `∑_{u ∈ sA, v ∈ sB} a u * b v`.
* `bilinearError_le_conductor_sum`: orthogonal expansion into primitive characters `ψ mod r`
  with imprimitive coprimality `k` (`d = k * r`).
* `charSum_norm_le_of_apDisc`: bounds `‖charSum s α k ψ‖` by `φ(r) * M` from an `apDisc` bound `M`.
* `highConductors_ls_bound`: dyadic multiplicative large sieve bound for `R_cut < r ≤ D`,
  parametrized by any `0 < e_tau < 1`.
-/

open Finset Real
open scoped BigOperators

namespace GoldbachBelowTwo.Distribution.TransferPP

open GoldbachBelowTwo GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.RoughSWProof

open Classical in
/-- Signed progression error of a bilinear sum over `sA ×ˢ sB` for moduli `d ∈ [1, D]` coprime to `N`. -/
noncomputable def bilinearError (N D : ℕ) (lam : ℕ → ℝ) (sA sB : Finset ℕ) (a b : ℕ → ℝ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
    ∑ u ∈ sA, ∑ v ∈ sB, a u * b v *
      ((if u * v ≡ N [MOD d] then 1 else 0)
        - (if (u * v).Coprime d then 1 else 0) / (Nat.totient d : ℝ))

/-! ### Character expansion of the bilinear progression discrepancy -/

open Classical in
theorem bilinear_disc_eq_sum_nonprincipal {N d : ℕ} [NeZero d] (hdN : d.Coprime N)
    (sA sB : Finset ℕ) (a b : ℕ → ℝ) :
    ((∑ u ∈ sA, ∑ v ∈ sB, a u * b v *
      ((if u * v ≡ N [MOD d] then 1 else 0)
        - (if (u * v).Coprime d then 1 else 0) / (Nat.totient d : ℝ)) : ℝ) : ℂ) =
    (Nat.totient d : ℂ)⁻¹ *
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
        χ (N : ZMod d)⁻¹ * (charSum sA a 1 χ * charSum sB b 1 χ) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hφ : (Nat.totient d : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hd).ne'
  have hNd : N.Coprime d := hdN.symm
  have huN : IsUnit (N : ZMod d) := (ZMod.isUnit_iff_coprime N d).2 hNd
  have huNinv : IsUnit ((N : ZMod d)⁻¹) :=
    ⟨⟨(N : ZMod d)⁻¹, (N : ZMod d), ZMod.inv_mul_of_unit _ huN, ZMod.mul_inv_of_unit _ huN⟩, rfl⟩
  -- For any `m`, `(if m ≡ N [MOD d] then 1 else 0) - (if m.Coprime d then 1 else 0)/φ(d)`
  -- equals `φ(d)⁻¹ * ∑_{χ ≠ 1} χ(N⁻¹) * χ(m)`.
  have hpt : ∀ m : ℕ,
      (((if m ≡ N [MOD d] then (1 : ℝ) else 0)
        - (if m.Coprime d then (1 : ℝ) else 0) / (Nat.totient d : ℝ) : ℝ) : ℂ) =
      (Nat.totient d : ℂ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          χ (N : ZMod d)⁻¹ * χ m := by
    intro m
    have horth : ∑ χ : DirichletCharacter ℂ d, χ (N : ZMod d)⁻¹ * χ m =
        if (N : ZMod d) = (m : ZMod d) then (Nat.totient d : ℂ) else 0 := by
      have h1 := DirichletCharacter.sum_char_inv_mul_char_eq ℂ huN (m : ZMod d)
      exact h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : DirichletCharacter ℂ d))] at horth
    have h1N : (1 : DirichletCharacter ℂ d) (N : ZMod d)⁻¹ = 1 := MulChar.one_apply huNinv
    have h1m : (1 : DirichletCharacter ℂ d) (m : ZMod d) = if m.Coprime d then 1 else 0 := by
      by_cases hm : m.Coprime d
      · simp [hm, MulChar.one_apply ((ZMod.isUnit_iff_coprime m d).2 hm)]
      · simp [hm, MulChar.map_nonunit _ (fun h => hm ((ZMod.isUnit_iff_coprime m d).1 h))]
    rw [h1N, one_mul, h1m] at horth
    have hsum : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          χ (N : ZMod d)⁻¹ * χ m =
        (if (N : ZMod d) = (m : ZMod d) then (Nat.totient d : ℂ) else 0) -
          (if m.Coprime d then (1 : ℂ) else 0) := eq_sub_of_add_eq' horth
    rw [hsum]
    have hiff : (N : ZMod d) = (m : ZMod d) ↔ m ≡ N [MOD d] := by
      rw [eq_comm]; exact ZMod.natCast_eq_natCast_iff m N d
    split_ifs <;> first | (exfalso; tauto) | (push_cast; field_simp; done) | (push_cast; field_simp; ring)
  -- Expand the RHS character sums
  have hchar : ∀ χ : DirichletCharacter ℂ d,
      charSum sA a 1 χ * charSum sB b 1 χ =
        ∑ u ∈ sA, ∑ v ∈ sB, ((a u * b v : ℝ) : ℂ) * χ (u * v : ℕ) := by
    intro χ
    unfold charSum
    have h1 : ∀ n : ℕ, (if Nat.Coprime n 1 then a n else 0) = a n := fun n => by simp
    have h2 : ∀ n : ℕ, (if Nat.Coprime n 1 then b n else 0) = b n := fun n => by simp
    simp_rw [h1, h2]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Nat.cast_mul, map_mul, Complex.ofReal_mul]
    ring
  calc ((∑ u ∈ sA, ∑ v ∈ sB, a u * b v *
        ((if u * v ≡ N [MOD d] then 1 else 0)
          - (if (u * v).Coprime d then 1 else 0) / (Nat.totient d : ℝ)) : ℝ) : ℂ)
      = ∑ u ∈ sA, ∑ v ∈ sB, ((a u * b v : ℝ) : ℂ) *
          ((Nat.totient d : ℂ)⁻¹ *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
              χ (N : ZMod d)⁻¹ * χ (u * v : ℕ)) := by
        simp only [Complex.ofReal_sum, Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [hpt (u * v)]
    _ = (Nat.totient d : ℂ)⁻¹ *
          ∑ u ∈ sA, ∑ v ∈ sB, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
            χ (N : ZMod d)⁻¹ * (((a u * b v : ℝ) : ℂ) * χ (u * v : ℕ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => by ring
    _ = (Nat.totient d : ℂ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
            χ (N : ZMod d)⁻¹ * (charSum sA a 1 χ * charSum sB b 1 χ) := by
        congr 1
        rw [Finset.sum_comm]
        have hswap : ∀ u ∈ sA,
            ∑ v ∈ sB, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
              χ (N : ZMod d)⁻¹ * (((a u * b v : ℝ) : ℂ) * χ (u * v : ℕ)) =
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
              ∑ v ∈ sB, χ (N : ZMod d)⁻¹ * (((a u * b v : ℝ) : ℂ) * χ (u * v : ℕ)) :=
          fun u _ => Finset.sum_comm
        calc ∑ v ∈ sB, ∑ u ∈ sA, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
                χ (N : ZMod d)⁻¹ * (((a u * b v : ℝ) : ℂ) * χ (u * v : ℕ))
            = ∑ u ∈ sA, ∑ v ∈ sB, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
                χ (N : ZMod d)⁻¹ * (((a u * b v : ℝ) : ℂ) * χ (u * v : ℕ)) := Finset.sum_comm
          _ = ∑ u ∈ sA, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
                ∑ v ∈ sB, χ (N : ZMod d)⁻¹ * (((a u * b v : ℝ) : ℂ) * χ (u * v : ℕ)) :=
                Finset.sum_congr rfl hswap
          _ = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
                ∑ u ∈ sA, ∑ v ∈ sB, χ (N : ZMod d)⁻¹ * (((a u * b v : ℝ) : ℂ) * χ (u * v : ℕ)) :=
                Finset.sum_comm
          _ = ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
                χ (N : ZMod d)⁻¹ * (charSum sA a 1 χ * charSum sB b 1 χ) := by
                refine Finset.sum_congr rfl fun χ _ => ?_
                rw [hchar χ, Finset.mul_sum]
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.mul_sum]

/-! ### Conductor reduction and primitive character sums -/

theorem charSum_eq_primitive (s : Finset ℕ) (α : ℕ → ℝ) (m : ℕ) {g : ℕ} [NeZero g]
    (χ : DirichletCharacter ℂ g) :
    charSum s α m χ =
      charSum s α ((g / χ.conductor) * m) χ.primitiveCharacter := by
  set f := χ.conductor
  set k := g / f
  have hfdvd : f ∣ g := χ.conductor_dvd_level
  have hfk : f * k = g := Nat.mul_div_cancel' hfdvd
  have : NeZero f := ⟨χ.conductor_ne_zero⟩
  unfold charSum
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hng : n.Coprime g
  · have hnk : n.Coprime k := hng.coprime_dvd_right (by rw [← hfk]; exact dvd_mul_left k f)
    have hcop_iff : n.Coprime (k * m) ↔ n.Coprime m := by
      rw [Nat.coprime_mul_iff_right]
      exact ⟨fun h => h.2, fun hm => ⟨hnk, hm⟩⟩
    have hu : IsUnit (n : ZMod g) := (ZMod.isUnit_iff_coprime n g).2 hng
    obtain ⟨u, hu_eq⟩ := hu
    have hχeq : χ (n : ZMod g) = χ.primitiveCharacter (n : ZMod f) := by
      have h1 := congr_arg (fun ψ : DirichletCharacter ℂ g => ψ (n : ZMod g))
        (DirichletCharacter.changeLevel_primitiveCharacter χ)
      rw [← h1, ← hu_eq, DirichletCharacter.changeLevel_eq_cast_of_dvd]
      congr 1
      rw [hu_eq, ZMod.cast_natCast hfdvd]
    rw [hχeq, if_congr hcop_iff rfl rfl]
  · have hnu : ¬ IsUnit (n : ZMod g) := fun h => hng ((ZMod.isUnit_iff_coprime n g).1 h)
    rw [MulChar.map_nonunit _ hnu, mul_zero]
    by_cases hnf : n.Coprime f
    · have hnk : ¬ n.Coprime k := fun h => hng (by rw [← hfk]; exact hnf.mul_right h)
      have hnkm : ¬ n.Coprime (k * m) := fun h => hnk (Nat.coprime_mul_iff_right.1 h).1
      rw [ite_eq_right hnkm]; simp
    · have hnuf : ¬ IsUnit (n : ZMod f) := fun h => hnf ((ZMod.isUnit_iff_coprime n f).1 h)
      rw [MulChar.map_nonunit _ hnuf, mul_zero]

private theorem changeLevel_eq_of_heq {g f₁ f₂ : ℕ} (h₁ : f₁ ∣ g) (h₂ : f₂ ∣ g)
    {ψ₁ : DirichletCharacter ℂ f₁} {ψ₂ : DirichletCharacter ℂ f₂}
    (hf : f₁ = f₂) (hψ : HEq ψ₁ ψ₂) :
    DirichletCharacter.changeLevel h₁ ψ₁ = DirichletCharacter.changeLevel h₂ ψ₂ := by
  subst hf
  cases hψ
  rfl

open Classical in
/-- Master conductor-reduction bound for `bilinearError`. -/
theorem bilinearError_le_conductor_sum {N D : ℕ} {F : ℝ} (hF : 0 ≤ F)
    {lam : ℕ → ℝ} (hlam : ∀ d, |lam d| ≤ F * tau d ^ 2)
    (sA sB : Finset ℕ) (a b : ℕ → ℝ) :
    |bilinearError N D lam sA sB a b| ≤
      F * ∑ k ∈ Finset.Icc 1 D, (tau k ^ 2 / (Nat.totient k : ℝ)) *
        ∑ r ∈ Finset.Icc 2 D, (tau r ^ 2 / (Nat.totient r : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖ := by
  -- Step 1: triangle inequality and character expansion for each `d`
  have hstep1 : |bilinearError N D lam sA sB a b| ≤
      F * ∑ d ∈ Finset.Icc 1 D, (tau d ^ 2 / (Nat.totient d : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          ‖charSum sA a 1 χ‖ * ‖charSum sB b 1 χ‖ := by
    unfold bilinearError
    calc |∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N), lam d *
            ∑ u ∈ sA, ∑ v ∈ sB, a u * b v *
              ((if u * v ≡ N [MOD d] then 1 else 0)
                - (if (u * v).Coprime d then 1 else 0) / (Nat.totient d : ℝ))|
        ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N),
            |lam d * ∑ u ∈ sA, ∑ v ∈ sB, a u * b v *
              ((if u * v ≡ N [MOD d] then 1 else 0)
                - (if (u * v).Coprime d then 1 else 0) / (Nat.totient d : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => d.Coprime N),
            (F * tau d ^ 2) * ((Nat.totient d : ℝ)⁻¹ *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
                ‖charSum sA a 1 χ‖ * ‖charSum sB b 1 χ‖) := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨hdI, hdN⟩ := Finset.mem_filter.mp hd
          have hdpos : 0 < d := (Finset.mem_Icc.mp hdI).1
          have : NeZero d := ⟨hdpos.ne'⟩
          rw [abs_mul]
          have hdisc : |∑ u ∈ sA, ∑ v ∈ sB, a u * b v *
                ((if u * v ≡ N [MOD d] then 1 else 0)
                  - (if (u * v).Coprime d then 1 else 0) / (Nat.totient d : ℝ))| ≤
              (Nat.totient d : ℝ)⁻¹ *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
                  ‖charSum sA a 1 χ‖ * ‖charSum sB b 1 χ‖ := by
            have he := congrArg norm (bilinear_disc_eq_sum_nonprincipal (d := d) hdN sA sB a b)
            rw [Complex.norm_real, Real.norm_eq_abs] at he
            rw [he, norm_mul, norm_inv, Complex.norm_natCast]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun χ _ => ?_)
            rw [norm_mul, norm_mul]
            have hχ1 : ‖χ (N : ZMod d)⁻¹‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
            calc ‖χ (N : ZMod d)⁻¹‖ * (‖charSum sA a 1 χ‖ * ‖charSum sB b 1 χ‖)
                ≤ 1 * (‖charSum sA a 1 χ‖ * ‖charSum sB b 1 χ‖) :=
                  mul_le_mul_of_nonneg_right hχ1 (by positivity)
              _ = ‖charSum sA a 1 χ‖ * ‖charSum sB b 1 χ‖ := one_mul _
          have hdisc' : |∑ u ∈ sA, ∑ v ∈ sB, a u * b v *
                ((if u * v ≡ N [MOD d] then 1 else 0) -
                  (if (u * v).Coprime d then 1 else 0) / (Nat.totient d : ℝ))| ≤
              (Nat.totient d : ℝ)⁻¹ *
                ∑ χ ∈ @Finset.erase _ (Classical.decEq _)
                    (Finset.univ : Finset (DirichletCharacter ℂ d)) 1,
                  ‖charSum sA a 1 χ‖ * ‖charSum sB b 1 χ‖ := by
            refine le_trans hdisc (mul_le_mul_of_nonneg_left (le_of_eq ?_) (by positivity))
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext χ; simp
          exact mul_le_mul (hlam d) hdisc' (abs_nonneg _) (mul_nonneg hF (sq_nonneg _))
      _ ≤ ∑ d ∈ Finset.Icc 1 D,
            F * ((tau d ^ 2 / (Nat.totient d : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
                ‖charSum sA a 1 χ‖ * ‖charSum sB b 1 χ‖) := by
          have hrew : ∀ d, (F * tau d ^ 2) * ((Nat.totient d : ℝ)⁻¹ *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
                  ‖charSum sA a 1 χ‖ * ‖charSum sB b 1 χ‖) =
              F * ((tau d ^ 2 / (Nat.totient d : ℝ)) *
                ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
                  ‖charSum sA a 1 χ‖ * ‖charSum sB b 1 χ‖) := by
            intro d; rw [div_eq_mul_inv]; ring
          simp_rw [hrew]
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ => ?_
          exact mul_nonneg hF (mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      _ = F * ∑ d ∈ Finset.Icc 1 D, (tau d ^ 2 / (Nat.totient d : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
              ‖charSum sA a 1 χ‖ * ‖charSum sB b 1 χ‖ := by rw [← Finset.mul_sum]
  -- Step 2: embed `(d, χ)` into `(k, r, ψ) = (d / χ.conductor, χ.conductor, χ.primitiveCharacter)`
  refine le_trans hstep1 (mul_le_mul_of_nonneg_left ?_ hF)
  set Dom := (Finset.Icc 1 D).sigma fun d =>
    (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1
  set Cod := (Finset.Icc 1 D).sigma fun k =>
    (Finset.Icc 2 D).sigma fun r =>
      (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive)
  set emb : (Σ d : ℕ, DirichletCharacter ℂ d) →
      (Σ _ : ℕ, Σ r : ℕ, DirichletCharacter ℂ r) :=
    fun p => ⟨p.1 / p.2.conductor, ⟨p.2.conductor, p.2.primitiveCharacter⟩⟩
  have hemb_mem : ∀ p ∈ Dom, emb p ∈ Cod := by
    intro ⟨d, χ⟩ hp
    simp only [Dom, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_erase, Finset.mem_univ,
      and_true] at hp
    have hdpos : 0 < d := by omega
    have : NeZero d := ⟨hdpos.ne'⟩
    have hrne0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
    have hrne1 : χ.conductor ≠ 1 := fun h => hp.2 (χ.eq_one_iff_conductor_eq_one.2 h)
    have hrdvd : χ.conductor ∣ d := χ.conductor_dvd_level
    have hrle : χ.conductor ≤ d := Nat.le_of_dvd hdpos hrdvd
    have hkpos : 0 < d / χ.conductor := Nat.div_pos hrle (Nat.pos_of_ne_zero hrne0)
    have hkle : d / χ.conductor ≤ D := le_trans (Nat.div_le_self d _) hp.1.2
    simp only [Cod, emb, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨⟨hkpos, hkle⟩, ⟨by omega, le_trans hrle hp.1.2⟩, χ.primitiveCharacter_isPrimitive⟩
  have hemb_inj : Set.InjOn emb (Dom : Set (Σ d : ℕ, DirichletCharacter ℂ d)) := by
    intro ⟨d₁, χ₁⟩ _ ⟨d₂, χ₂⟩ _ heq
    simp only [emb, Sigma.mk.inj_iff] at heq
    obtain ⟨hk_eq, hrest⟩ := heq
    have hrest' := eq_of_heq hrest
    simp only [Sigma.mk.inj_iff] at hrest'
    obtain ⟨hr_eq, hχ_heq⟩ := hrest'
    have hd_eq : d₁ = d₂ := by
      have e1 := Nat.mul_div_cancel' χ₁.conductor_dvd_level
      have e2 := Nat.mul_div_cancel' χ₂.conductor_dvd_level
      rw [← e1, ← e2, hk_eq, hr_eq]
    subst hd_eq
    congr 1
    rw [← DirichletCharacter.changeLevel_primitiveCharacter χ₁,
      ← DirichletCharacter.changeLevel_primitiveCharacter χ₂]
    exact changeLevel_eq_of_heq _ _ hr_eq hχ_heq
  have hsum_dom :
      ∑ d ∈ Finset.Icc 1 D, (tau d ^ 2 / (Nat.totient d : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          ‖charSum sA a 1 χ‖ * ‖charSum sB b 1 χ‖ =
      ∑ p ∈ Dom, (tau p.1 ^ 2 / (Nat.totient p.1 : ℝ)) *
        (‖charSum sA a 1 p.2‖ * ‖charSum sB b 1 p.2‖) := by
    simp only [Dom, Finset.sum_sigma, Finset.mul_sum]
  have hsum_cod :
      ∑ k ∈ Finset.Icc 1 D, (tau k ^ 2 / (Nat.totient k : ℝ)) *
        ∑ r ∈ Finset.Icc 2 D, (tau r ^ 2 / (Nat.totient r : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖ =
      ∑ q ∈ Cod, (tau q.1 ^ 2 / (Nat.totient q.1 : ℝ)) *
        ((tau q.2.1 ^ 2 / (Nat.totient q.2.1 : ℝ)) *
          (‖charSum sA a q.1 q.2.2‖ * ‖charSum sB b q.1 q.2.2‖)) := by
    simp only [Cod, Finset.sum_sigma, Finset.mul_sum]
  rw [hsum_dom, hsum_cod]
  calc ∑ p ∈ Dom, (tau p.1 ^ 2 / (Nat.totient p.1 : ℝ)) *
          (‖charSum sA a 1 p.2‖ * ‖charSum sB b 1 p.2‖)
      ≤ ∑ p ∈ Dom, (tau (emb p).1 ^ 2 / (Nat.totient (emb p).1 : ℝ)) *
          ((tau (emb p).2.1 ^ 2 / (Nat.totient (emb p).2.1 : ℝ)) *
            (‖charSum sA a (emb p).1 (emb p).2.2‖ * ‖charSum sB b (emb p).1 (emb p).2.2‖)) := by
        refine Finset.sum_le_sum fun ⟨d, χ⟩ hp => ?_
        simp only [Dom, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_erase, Finset.mem_univ,
          and_true] at hp
        have hdpos : 0 < d := by omega
        have : NeZero d := ⟨hdpos.ne'⟩
        simp only [emb]
        rw [charSum_eq_primitive sA a 1 χ, charSum_eq_primitive sB b 1 χ, mul_one,
          ← mul_assoc (tau (d / χ.conductor) ^ 2 / (Nat.totient (d / χ.conductor) : ℝ))]
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        have hrk : χ.conductor * (d / χ.conductor) = d := Nat.mul_div_cancel' χ.conductor_dvd_level
        have hrpos : 0 < χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
        have hkpos : 0 < d / χ.conductor := Nat.div_pos (Nat.le_of_dvd hdpos χ.conductor_dvd_level) hrpos
        have htau : tau d ^ 2 ≤ tau (d / χ.conductor) ^ 2 * tau χ.conductor ^ 2 := by
          have h1 : tau d ≤ tau (d / χ.conductor) * tau χ.conductor := by
            calc tau d = tau (χ.conductor * (d / χ.conductor)) := by rw [hrk]
              _ ≤ tau χ.conductor * tau (d / χ.conductor) := tau_mul_le _ _
              _ = tau (d / χ.conductor) * tau χ.conductor := mul_comm _ _
          have h2 := pow_le_pow_left₀ (by unfold tau; positivity) h1 2
          rwa [mul_pow] at h2
        have hφ : (Nat.totient (d / χ.conductor) : ℝ) * (Nat.totient χ.conductor : ℝ) ≤
            (Nat.totient d : ℝ) := by
          have hsm := Nat.totient_super_multiplicative χ.conductor (d / χ.conductor)
          rw [hrk] at hsm
          rw [mul_comm (Nat.totient χ.conductor)] at hsm
          exact_mod_cast hsm
        have hφk : (0 : ℝ) < (Nat.totient (d / χ.conductor) : ℝ) :=
          by exact_mod_cast Nat.totient_pos.2 hkpos
        have hφr : (0 : ℝ) < (Nat.totient χ.conductor : ℝ) :=
          by exact_mod_cast Nat.totient_pos.2 hrpos
        have hφd : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.2 hdpos
        rw [div_mul_div_comm]
        exact div_le_div₀ (by positivity) htau (mul_pos hφk hφr) hφ
    _ = ∑ q ∈ Dom.image emb, (tau q.1 ^ 2 / (Nat.totient q.1 : ℝ)) *
          ((tau q.2.1 ^ 2 / (Nat.totient q.2.1 : ℝ)) *
            (‖charSum sA a q.1 q.2.2‖ * ‖charSum sB b q.1 q.2.2‖)) :=
        (Finset.sum_image (g := emb) (f := fun q : Σ _ : ℕ, Σ r : ℕ, DirichletCharacter ℂ r =>
          (tau q.1 ^ 2 / (Nat.totient q.1 : ℝ)) *
            ((tau q.2.1 ^ 2 / (Nat.totient q.2.1 : ℝ)) *
              (‖charSum sA a q.1 q.2.2‖ * ‖charSum sB b q.1 q.2.2‖)))
          (fun x hx y hy h => hemb_inj hx hy h)).symm
    _ ≤ ∑ q ∈ Cod, (tau q.1 ^ 2 / (Nat.totient q.1 : ℝ)) *
          ((tau q.2.1 ^ 2 / (Nat.totient q.2.1 : ℝ)) *
            (‖charSum sA a q.1 q.2.2‖ * ‖charSum sB b q.1 q.2.2‖)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hemb_mem)
          fun _ _ _ => by positivity

/-! ### Bounding a nonprincipal character sum from `apDisc` -/

theorem charSum_eq_sum_reduced_apDisc (s : Finset ℕ) (α : ℕ → ℝ) (k : ℕ) {r : ℕ}
    [NeZero r] {ψ : DirichletCharacter ℂ r} (hψ : ψ ≠ 1) :
    charSum s α k ψ = ∑ h ∈ reduced r, ψ (h : ZMod r) * ((apDisc s α r h k : ℝ) : ℂ) := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  have hzero : ∑ h ∈ reduced r, ψ (h : ZMod r) = 0 := by
    have h1 : ∑ h ∈ reduced r, ψ (h : ZMod r) = ∑ u : ZMod r, ψ u := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun u : ZMod r => IsUnit u) Finset.univ)
        (fun u _ hnot => MulChar.map_nonunit _ (by simpa using hnot))]
      refine Finset.sum_bij (fun h _ => (h : ZMod r)) ?_ ?_ ?_ ?_
      · intro h hh
        simp only [reduced, Finset.mem_filter, Finset.mem_range] at hh
        exact by simpa using (ZMod.isUnit_iff_coprime h r).2 hh.2
      · intro h₁ hh₁ h₂ hh₂ heq
        simp only [reduced, Finset.mem_filter, Finset.mem_range] at hh₁ hh₂
        have := congr_arg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt hh₁.1, ZMod.val_natCast_of_lt hh₂.1] at this
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
        exact ⟨u.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt u),
          (ZMod.isUnit_iff_coprime u.val r).1 (by rwa [ZMod.natCast_zmod_val])⟩,
          ZMod.natCast_zmod_val u⟩
      · intro _ _; rfl
    rw [h1]
    exact MulChar.sum_eq_zero_of_ne_one hψ
  -- Rewrite `apDisc` as `apSum - copSum / φ(r)`; the constant term cancels by `hzero`.
  have hRHS : ∑ h ∈ reduced r, ψ (h : ZMod r) * ((apDisc s α r h k : ℝ) : ℂ) =
      ∑ h ∈ reduced r, ψ (h : ZMod r) * ((apSum s α r h k : ℝ) : ℂ) := by
    unfold apDisc
    simp only [Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
    have hc : ∑ h ∈ reduced r, ψ (h : ZMod r) * (((copSum s α (k * r) / (Nat.totient r : ℝ) : ℝ) : ℂ)) = 0 := by
      rw [← Finset.sum_mul, hzero, zero_mul]
    rw [hc, sub_zero]
  rw [hRHS]
  unfold charSum apSum
  simp only [Complex.ofReal_sum, Finset.mul_sum]
  -- Rewrite via fiberwise grouping by `n % r`
  have hfib : ∑ n ∈ s, ((if n.Coprime k then α n else 0 : ℝ) : ℂ) * ψ n =
      ∑ h ∈ reduced r, ∑ n ∈ s.filter (fun n => n ≡ h [MOD r] ∧ n.Coprime k),
        ψ (h : ZMod r) * (α n : ℂ) := by
    have hsplit : ∑ n ∈ s, ((if n.Coprime k then α n else 0 : ℝ) : ℂ) * ψ n =
        ∑ n ∈ s.filter (fun n => n.Coprime k ∧ n.Coprime r), (α n : ℂ) * ψ n := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs with hnk hboth
      · rfl
      · have hnr : ¬ n.Coprime r := fun hr' => hboth ⟨hnk, hr'⟩
        have hnu : ¬ IsUnit (n : ZMod r) := fun h => hnr ((ZMod.isUnit_iff_coprime n r).1 h)
        rw [MulChar.map_nonunit _ hnu, mul_zero]
      · exfalso; tauto
      · simp
    rw [hsplit]
    have hcop_mod : ∀ a : ℕ, (a % r).Coprime r ↔ a.Coprime r := fun a => by
      have hg : (a % r).gcd r = a.gcd r := Nat.ModEq.gcd_eq (Nat.mod_modEq a r)
      simp only [Nat.Coprime, hg]
    have hmaps : ∀ n ∈ s.filter (fun n => n.Coprime k ∧ n.Coprime r), n % r ∈ reduced r := by
      intro n hn
      have hnr : n.Coprime r := (Finset.mem_filter.mp hn).2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hr), (hcop_mod n).mpr hnr⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun h hh => ?_
    have hlt : h < r := (Finset.mem_filter.mp hh).1 |> Finset.mem_range.mp
    have hhc : h.Coprime r := (Finset.mem_filter.mp hh).2
    have hset : (s.filter (fun n => n.Coprime k ∧ n.Coprime r)).filter (fun n => n % r = h) =
        s.filter (fun n => n ≡ h [MOD r] ∧ n.Coprime k) := by
      ext n
      simp only [Finset.mem_filter, Nat.ModEq, Nat.mod_eq_of_lt hlt]
      constructor
      · rintro ⟨⟨hns, hnk, _⟩, hmod⟩; exact ⟨hns, hmod, hnk⟩
      · rintro ⟨hns, hmod, hnk⟩
        refine ⟨⟨hns, hnk, ?_⟩, hmod⟩
        exact (hcop_mod n).mp (hmod.symm ▸ hhc)
    rw [hset]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hmod : n ≡ h [MOD r] := (Finset.mem_filter.mp hn).2.1
    have hcast : (n : ZMod r) = (h : ZMod r) := (ZMod.natCast_eq_natCast_iff n h r).2 hmod
    rw [hcast, mul_comm]
  exact hfib

theorem charSum_norm_le_of_apDisc (s : Finset ℕ) (α : ℕ → ℝ) (k : ℕ) {r : ℕ}
    [NeZero r] {ψ : DirichletCharacter ℂ r} (hψ : ψ ≠ 1) {M : ℝ}
    (hM : ∀ h ∈ reduced r, |apDisc s α r h k| ≤ M) :
    ‖charSum s α k ψ‖ ≤ (Nat.totient r : ℝ) * M := by
  rw [charSum_eq_sum_reduced_apDisc s α k hψ]
  calc ‖∑ h ∈ reduced r, ψ (h : ZMod r) * ((apDisc s α r h k : ℝ) : ℂ)‖
      ≤ ∑ h ∈ reduced r, ‖ψ (h : ZMod r) * ((apDisc s α r h k : ℝ) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _h ∈ reduced r, M := by
        refine Finset.sum_le_sum fun h hh => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc ‖ψ (h : ZMod r)‖ * |apDisc s α r h k|
            ≤ 1 * M := mul_le_mul (DirichletCharacter.norm_le_one ψ _) (hM h hh) (abs_nonneg _) zero_le_one
          _ = M := one_mul M
    _ = (Nat.totient r : ℝ) * M := by rw [Finset.sum_const, card_reduced, nsmul_eq_mul]

/-! ### Multiplicative large sieve on dyadic conductor blocks -/

open Classical in
/-- Single dyadic block `S < r ≤ 2 * S` via Cauchy–Schwarz and `Sieve.multiplicativeLargeSieve`. -/
theorem dyadic_ls_block_bound {S k M_A L_A M_B L_B : ℕ} (hS : 1 ≤ S)
    {sA sB : Finset ℕ} (hsA : sA ⊆ Finset.Ico M_A (M_A + L_A))
    (hsB : sB ⊆ Finset.Ico M_B (M_B + L_B))
    (a b : ℕ → ℝ) {e_tau : ℝ} (he : 0 < e_tau) :
    ∑ r ∈ Finset.Ioc S (2 * S), (tau r ^ 2 / (Nat.totient r : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
        ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖ ≤
      WP57.divD 2 e_tau * ((2 * S : ℕ) : ℝ) ^ e_tau / (S : ℝ) *
        Real.sqrt (((L_A : ℝ) + ((2 * S : ℕ) : ℝ) ^ 2) * ∑ n ∈ sA, (a n) ^ 2) *
        Real.sqrt (((L_B : ℝ) + ((2 * S : ℕ) : ℝ) ^ 2) * ∑ n ∈ sB, (b n) ^ 2) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hDpos : 0 < WP57.divD 2 e_tau := divD_pos (by norm_num) he
  -- Pull out `tau r ^ 2 / r ≤ divD 2 e_tau * (2S)^e_tau / S` leaving `r / φ(r)` for large sieve
  have hfactor : ∀ r ∈ Finset.Ioc S (2 * S),
      tau r ^ 2 / (Nat.totient r : ℝ) ≤
        (WP57.divD 2 e_tau * ((2 * S : ℕ) : ℝ) ^ e_tau / (S : ℝ)) * ((r : ℝ) / (Nat.totient r : ℝ)) := by
    intro r hr
    obtain ⟨hSr, hr2S⟩ := Finset.mem_Ioc.mp hr
    have hrpos : 0 < r := by omega
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hrpos
    have hφR : (0 : ℝ) < (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.2 hrpos
    have htau : tau r ^ 2 ≤ WP57.divD 2 e_tau * (r : ℝ) ^ e_tau := by
      have := WP57.tau_rpow_le (c := 2) (e := e_tau) (by norm_num) he hrpos.ne'
      simpa using this
    have hrpow : (r : ℝ) ^ e_tau ≤ ((2 * S : ℕ) : ℝ) ^ e_tau :=
      Real.rpow_le_rpow hrR.le (by exact_mod_cast hr2S) he.le
    have hSrR : (S : ℝ) ≤ (r : ℝ) := by exact_mod_cast hSr.le
    have h1 : tau r ^ 2 / (r : ℝ) ≤ WP57.divD 2 e_tau * ((2 * S : ℕ) : ℝ) ^ e_tau / (S : ℝ) :=
      div_le_div₀ (by positivity) (le_trans htau (mul_le_mul_of_nonneg_left hrpow hDpos.le)) hSpos hSrR
    have h2 : tau r ^ 2 / (Nat.totient r : ℝ) = (tau r ^ 2 / (r : ℝ)) * ((r : ℝ) / (Nat.totient r : ℝ)) := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hstep1 :
      ∑ r ∈ Finset.Ioc S (2 * S), (tau r ^ 2 / (Nat.totient r : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
          ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖ ≤
      (WP57.divD 2 e_tau * ((2 * S : ℕ) : ℝ) ^ e_tau / (S : ℝ)) *
        ∑ r ∈ Finset.Ioc S (2 * S), ((r : ℝ) / (Nat.totient r : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hfactor r hr)
      (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine le_trans hstep1 ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  -- Cauchy–Schwarz on `Σ r ∈ Ioc S (2S), {ψ prim mod r}`
  set idx := (Finset.Ioc S (2 * S)).sigma fun r =>
    (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive)
  let w : (Σ r : ℕ, DirichletCharacter ℂ r) → ℝ := fun p =>
    Real.sqrt ((p.1 : ℝ) / (Nat.totient p.1 : ℝ))
  have hwsq : ∀ p ∈ idx, w p ^ 2 = (p.1 : ℝ) / (Nat.totient p.1 : ℝ) := fun p _ =>
    Real.sq_sqrt (by positivity)
  have hsum_idx :
      ∑ r ∈ Finset.Ioc S (2 * S), ((r : ℝ) / (Nat.totient r : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
          ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖ =
      ∑ p ∈ idx, (w p * ‖charSum sA a k p.2‖) * (w p * ‖charSum sB b k p.2‖) := by
    simp only [idx, Finset.sum_sigma, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun ψ hψ => ?_
    have hsq := hwsq ⟨r, ψ⟩ (Finset.mem_sigma.mpr ⟨hr, hψ⟩)
    calc ((r : ℝ) / (Nat.totient r : ℝ)) * (‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖)
        = (w ⟨r, ψ⟩ ^ 2) * (‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖) := by rw [hsq]
      _ = (w ⟨r, ψ⟩ * ‖charSum sA a k ψ‖) * (w ⟨r, ψ⟩ * ‖charSum sB b k ψ‖) := by ring
  have hCS : ∑ p ∈ idx, (w p * ‖charSum sA a k p.2‖) * (w p * ‖charSum sB b k p.2‖) ≤
      Real.sqrt (∑ p ∈ idx, (w p * ‖charSum sA a k p.2‖) ^ 2) *
      Real.sqrt (∑ p ∈ idx, (w p * ‖charSum sB b k p.2‖) ^ 2) := by
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq idx
      (fun p => w p * ‖charSum sA a k p.2‖) (fun p => w p * ‖charSum sB b k p.2‖)
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hsq
  -- Apply `Sieve.multiplicativeLargeSieve` to each L2 factor
  have hLS : ∀ (M L : ℕ) (s : Finset ℕ) (f : ℕ → ℝ), s ⊆ Finset.Ico M (M + L) →
      ∑ p ∈ idx, (w p * ‖charSum s f k p.2‖) ^ 2 ≤
        ((L : ℝ) + ((2 * S : ℕ) : ℝ) ^ 2) * ∑ n ∈ s, (f n) ^ 2 := by
    intro M L s f hs
    let fC : ℕ → ℂ := fun n => if n ∈ s ∧ n.Coprime k then (f n : ℂ) else 0
    have hchar_eq : ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r),
        charSum s f k ψ = ∑ n ∈ Finset.Ico M (M + L), fC n * ψ n := by
      intro r ψ
      unfold charSum
      have h1 : ∑ n ∈ s, ((if n.Coprime k then f n else 0 : ℝ) : ℂ) * ψ n =
          ∑ n ∈ s, fC n * ψ n := by
        refine Finset.sum_congr rfl fun n hn => ?_
        dsimp only [fC]
        split_ifs <;> simp_all
      rw [h1]
      refine Finset.sum_subset hs fun n _ hns => ?_
      simp [fC, hns]
    have hnorm_sum : ∑ n ∈ Finset.Ico M (M + L), ‖fC n‖ ^ 2 ≤ ∑ n ∈ s, (f n) ^ 2 := by
      have h1 : ∑ n ∈ Finset.Ico M (M + L), ‖fC n‖ ^ 2 = ∑ n ∈ s, ‖fC n‖ ^ 2 := by
        symm
        refine Finset.sum_subset hs fun n _ hns => ?_
        simp [fC, hns]
      rw [h1]
      refine Finset.sum_le_sum fun n hn => ?_
      dsimp only [fC]
      split_ifs with hcond
      · simp [Complex.norm_real, sq_abs]
      · simp [sq_nonneg]
    have hsub : Finset.Ioc S (2 * S) ⊆ Finset.Icc 1 (2 * S) := by
      intro r hr
      simp only [Finset.mem_Ioc, Finset.mem_Icc] at hr ⊢
      omega
    have hidx_eq : ∑ p ∈ idx, (w p * ‖charSum s f k p.2‖) ^ 2 =
        ∑ r ∈ Finset.Ioc S (2 * S), ((r : ℝ) / (Nat.totient r : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
            ‖∑ n ∈ Finset.Ico M (M + L), fC n * ψ n‖ ^ 2 := by
      simp only [idx, Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun ψ hψ => ?_
      rw [mul_pow, hwsq ⟨r, ψ⟩ (Finset.mem_sigma.mpr ⟨hr, hψ⟩), hchar_eq r ψ]
    rw [hidx_eq]
    calc ∑ r ∈ Finset.Ioc S (2 * S), ((r : ℝ) / (Nat.totient r : ℝ)) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
              ‖∑ n ∈ Finset.Ico M (M + L), fC n * ψ n‖ ^ 2
        ≤ ∑ r ∈ Finset.Icc 1 (2 * S), ((r : ℝ) / (Nat.totient r : ℝ)) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
              ‖∑ n ∈ Finset.Ico M (M + L), fC n * ψ n‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ((L : ℝ) + ((2 * S : ℕ) : ℝ) ^ 2) * ∑ n ∈ Finset.Ico M (M + L), ‖fC n‖ ^ 2 :=
          Sieve.multiplicativeLargeSieve M L (2 * S) fC
      _ ≤ ((L : ℝ) + ((2 * S : ℕ) : ℝ) ^ 2) * ∑ n ∈ s, (f n) ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
  rw [hsum_idx]
  exact le_trans hCS (mul_le_mul (Real.sqrt_le_sqrt (hLS M_A L_A sA a hsA))
    (Real.sqrt_le_sqrt (hLS M_B L_B sB b hsB)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

open Classical in
/-- Full high-conductor (`R_cut < r ≤ D`) multiplicative large sieve bound for any `0 < e_tau < 1`. -/
theorem highConductors_ls_bound {R_cut D k M_A L_A M_B L_B : ℕ}
    (hR : 1 ≤ R_cut) (hRD : R_cut ≤ D)
    {sA sB : Finset ℕ} (hsA : sA ⊆ Finset.Ico M_A (M_A + L_A))
    (hsB : sB ⊆ Finset.Ico M_B (M_B + L_B))
    (a b : ℕ → ℝ) {e_tau : ℝ} (he0 : 0 < e_tau) (he1 : e_tau < 1) :
    ∑ r ∈ Finset.Ioc R_cut D, (tau r ^ 2 / (Nat.totient r : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
        ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖ ≤
      ((Nat.log 2 D + 1 : ℕ) : ℝ) * WP57.divD 2 e_tau *
        (2 * Real.sqrt (L_A : ℝ) * Real.sqrt (L_B : ℝ) / (R_cut : ℝ) ^ (1 - e_tau) +
          4 * (D : ℝ) ^ e_tau * (Real.sqrt (L_A : ℝ) + Real.sqrt (L_B : ℝ)) +
          8 * (D : ℝ) ^ (1 + e_tau)) *
        Real.sqrt (∑ n ∈ sA, (a n) ^ 2) * Real.sqrt (∑ n ∈ sB, (b n) ^ 2) := by
  set J := Nat.log 2 D + 1
  have hDpos : 0 < D := lt_of_lt_of_le hR hRD
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hRpos : (0 : ℝ) < (R_cut : ℝ) := by exact_mod_cast hR
  have hdivD_pos : 0 < WP57.divD 2 e_tau := divD_pos (by norm_num) he0
  -- Cover `Ioc R_cut D` by dyadic blocks `Ioc (R_cut * 2^j) (2 * (R_cut * 2^j))` for `j < J`
  -- restricted to those with `R_cut * 2^j < D`.
  set blocks := (Finset.range J).filter (fun j => R_cut * 2 ^ j < D)
  have hcov : Finset.Ioc R_cut D ⊆
      blocks.biUnion (fun j => Finset.Ioc (R_cut * 2 ^ j) (2 * (R_cut * 2 ^ j))) := by
    intro r hr
    obtain ⟨hRr, hrD⟩ := Finset.mem_Ioc.mp hr
    have hq_pos : 1 ≤ (r - 1) / R_cut := by
      have : R_cut ≤ r - 1 := by omega
      exact (Nat.le_div_iff_mul_le hR).mpr (by simpa using this)
    set j := Nat.log 2 ((r - 1) / R_cut)
    have hj_le : 2 ^ j ≤ (r - 1) / R_cut := Nat.pow_log_le_self 2 (by omega)
    have hj_lt : (r - 1) / R_cut < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide) _
    have hlo : R_cut * 2 ^ j < r := by
      have h1 : R_cut * 2 ^ j ≤ R_cut * ((r - 1) / R_cut) := Nat.mul_le_mul_left R_cut hj_le
      have h2 : R_cut * ((r - 1) / R_cut) ≤ r - 1 := Nat.mul_div_le (r - 1) R_cut
      omega
    have hhi : r ≤ 2 * (R_cut * 2 ^ j) := by
      have h1 : (r - 1) / R_cut + 1 ≤ 2 ^ (j + 1) := hj_lt
      have h2 : r - 1 < R_cut * ((r - 1) / R_cut + 1) := Nat.lt_mul_div_succ (r - 1) hR
      have h3 : R_cut * ((r - 1) / R_cut + 1) ≤ R_cut * 2 ^ (j + 1) := Nat.mul_le_mul_left R_cut h1
      have h4 : R_cut * 2 ^ (j + 1) = 2 * (R_cut * 2 ^ j) := by ring
      omega
    have hj_ltJ : j < J := by
      have hle : (r - 1) / R_cut ≤ D := le_trans (Nat.div_le_self _ _) (by omega)
      have hlog := Nat.log_mono_right (b := 2) hle
      omega
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_ltJ,
      lt_of_lt_of_le hlo hrD⟩, Finset.mem_Ioc.mpr ⟨hlo, hhi⟩⟩
  let g : ℕ → ℝ := fun r =>
    (tau r ^ 2 / (Nat.totient r : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter (·.IsPrimitive),
        ‖charSum sA a k ψ‖ * ‖charSum sB b k ψ‖
  have hgnn : ∀ r, 0 ≤ g r := fun r => by
    dsimp only [g]
    exact mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hbiUnion_le : ∀ (T : Finset ℕ) (F : ℕ → Finset ℕ),
      ∑ r ∈ T.biUnion F, g r ≤ ∑ j ∈ T, ∑ r ∈ F j, g r := by
    intro T F
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hunion : ∑ r ∈ F a ∪ T.biUnion F, g r ≤ ∑ r ∈ F a, g r + ∑ r ∈ T.biUnion F, g r := by
        have h := Finset.sum_union_inter (s₁ := F a) (s₂ := T.biUnion F) (f := g)
        have hnn : 0 ≤ ∑ r ∈ F a ∩ T.biUnion F, g r := Finset.sum_nonneg fun r _ => hgnn r
        linarith only [h, hnn]
      linarith only [hunion, ih]
  have hsum_cov : ∑ r ∈ Finset.Ioc R_cut D, g r ≤
      ∑ j ∈ blocks, ∑ r ∈ Finset.Ioc (R_cut * 2 ^ j) (2 * (R_cut * 2 ^ j)), g r := by
    calc ∑ r ∈ Finset.Ioc R_cut D, g r
        ≤ ∑ r ∈ blocks.biUnion (fun j => Finset.Ioc (R_cut * 2 ^ j) (2 * (R_cut * 2 ^ j))), g r :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun r _ _ => hgnn r
      _ ≤ ∑ j ∈ blocks, ∑ r ∈ Finset.Ioc (R_cut * 2 ^ j) (2 * (R_cut * 2 ^ j)), g r :=
          hbiUnion_le blocks _
  -- Bound each block `j ∈ blocks`
  set B_val := WP57.divD 2 e_tau *
    (2 * Real.sqrt (L_A : ℝ) * Real.sqrt (L_B : ℝ) / (R_cut : ℝ) ^ (1 - e_tau) +
      4 * (D : ℝ) ^ e_tau * (Real.sqrt (L_A : ℝ) + Real.sqrt (L_B : ℝ)) +
      8 * (D : ℝ) ^ (1 + e_tau)) *
    Real.sqrt (∑ n ∈ sA, (a n) ^ 2) * Real.sqrt (∑ n ∈ sB, (b n) ^ 2)
  have hblock : ∀ j ∈ blocks,
      ∑ r ∈ Finset.Ioc (R_cut * 2 ^ j) (2 * (R_cut * 2 ^ j)), g r ≤ B_val := by
    intro j hj
    have hSD : R_cut * 2 ^ j < D := (Finset.mem_filter.mp hj).2
    set S := R_cut * 2 ^ j
    have hS1 : 1 ≤ S := Nat.mul_pos hR (Nat.pos_of_ne_zero (by positivity))
    have hSgeR : (R_cut : ℝ) ≤ (S : ℝ) := by
      have : R_cut ≤ R_cut * 2 ^ j := Nat.le_mul_of_pos_right _ (by positivity)
      exact_mod_cast this
    have hSleD : (S : ℝ) ≤ (D : ℝ) := by exact_mod_cast hSD.le
    have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS1
    have hdy := dyadic_ls_block_bound (S := S) (k := k) hS1 hsA hsB a b he0
    -- Split the square roots: `√((L + (2S)^2) * S_norm) ≤ (√L + 2S) * √S_norm`
    have hsqrt_split : ∀ (L : ℕ) (S_norm : ℝ), 0 ≤ S_norm →
        Real.sqrt (((L : ℝ) + ((2 * S : ℕ) : ℝ) ^ 2) * S_norm) ≤
          (Real.sqrt (L : ℝ) + 2 * (S : ℝ)) * Real.sqrt S_norm := by
      intro L S_norm hSn
      rw [Real.sqrt_mul (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have h2S : ((2 * S : ℕ) : ℝ) = 2 * (S : ℝ) := by push_cast; ring
      rw [h2S]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hsq : (Real.sqrt (L : ℝ) + 2 * (S : ℝ)) ^ 2 =
          (L : ℝ) + 4 * (S : ℝ) * Real.sqrt (L : ℝ) + (2 * (S : ℝ)) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg L)]; ring
      have hmid : 0 ≤ 4 * (S : ℝ) * Real.sqrt (L : ℝ) := by positivity
      linarith only [hsq, hmid]
    have hSA : 0 ≤ ∑ n ∈ sA, (a n) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hSB : 0 ≤ ∑ n ∈ sB, (b n) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hA := hsqrt_split L_A (∑ n ∈ sA, (a n) ^ 2) hSA
    have hB := hsqrt_split L_B (∑ n ∈ sB, (b n) ^ 2) hSB
    have h2e : (2 : ℝ) ^ e_tau ≤ 2 := by
      calc (2 : ℝ) ^ e_tau ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) he1.le
        _ = 2 := Real.rpow_one 2
    have h2Se : ((2 * S : ℕ) : ℝ) ^ e_tau ≤ 2 * (S : ℝ) ^ e_tau := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hSpos.le]
      exact mul_le_mul_of_nonneg_right h2e (by positivity)
    have hcore : ((2 * S : ℕ) : ℝ) ^ e_tau / (S : ℝ) *
        ((Real.sqrt (L_A : ℝ) + 2 * (S : ℝ)) * (Real.sqrt (L_B : ℝ) + 2 * (S : ℝ))) ≤
        2 * Real.sqrt (L_A : ℝ) * Real.sqrt (L_B : ℝ) / (R_cut : ℝ) ^ (1 - e_tau) +
          4 * (D : ℝ) ^ e_tau * (Real.sqrt (L_A : ℝ) + Real.sqrt (L_B : ℝ)) +
          8 * (D : ℝ) ^ (1 + e_tau) := by
      have h1 : ((2 * S : ℕ) : ℝ) ^ e_tau / (S : ℝ) ≤ 2 * (S : ℝ) ^ e_tau / (S : ℝ) :=
        div_le_div_of_nonneg_right h2Se hSpos.le
      have hexpand : 2 * (S : ℝ) ^ e_tau / (S : ℝ) *
          ((Real.sqrt (L_A : ℝ) + 2 * (S : ℝ)) * (Real.sqrt (L_B : ℝ) + 2 * (S : ℝ))) =
          2 * Real.sqrt (L_A : ℝ) * Real.sqrt (L_B : ℝ) * ((S : ℝ) ^ e_tau / (S : ℝ)) +
            4 * (S : ℝ) ^ e_tau * (Real.sqrt (L_A : ℝ) + Real.sqrt (L_B : ℝ)) +
            8 * ((S : ℝ) ^ e_tau * (S : ℝ)) := by
        field_simp; ring
      have ht1 : (S : ℝ) ^ e_tau / (S : ℝ) ≤ 1 / (R_cut : ℝ) ^ (1 - e_tau) := by
        have heq : (S : ℝ) ^ e_tau / (S : ℝ) = 1 / (S : ℝ) ^ (1 - e_tau) := by
          rw [Real.rpow_sub hSpos, Real.rpow_one, one_div_div]
        rw [heq]
        exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hRpos _)
          (Real.rpow_le_rpow hRpos.le hSgeR (by linarith only [he1]))
      have ht2 : (S : ℝ) ^ e_tau ≤ (D : ℝ) ^ e_tau :=
        Real.rpow_le_rpow hSpos.le hSleD he0.le
      have ht3 : (S : ℝ) ^ e_tau * (S : ℝ) ≤ (D : ℝ) ^ (1 + e_tau) := by
        rw [Real.rpow_add hDR, Real.rpow_one]
        calc (S : ℝ) ^ e_tau * (S : ℝ) = (S : ℝ) * (S : ℝ) ^ e_tau := mul_comm _ _
          _ ≤ (D : ℝ) * (D : ℝ) ^ e_tau := mul_le_mul hSleD ht2 (by positivity) hDR.le
      have hmul1 : ((2 * S : ℕ) : ℝ) ^ e_tau / (S : ℝ) *
          ((Real.sqrt (L_A : ℝ) + 2 * (S : ℝ)) * (Real.sqrt (L_B : ℝ) + 2 * (S : ℝ))) ≤
          2 * (S : ℝ) ^ e_tau / (S : ℝ) *
          ((Real.sqrt (L_A : ℝ) + 2 * (S : ℝ)) * (Real.sqrt (L_B : ℝ) + 2 * (S : ℝ))) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      rw [hexpand] at hmul1
      have hbound1 : 2 * Real.sqrt (L_A : ℝ) * Real.sqrt (L_B : ℝ) * ((S : ℝ) ^ e_tau / (S : ℝ)) ≤
          2 * Real.sqrt (L_A : ℝ) * Real.sqrt (L_B : ℝ) / (R_cut : ℝ) ^ (1 - e_tau) := by
        rw [div_eq_mul_one_div (2 * Real.sqrt (L_A : ℝ) * Real.sqrt (L_B : ℝ))]
        exact mul_le_mul_of_nonneg_left ht1 (by positivity)
      have hbound2 : 4 * (S : ℝ) ^ e_tau * (Real.sqrt (L_A : ℝ) + Real.sqrt (L_B : ℝ)) ≤
          4 * (D : ℝ) ^ e_tau * (Real.sqrt (L_A : ℝ) + Real.sqrt (L_B : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht2 (by norm_num)) (by positivity)
      have hbound3 : 8 * ((S : ℝ) ^ e_tau * (S : ℝ)) ≤ 8 * (D : ℝ) ^ (1 + e_tau) :=
        mul_le_mul_of_nonneg_left ht3 (by norm_num)
      linarith only [hmul1, hbound1, hbound2, hbound3]
    calc ∑ r ∈ Finset.Ioc S (2 * S), g r
        ≤ WP57.divD 2 e_tau * ((2 * S : ℕ) : ℝ) ^ e_tau / (S : ℝ) *
            Real.sqrt (((L_A : ℝ) + ((2 * S : ℕ) : ℝ) ^ 2) * ∑ n ∈ sA, (a n) ^ 2) *
            Real.sqrt (((L_B : ℝ) + ((2 * S : ℕ) : ℝ) ^ 2) * ∑ n ∈ sB, (b n) ^ 2) := hdy
      _ ≤ WP57.divD 2 e_tau * ((2 * S : ℕ) : ℝ) ^ e_tau / (S : ℝ) *
            ((Real.sqrt (L_A : ℝ) + 2 * (S : ℝ)) * Real.sqrt (∑ n ∈ sA, (a n) ^ 2)) *
            ((Real.sqrt (L_B : ℝ) + 2 * (S : ℝ)) * Real.sqrt (∑ n ∈ sB, (b n) ^ 2)) := by
          have hAB := mul_le_mul hA hB (Real.sqrt_nonneg _) (by positivity)
          have hmul := mul_le_mul_of_nonneg_left hAB
            (show 0 ≤ WP57.divD 2 e_tau * ((2 * S : ℕ) : ℝ) ^ e_tau / (S : ℝ) by positivity)
          linarith only [hmul, show WP57.divD 2 e_tau * ((2 * S : ℕ) : ℝ) ^ e_tau / (S : ℝ) *
              (Real.sqrt (((L_A : ℝ) + ((2 * S : ℕ) : ℝ) ^ 2) * ∑ n ∈ sA, (a n) ^ 2) *
               Real.sqrt (((L_B : ℝ) + ((2 * S : ℕ) : ℝ) ^ 2) * ∑ n ∈ sB, (b n) ^ 2)) =
              WP57.divD 2 e_tau * ((2 * S : ℕ) : ℝ) ^ e_tau / (S : ℝ) *
              Real.sqrt (((L_A : ℝ) + ((2 * S : ℕ) : ℝ) ^ 2) * ∑ n ∈ sA, (a n) ^ 2) *
              Real.sqrt (((L_B : ℝ) + ((2 * S : ℕ) : ℝ) ^ 2) * ∑ n ∈ sB, (b n) ^ 2) by ring,
            show WP57.divD 2 e_tau * ((2 * S : ℕ) : ℝ) ^ e_tau / (S : ℝ) *
              (((Real.sqrt (L_A : ℝ) + 2 * (S : ℝ)) * Real.sqrt (∑ n ∈ sA, (a n) ^ 2)) *
               ((Real.sqrt (L_B : ℝ) + 2 * (S : ℝ)) * Real.sqrt (∑ n ∈ sB, (b n) ^ 2))) =
              WP57.divD 2 e_tau * ((2 * S : ℕ) : ℝ) ^ e_tau / (S : ℝ) *
              ((Real.sqrt (L_A : ℝ) + 2 * (S : ℝ)) * Real.sqrt (∑ n ∈ sA, (a n) ^ 2)) *
              ((Real.sqrt (L_B : ℝ) + 2 * (S : ℝ)) * Real.sqrt (∑ n ∈ sB, (b n) ^ 2)) by ring]
      _ = WP57.divD 2 e_tau * (((2 * S : ℕ) : ℝ) ^ e_tau / (S : ℝ) *
            ((Real.sqrt (L_A : ℝ) + 2 * (S : ℝ)) * (Real.sqrt (L_B : ℝ) + 2 * (S : ℝ)))) *
            Real.sqrt (∑ n ∈ sA, (a n) ^ 2) * Real.sqrt (∑ n ∈ sB, (b n) ^ 2) := by ring
      _ ≤ B_val := by
          dsimp only [B_val]
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_left hcore hdivD_pos.le
  have hBnn : 0 ≤ B_val := by dsimp only [B_val]; positivity
  have hcard : (blocks.card : ℝ) ≤ (J : ℝ) := by
    have : blocks.card ≤ (Finset.range J).card := Finset.card_filter_le _ _
    rw [Finset.card_range] at this
    exact_mod_cast this
  calc ∑ r ∈ Finset.Ioc R_cut D, g r
      ≤ ∑ j ∈ blocks, ∑ r ∈ Finset.Ioc (R_cut * 2 ^ j) (2 * (R_cut * 2 ^ j)), g r := hsum_cov
    _ ≤ ∑ _j ∈ blocks, B_val := Finset.sum_le_sum hblock
    _ = (blocks.card : ℝ) * B_val := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (J : ℝ) * B_val := mul_le_mul_of_nonneg_right hcard hBnn
    _ = ((Nat.log 2 D + 1 : ℕ) : ℝ) * WP57.divD 2 e_tau *
          (2 * Real.sqrt (L_A : ℝ) * Real.sqrt (L_B : ℝ) / (R_cut : ℝ) ^ (1 - e_tau) +
            4 * (D : ℝ) ^ e_tau * (Real.sqrt (L_A : ℝ) + Real.sqrt (L_B : ℝ)) +
            8 * (D : ℝ) ^ (1 + e_tau)) *
          Real.sqrt (∑ n ∈ sA, (a n) ^ 2) * Real.sqrt (∑ n ∈ sB, (b n) ^ 2) := by
        dsimp only [B_val, J]; ring

end GoldbachBelowTwo.Distribution.TransferPP
