import GoldbachBelowTwo.Core.Defs

/-!
# The singular factor `C_N` and the normalisation `H_N` (paper §1)

`C_2 = ∏_{ℓ > 2} (1 - 1/(ℓ-1)^2)` (twin-prime constant, as a `tprod` over odd primes),
`C_N = C_2 ∏_{ℓ ∣ N, ℓ > 2} (ℓ-1)/(ℓ-2)`, `H_N = C_N N / (log N)^2`.

We prove `C_2 ≥ 1/2` (whether or not Lean's `tprod` sees the product as multipliable:
every finite partial product is `≥ 1/2` by telescoping), hence `H_N > 0` for `N ≥ 2`.
-/

open Real

namespace GoldbachBelowTwo

/-- The odd primes. -/
def OddPrime : Type := {ℓ : ℕ // ℓ.Prime ∧ 2 < ℓ}

/-- The local factor `1 - 1/(ℓ-1)^2` of the twin-prime constant. -/
noncomputable def twinFactor (ℓ : ℕ) : ℝ := 1 - 1 / ((ℓ : ℝ) - 1) ^ 2

/-- The twin-prime constant `C_2`. -/
noncomputable def C2 : ℝ := ∏' ℓ : OddPrime, twinFactor ℓ.1

/-- The singular factor `C_N`. -/
noncomputable def CN (N : ℕ) : ℝ :=
  C2 * ∏ ℓ ∈ N.primeFactors.filter (fun ℓ => 2 < ℓ), (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) : ℝ)

/-- The normalisation `H_N = C_N N / (log N)^2`. -/
noncomputable def H (N : ℕ) : ℝ := CN N * N / (Real.log N) ^ 2

/-- Telescoping: `∏_{n=2}^{M} (1 - 1/n^2) = (M+1)/(2M)` for `M ≥ 1`. -/
theorem prod_one_sub_inv_sq (M : ℕ) (hM : 1 ≤ M) :
    ∏ n ∈ Finset.Icc 2 M, (1 - 1 / (n : ℝ) ^ 2) = ((M : ℝ) + 1) / (2 * (M : ℝ)) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih]
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    push_cast
    field_simp
    ring

/-- Every finite partial product of `C_2` is at least `1/2`. -/
theorem half_le_finset_prod (s : Finset OddPrime) :
    (1 / 2 : ℝ) ≤ ∏ ℓ ∈ s, twinFactor ℓ.1 := by
  classical
  set t : Finset ℕ := s.image (fun ℓ : OddPrime => ℓ.1 - 1) with ht
  have hinj : Set.InjOn (fun ℓ : OddPrime => ℓ.1 - 1) (s : Set OddPrime) := by
    intro a _ b _ hab
    have ha := a.2.2
    have hb := b.2.2
    simp only at hab
    exact Subtype.ext (by omega)
  have heq : ∏ ℓ ∈ s, twinFactor ℓ.1 = ∏ n ∈ t, (1 - 1 / (n : ℝ) ^ 2) := by
    rw [ht, Finset.prod_image hinj]
    refine Finset.prod_congr rfl (fun ℓ _ => ?_)
    have h3 := ℓ.2.2
    unfold twinFactor
    rw [Nat.cast_sub (by omega)]
    simp
  set M := t.sup id + 1 with hMdef
  have hsub : t ⊆ Finset.Icc 2 M := by
    intro n hn
    have hle : n ≤ t.sup id := Finset.le_sup (f := id) hn
    rw [ht, Finset.mem_image] at hn
    obtain ⟨ℓ, _, rfl⟩ := hn
    have h3 := ℓ.2.2
    rw [Finset.mem_Icc]
    constructor <;> omega
  have hfac : ∀ n ∈ Finset.Icc 2 M, 0 ≤ (1 - 1 / (n : ℝ) ^ 2) ∧ (1 - 1 / (n : ℝ) ^ 2) ≤ 1 := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn.1
    constructor
    · have : 1 / (n : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith
      linarith
    · have : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
      linarith
  have hle : ∏ n ∈ Finset.Icc 2 M, (1 - 1 / (n : ℝ) ^ 2) ≤ ∏ n ∈ t, (1 - 1 / (n : ℝ) ^ 2) := by
    rw [← Finset.prod_sdiff hsub]
    have h1 : ∏ n ∈ Finset.Icc 2 M \ t, (1 - 1 / (n : ℝ) ^ 2) ≤ 1 :=
      Finset.prod_le_one₀ (fun n hn => (hfac n (Finset.sdiff_subset hn)).1)
        (fun n hn => (hfac n (Finset.sdiff_subset hn)).2)
    have h2 : 0 ≤ ∏ n ∈ t, (1 - 1 / (n : ℝ) ^ 2) :=
      Finset.prod_nonneg (fun n hn => (hfac n (hsub hn)).1)
    nlinarith
  rw [heq]
  refine le_trans ?_ hle
  rw [prod_one_sub_inv_sq M (by omega)]
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem half_le_C2 : (1 / 2 : ℝ) ≤ C2 := by
  by_cases h : Multipliable (fun ℓ : OddPrime => twinFactor ℓ.1)
  · exact ge_of_tendsto' h.hasProd (fun s => half_le_finset_prod s)
  · unfold C2
    rw [tprod_eq_one_of_not_multipliable h]
    norm_num

theorem C2_pos : 0 < C2 := by
  have := half_le_C2
  linarith

theorem CN_pos (N : ℕ) : 0 < CN N := by
  unfold CN
  refine mul_pos C2_pos (Finset.prod_pos (fun ℓ hℓ => ?_))
  rw [Finset.mem_filter] at hℓ
  have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.2
  apply div_pos <;> linarith

theorem C2_le_CN (N : ℕ) : C2 ≤ CN N := by
  unfold CN
  have hC := C2_pos
  refine le_mul_of_one_le_right hC.le ?_
  have := Finset.prod_le_prod₀ (s := N.primeFactors.filter (fun ℓ => 2 < ℓ))
    (f := fun _ : ℕ => (1 : ℝ)) (g := fun ℓ : ℕ => (((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2) : ℝ))
    (fun _ _ => zero_le_one) (fun ℓ hℓ => by
      rw [Finset.mem_filter] at hℓ
      have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.2
      rw [le_div_iff₀ (by linarith)]
      linarith)
  simpa using this

theorem H_pos {N : ℕ} (hN : 2 ≤ N) : 0 < H N := by
  unfold H
  have hN' : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hlog : 0 < Real.log N := Real.log_pos hN'
  exact div_pos (mul_pos (CN_pos N) (by linarith)) (pow_pos hlog 2)

end GoldbachBelowTwo
