import GoldbachBelowTwo.Sieve.LargeSieve.AdditiveLargeSieve
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Squarefree

/-!
# Arithmetic large sieve

From the additive large sieve (`additiveLargeSieve_Ico`, `farey_sigma_well_spaced`) we derive the
arithmetic large sieve in the form used in `paper/global-details.tex` ("The lengths and the
weights"): if for each prime `ℓ ≤ Q` the integers of `S` avoid `ω(ℓ) < ℓ` residue classes
`Ω ℓ ⊆ [0, ℓ)`, and `S` lies in `L` consecutive integers, then
`|S| · G(Q) ≤ L + Q²`, `G(Q) = ∑_{q ≤ Q squarefree} ∏_{ℓ ∣ q} ω(ℓ)/(ℓ - ω(ℓ))`.

Main steps:
* `ArithLS.prime_local`: the local inequality at a prime `p` (Parseval + Cauchy–Schwarz);
* `ArithLS.crt_step`: reduced fractions `b/q₁ + c/p` inject into reduced fractions mod `q₁ p`;
* `ArithLS.montgomery_lemma`: Montgomery's lemma
  `h(q) |∑ f|² ≤ ∑_{(a,q)=1} |∑ f(n) e(an/q)|²` for squarefree `q`;
* `arithmeticLargeSieve`, and the paper-shaped `arithmeticLargeSieve_real_interval`.
-/

namespace GoldbachBelowTwo.Sieve

namespace ArithLS

open scoped BigOperators ComplexConjugate
open Finset

/-- `e(x n)` with the same normalisation as `additiveLargeSieve_Ico`. -/
noncomputable def ee (x : ℝ) (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x * n)

lemma ee_add (x y : ℝ) (n : ℕ) : ee (x + y) n = ee x n * ee y n := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ee_int (k : ℤ) (n : ℕ) : ee k n = 1 := by
  unfold ee
  have : (2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) * (n : ℂ)) = ((k * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

lemma ee_add_int (x : ℝ) (k : ℤ) (n : ℕ) : ee (x + k) n = ee x n := by
  rw [ee_add, ee_int, mul_one]

lemma ee_zero (n : ℕ) : ee 0 n = 1 := by simp [ee]

lemma norm_ee (x : ℝ) (n : ℕ) : ‖ee x n‖ = 1 := by
  unfold ee
  rw [Complex.norm_exp]
  simp

lemma ee_mul_conj (x : ℝ) (n : ℕ) : ee x n * conj (ee x n) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ee]; simp

/-- `e(c n / p)` depends only on `n mod p`. -/
lemma ee_div_mod (c p n : ℕ) (hp : 0 < p) :
    ee ((c : ℝ) / p) n = ee ((c : ℝ) / p) (n % p) := by
  unfold ee
  have hn : (n : ℂ) = ((n % p : ℕ) : ℂ) + (p : ℂ) * ((n / p : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div n p).symm
  rw [hn, mul_add, Complex.exp_add]
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  generalize n / p = m
  have : 2 * Real.pi * Complex.I * (((c : ℝ) / p : ℝ) : ℂ) * ((p : ℂ) * (m : ℂ))
      = ((c * m : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp
  rw [this, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Orthogonality of additive characters modulo `p`. -/
lemma sum_ee_orth (p r s : ℕ) (hr : r < p) (hs : s < p) :
    ∑ c ∈ range p, ee ((c : ℝ) / p) r * conj (ee ((c : ℝ) / p) s) = if r = s then (p : ℂ) else 0 := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hr
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((r : ℝ) - s) / p))
  have hterm : ∀ c : ℕ, ee ((c : ℝ) / p) r * conj (ee ((c : ℝ) / p) s) = w ^ c := by
    intro c
    unfold ee
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_nat_mul]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast, map_ofNat]
    push_cast; ring
  simp_rw [hterm]
  split_ifs with hrs
  · subst hrs; simp [w]
  · have hw1 : w ≠ 1 := by
      intro h
      rcases Complex.exp_eq_one_iff.mp h with ⟨k, hk⟩
      have hk' : (((r : ℝ) - s) / p : ℂ) = k := by
        have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        apply mul_left_cancel₀ h2
        rw [hk]; ring
      have hk'' : ((r : ℝ) - s) / p = k := by exact_mod_cast hk'
      have hk3 : (r : ℝ) - s = k * p := by field_simp at hk''; linarith
      have hk4 : (r : ℤ) - s = k * p := by exact_mod_cast hk3
      rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
      · have : k * (p : ℤ) ≤ -p := by nlinarith
        omega
      · subst hk0; simp at hk4; omega
      · have : (p : ℤ) ≤ k * p := by nlinarith
        omega
    rw [geom_sum_eq hw1]
    have : w ^ p = 1 := by
      rw [← Complex.exp_nat_mul]
      have : (p : ℂ) * (2 * Real.pi * Complex.I * (((r : ℝ) - s) / p : ℂ)) =
          (((r : ℤ) - s : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
        field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [this]; simp


/-- The exponential sum `∑_{n ∈ T} f(n) e(x n)`. -/
noncomputable def expSum (T : Finset ℕ) (f : ℕ → ℂ) (x : ℝ) : ℂ := ∑ n ∈ T, f n * ee x n

/-- Residue-class mass `∑_{n ∈ T, n ≡ r (p)} f(n)`. -/
noncomputable def resMass (T : Finset ℕ) (f : ℕ → ℂ) (p r : ℕ) : ℂ :=
  ∑ n ∈ T with n % p = r, f n

lemma expSum_eq_resMass (T : Finset ℕ) (f : ℕ → ℂ) (p c : ℕ) (hp : 0 < p) :
    expSum T f ((c : ℝ) / p) = ∑ r ∈ range p, resMass T f p r * ee ((c : ℝ) / p) r := by
  unfold expSum resMass
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n % p) (t := range p)
    (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hp))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [(Finset.mem_filter.mp hn).2.symm, ee_div_mod c p n hp]

lemma norm_sq_eq_mul_conj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Parseval for the discrete Fourier transform modulo `p`. -/
lemma parseval_mod (p : ℕ) (A : ℕ → ℂ) :
    ∑ c ∈ range p, ‖∑ r ∈ range p, A r * ee ((c : ℝ) / p) r‖ ^ 2 =
      (p : ℝ) * ∑ r ∈ range p, ‖A r‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  simp_rw [norm_sq_eq_mul_conj, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  have : ∀ c ∈ range p, ∀ r ∈ range p, ∀ s ∈ range p,
      A r * ee ((c : ℝ) / p) r * (conj (A s) * conj (ee ((c : ℝ) / p) s)) =
        A r * conj (A s) * (ee ((c : ℝ) / p) r * conj (ee ((c : ℝ) / p) s)) := by
    intros; ring
  rw [Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun r hr =>
    Finset.sum_congr rfl fun s hs => this c hc r hr s hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun s hs => by
    rw [sum_ee_orth p r s (Finset.mem_range.mp hr) (Finset.mem_range.mp hs)]]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq]
  simp [hr]; ring


lemma filter_not_coprime_range_prime {p : ℕ} (hp : p.Prime) :
    (range p).filter (fun c => ¬ Nat.Coprime c p) = {0} := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  constructor
  · rintro ⟨hc, hcop⟩
    by_contra h0
    apply hcop
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    exact h0 (Nat.eq_zero_of_dvd_of_lt hd hc)
  · rintro rfl
    refine ⟨hp.pos, ?_⟩
    rw [Nat.coprime_zero_left]
    exact hp.one_lt.ne'

/-- **Local (prime) step of Montgomery's lemma**, for arbitrary complex coefficients
supported off the forbidden classes `Ω` modulo the prime `p`:
`ω/(p-ω) · |∑ f|² ≤ ∑_{c=1}^{p-1} |∑ f(n) e(cn/p)|²`. -/
lemma prime_local {p : ℕ} (hp : p.Prime) (Ω : Finset ℕ) (hΩ : Ω ⊆ range p) (hω : Ω.card < p)
    (T : Finset ℕ) (f : ℕ → ℂ) (hf : ∀ n ∈ T, n % p ∈ Ω → f n = 0) :
    (Ω.card : ℝ) / ((p : ℝ) - Ω.card) * ‖∑ n ∈ T, f n‖ ^ 2 ≤
      ∑ c ∈ (range p).filter (fun c => Nat.Coprime c p), ‖expSum T f ((c : ℝ) / p)‖ ^ 2 := by
  have hp0 : 0 < p := hp.pos
  set A : ℕ → ℂ := fun r => resMass T f p r with hA
  -- total mass as a sum over admissible classes
  have htot : ∑ n ∈ T, f n = ∑ r ∈ range p \ Ω, A r := by
    have h1 : ∑ n ∈ T, f n = ∑ r ∈ range p, A r := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun n => n % p) (t := range p)
        (fun n _ => Finset.mem_range.mpr (Nat.mod_lt n hp0))]
      rfl
    have h2 : ∑ r ∈ Ω, A r = 0 := by
      refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun n hn => ?_
      obtain ⟨hnT, hnr⟩ := Finset.mem_filter.mp hn
      exact hf n hnT (hnr ▸ hr)
    rw [h1, ← Finset.sum_sdiff hΩ, h2, add_zero]
  set X : ℝ := ‖∑ n ∈ T, f n‖ ^ 2 with hX
  set Sg : ℝ := ∑ r ∈ range p, ‖A r‖ ^ 2 with hSg
  have hcard : ((range p \ Ω).card : ℝ) = (p : ℝ) - Ω.card := by
    rw [Finset.card_sdiff_of_subset hΩ, Finset.card_range, Nat.cast_sub (by
      simpa using Finset.card_le_card hΩ)]
  have hCS : X ≤ ((p : ℝ) - Ω.card) * Sg := by
    rw [hX, htot]
    calc ‖∑ r ∈ range p \ Ω, A r‖ ^ 2 ≤ (∑ r ∈ range p \ Ω, ‖A r‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ ((range p \ Ω).card : ℝ) * ∑ r ∈ range p \ Ω, ‖A r‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ ((p : ℝ) - Ω.card) * Sg := by
          rw [hcard]
          apply mul_le_mul_of_nonneg_left
          · exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              (fun _ _ _ => sq_nonneg _)
          · have : (Ω.card : ℝ) < p := by exact_mod_cast hω
            linarith
  have hpars : ∑ c ∈ range p, ‖expSum T f ((c : ℝ) / p)‖ ^ 2 = (p : ℝ) * Sg := by
    rw [hSg, ← parseval_mod p A]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [expSum_eq_resMass T f p c hp0]
  have hsplit : ∑ c ∈ range p, ‖expSum T f ((c : ℝ) / p)‖ ^ 2 =
      ∑ c ∈ (range p).filter (fun c => Nat.Coprime c p), ‖expSum T f ((c : ℝ) / p)‖ ^ 2 + X := by
    rw [← Finset.sum_filter_add_sum_filter_not (range p) (fun c => Nat.Coprime c p),
      filter_not_coprime_range_prime hp, Finset.sum_singleton]
    congr 1
    simp [expSum, ee_zero, hX]
  have hωp : (0 : ℝ) < (p : ℝ) - Ω.card := by
    have : (Ω.card : ℝ) < p := by exact_mod_cast hω
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hωp]
  have hX0 : 0 ≤ X := sq_nonneg _
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp0
  nlinarith

/-- `∑_{a mod q, (a,q)=1} |∑_{n∈T} f(n) e(an/q)|²`. -/
noncomputable def reducedSum (T : Finset ℕ) (f : ℕ → ℂ) (q : ℕ) : ℝ :=
  ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), ‖expSum T f ((a : ℝ) / q)‖ ^ 2

lemma reducedSum_nonneg (T : Finset ℕ) (f : ℕ → ℂ) (q : ℕ) : 0 ≤ reducedSum T f q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma coprime_mod_of_dvd {x q₁ q : ℕ} (hx : Nat.Coprime x q₁) (hd : q₁ ∣ q) :
    Nat.Coprime (x % q) q₁ := by
  obtain ⟨t, rfl⟩ := hd
  rw [← Nat.coprime_add_mul_left_left (x % (q₁ * t)) q₁ (t * (x / (q₁ * t)))]
  rwa [← mul_assoc, Nat.mod_add_div]

lemma expSum_twist (T : Finset ℕ) (f : ℕ → ℂ) (x y : ℝ) :
    expSum T (fun n => f n * ee x n) y = expSum T f (x + y) := by
  unfold expSum
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ee_add, mul_assoc]

lemma expSum_add_int (T : Finset ℕ) (f : ℕ → ℂ) (x : ℝ) (k : ℤ) :
    expSum T f (x + k) = expSum T f x := by
  unfold expSum
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ee_add_int]

/-- CRT step: reduced fractions `b/q₁ + c/p` inject into reduced fractions mod `q₁ p`. -/
lemma crt_step {q₁ p : ℕ} (hq₁ : 0 < q₁) (hp : p.Prime) (hcop : Nat.Coprime q₁ p)
    (T : Finset ℕ) (f : ℕ → ℂ) :
    ∑ b ∈ (range q₁).filter (fun b => Nat.Coprime b q₁),
      ∑ c ∈ (range p).filter (fun c => Nat.Coprime c p),
        ‖expSum T (fun n => f n * ee ((b : ℝ) / q₁) n) ((c : ℝ) / p)‖ ^ 2 ≤
      reducedSum T f (q₁ * p) := by
  have hp0 : 0 < p := hp.pos
  have hq : 0 < q₁ * p := Nat.mul_pos hq₁ hp0
  set s := ((range q₁).filter (fun b => Nat.Coprime b q₁)) ×ˢ
    ((range p).filter (fun c => Nat.Coprime c p))
  set φ : ℕ × ℕ → ℕ := fun bc => (bc.1 * p + bc.2 * q₁) % (q₁ * p)
  set g : ℕ → ℝ := fun a => ‖expSum T f ((a : ℝ) / ((q₁ * p : ℕ) : ℝ))‖ ^ 2
  have hval : ∀ bc ∈ s, ‖expSum T (fun n => f n * ee ((bc.1 : ℝ) / q₁) n) ((bc.2 : ℝ) / p)‖ ^ 2
      = g (φ bc) := by
    rintro ⟨b, c⟩ _
    simp only [g, φ]
    rw [expSum_twist]
    set k := (b * p + c * q₁) / (q₁ * p)
    have hdiv := Nat.mod_add_div (b * p + c * q₁) (q₁ * p)
    have hreal : (((b * p + c * q₁) % (q₁ * p) : ℕ) : ℝ) / ((q₁ * p : ℕ) : ℝ) =
        ((b : ℝ) / q₁ + (c : ℝ) / p) + ((-(k : ℤ) : ℤ) : ℝ) := by
      have h1 : (((b * p + c * q₁) % (q₁ * p) : ℕ) : ℝ) =
          (b : ℝ) * p + c * q₁ - (q₁ * p : ℝ) * k := by
        have : ((b * p + c * q₁ : ℕ) : ℝ) = (((b * p + c * q₁) % (q₁ * p) : ℕ) : ℝ) +
            ((q₁ * p * k : ℕ) : ℝ) := by rw [← Nat.cast_add, hdiv]
        push_cast at this ⊢; linarith
      rw [h1]
      have : (q₁ : ℝ) ≠ 0 := by exact_mod_cast hq₁.ne'
      have : (p : ℝ) ≠ 0 := by exact_mod_cast hp0.ne'
      push_cast
      field_simp
      ring
    rw [hreal, expSum_add_int]
  have hinj : Set.InjOn φ s := by
    rintro ⟨b, c⟩ hbc ⟨b', c'⟩ hbc' heq
    simp only [s, Finset.coe_product, Set.mem_prod, Finset.coe_filter, Finset.mem_range,
      Set.mem_ofPred_eq] at hbc hbc'
    simp only [φ] at heq
    have hmodp : (b * p + c * q₁) % p = (b' * p + c' * q₁) % p := by
      rw [← Nat.mod_mod_of_dvd _ (Dvd.intro_left q₁ rfl), heq, Nat.mod_mod_of_dvd _ (Dvd.intro_left q₁ rfl)]
    have hmodq : (b * p + c * q₁) % q₁ = (b' * p + c' * q₁) % q₁ := by
      rw [← Nat.mod_mod_of_dvd _ (Dvd.intro p rfl), heq, Nat.mod_mod_of_dvd _ (Dvd.intro p rfl)]
    rw [mul_comm b p, mul_comm b' p, Nat.mul_add_mod, Nat.mul_add_mod] at hmodp
    rw [mul_comm c q₁, mul_comm c' q₁, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at hmodq
    have hc : c = c' := by
      have := Nat.ModEq.cancel_right_of_coprime (c := q₁) (m := p) (a := c) (b := c')
        (Nat.Coprime.symm hcop) hmodp
      rw [Nat.ModEq, Nat.mod_eq_of_lt hbc.2.1, Nat.mod_eq_of_lt hbc'.2.1] at this
      exact this
    have hb : b = b' := by
      have := Nat.ModEq.cancel_right_of_coprime (c := p) (m := q₁) (a := b) (b := b')
        hcop hmodq
      rw [Nat.ModEq, Nat.mod_eq_of_lt hbc.1.1, Nat.mod_eq_of_lt hbc'.1.1] at this
      exact this
    rw [hb, hc]
  have hmaps : ∀ bc ∈ s, φ bc ∈ (range (q₁ * p)).filter (fun a => Nat.Coprime a (q₁ * p)) := by
    rintro ⟨b, c⟩ hbc
    simp only [s, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hbc
    simp only [φ, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ hq, Nat.Coprime.mul_right ?_ ?_⟩
    · apply coprime_mod_of_dvd _ (Dvd.intro p rfl)
      rw [mul_comm c q₁, Nat.coprime_add_mul_left_left]
      exact Nat.Coprime.mul_left hbc.1.2 hcop.symm
    · apply coprime_mod_of_dvd _ (Dvd.intro_left q₁ rfl)
      rw [mul_comm b p, add_comm, Nat.coprime_add_mul_left_left]
      exact Nat.Coprime.mul_left hbc.2.2 hcop
  rw [← Finset.sum_product']
  calc ∑ bc ∈ s, ‖expSum T (fun n => f n * ee ((bc.1 : ℝ) / q₁) n) ((bc.2 : ℝ) / p)‖ ^ 2
      = ∑ bc ∈ s, g (φ bc) := Finset.sum_congr rfl hval
    _ = ∑ a ∈ s.image φ, g a := (Finset.sum_image hinj).symm
    _ ≤ ∑ a ∈ (range (q₁ * p)).filter (fun a => Nat.Coprime a (q₁ * p)), g a := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro a ha
          obtain ⟨bc, hbc, rfl⟩ := Finset.mem_image.mp ha
          exact hmaps bc hbc
        · intros; exact sq_nonneg _
    _ = reducedSum T f (q₁ * p) := by
        unfold reducedSum; rfl

/-- Local density `ω(ℓ)/(ℓ - ω(ℓ))`. -/
noncomputable def localWeight (Ω : ℕ → Finset ℕ) (ℓ : ℕ) : ℝ :=
  ((Ω ℓ).card : ℝ) / ((ℓ : ℝ) - (Ω ℓ).card)

/-- `h(q) = ∏_{ℓ ∣ q} ω(ℓ)/(ℓ - ω(ℓ))`. -/
noncomputable def hWeight (Ω : ℕ → Finset ℕ) (q : ℕ) : ℝ :=
  ∏ ℓ ∈ q.primeFactors, localWeight Ω ℓ

lemma localWeight_nonneg (Ω : ℕ → Finset ℕ) {ℓ : ℕ} (h : (Ω ℓ).card < ℓ) :
    0 ≤ localWeight Ω ℓ := by
  unfold localWeight
  have : ((Ω ℓ).card : ℝ) < ℓ := by exact_mod_cast h
  exact div_nonneg (by positivity) (by linarith)

/-- **Montgomery's lemma** (for arbitrary complex coefficients supported on the sifted set):
for squarefree `q`, if `f(n) = 0` whenever `n mod ℓ ∈ Ω ℓ` for some prime `ℓ ∣ q`, then
`h(q) |∑ f|² ≤ ∑_{(a,q)=1} |∑ f(n) e(an/q)|²`. -/
theorem montgomery_lemma (Ω : ℕ → Finset ℕ) (T : Finset ℕ) :
    ∀ (q : ℕ), Squarefree q →
      (∀ ℓ, ℓ.Prime → ℓ ∣ q → Ω ℓ ⊆ range ℓ ∧ (Ω ℓ).card < ℓ) →
      ∀ f : ℕ → ℂ, (∀ n ∈ T, ∀ ℓ, ℓ.Prime → ℓ ∣ q → n % ℓ ∈ Ω ℓ → f n = 0) →
      hWeight Ω q * ‖∑ n ∈ T, f n‖ ^ 2 ≤ reducedSum T f q := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro hsq hΩ f hf
  have hq0 : q ≠ 0 := hsq.ne_zero
  by_cases hq1 : q = 1
  · subst hq1
    simp [hWeight, reducedSum, expSum, ee_zero]
  set p := q.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime hq1
  set q₁ := q / p with hq₁def
  have hq : q = q₁ * p := (Nat.div_mul_cancel (Nat.minFac_dvd q)).symm
  have hq₁0 : 0 < q₁ := Nat.pos_of_ne_zero (by
    intro h; rw [h, zero_mul] at hq; exact hq0 hq)
  have hpq₁ : ¬ p ∣ q₁ := by
    intro hd
    have : p * p ∣ q := hq ▸ Nat.mul_dvd_mul_right hd p
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p this))
  have hcop : Nat.Coprime q₁ p := (hp.coprime_iff_not_dvd.mpr hpq₁).symm
  have hq₁lt : q₁ < q := by
    rw [hq]; exact lt_mul_of_one_lt_right hq₁0 hp.one_lt
  have hsq₁ : Squarefree q₁ := Squarefree.of_mul_left (hq ▸ hsq)
  have hdvd₁ : ∀ ℓ, ℓ ∣ q₁ → ℓ ∣ q := fun ℓ h => hq ▸ Dvd.dvd.mul_right h p
  have hdvdp : p ∣ q := hq ▸ Dvd.intro_left q₁ rfl
  -- multiplicativity of the weight
  have hW : hWeight Ω q = hWeight Ω q₁ * localWeight Ω p := by
    unfold hWeight
    rw [hq, Nat.primeFactors_mul hq₁0.ne' hp.ne_zero, hp.primeFactors,
      Finset.prod_union, Finset.prod_singleton]
    rw [Finset.disjoint_singleton_right]
    intro hmem
    exact hpq₁ (Nat.dvd_of_mem_primeFactors hmem)
  obtain ⟨hΩp, hωp⟩ := hΩ p hp hdvdp
  have hwp : 0 ≤ localWeight Ω p := localWeight_nonneg Ω hωp
  -- the twisted coefficients stay supported on the sifted set modulo `p`
  have hloc : ∀ b, localWeight Ω p * ‖expSum T f ((b : ℝ) / q₁)‖ ^ 2 ≤
      ∑ c ∈ (range p).filter (fun c => Nat.Coprime c p),
        ‖expSum T (fun n => f n * ee ((b : ℝ) / q₁) n) ((c : ℝ) / p)‖ ^ 2 := by
    intro b
    have := prime_local hp (Ω p) hΩp hωp T (fun n => f n * ee ((b : ℝ) / q₁) n)
      (fun n hn hnΩ => by rw [hf n hn p hp hdvdp hnΩ, zero_mul])
    exact this
  have ih₁ := ih q₁ hq₁lt hsq₁ (fun ℓ hℓ hd => hΩ ℓ hℓ (hdvd₁ ℓ hd)) f
    (fun n hn ℓ hℓ hd => hf n hn ℓ hℓ (hdvd₁ ℓ hd))
  calc hWeight Ω q * ‖∑ n ∈ T, f n‖ ^ 2
      = localWeight Ω p * (hWeight Ω q₁ * ‖∑ n ∈ T, f n‖ ^ 2) := by rw [hW]; ring
    _ ≤ localWeight Ω p * reducedSum T f q₁ := mul_le_mul_of_nonneg_left ih₁ hwp
    _ = ∑ b ∈ (range q₁).filter (fun b => Nat.Coprime b q₁),
          localWeight Ω p * ‖expSum T f ((b : ℝ) / q₁)‖ ^ 2 := by
        unfold reducedSum; rw [Finset.mul_sum]
    _ ≤ ∑ b ∈ (range q₁).filter (fun b => Nat.Coprime b q₁),
          ∑ c ∈ (range p).filter (fun c => Nat.Coprime c p),
            ‖expSum T (fun n => f n * ee ((b : ℝ) / q₁) n) ((c : ℝ) / p)‖ ^ 2 :=
        Finset.sum_le_sum fun b _ => hloc b
    _ ≤ reducedSum T f (q₁ * p) := crt_step hq₁0 hp hcop T f
    _ = reducedSum T f q := by rw [← hq]

lemma reducedSum_le_units (T : Finset ℕ) (f : ℕ → ℂ) (q : ℕ) :
    reducedSum T f (q + 1) ≤
      ∑ u : (ZMod (q + 1))ˣ, ‖expSum T f ((u.val.val : ℝ) / ((q + 1 : ℕ) : ℝ))‖ ^ 2 := by
  set g : ℕ → ℝ := fun a => ‖expSum T f ((a : ℝ) / ((q + 1 : ℕ) : ℝ))‖ ^ 2
  have hinj : Set.InjOn (fun u : (ZMod (q + 1))ˣ => u.val.val) ↑(Finset.univ : Finset (ZMod (q + 1))ˣ) := by
    intro u _ v _ h
    exact Units.ext (ZMod.val_injective _ h)
  calc reducedSum T f (q + 1)
      = ∑ a ∈ (range (q + 1)).filter (fun a => Nat.Coprime a (q + 1)), g a := rfl
    _ ≤ ∑ a ∈ (Finset.univ : Finset (ZMod (q + 1))ˣ).image (fun u => u.val.val), g a := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro a ha
          obtain ⟨har, hac⟩ := Finset.mem_filter.mp ha
          refine Finset.mem_image.mpr ⟨ZMod.unitOfCoprime a hac, Finset.mem_univ _, ?_⟩
          simp only [ZMod.coe_unitOfCoprime, ZMod.val_natCast]
          exact Nat.mod_eq_of_lt (Finset.mem_range.mp har)
        · intros; exact sq_nonneg _
    _ = ∑ u : (ZMod (q + 1))ˣ, g u.val.val := Finset.sum_image hinj

/-- The large-sieve denominator `G(Q) = ∑_{q ≤ Q, q squarefree} ∏_{ℓ ∣ q} ω(ℓ)/(ℓ - ω(ℓ))`. -/
noncomputable def sieveDenom (Ω : ℕ → Finset ℕ) (Q : ℕ) : ℝ :=
  ∑ q ∈ (Icc 1 Q).filter Squarefree, hWeight Ω q

end ArithLS

open ArithLS in
/-- **Arithmetic large sieve** (Montgomery; Montgomery–Vaughan, Thm. 1 with (1.4), (2.7)).
Let `Ω ℓ ⊆ [0, ℓ)` be sets of forbidden residues with `ω(ℓ) = |Ω ℓ| < ℓ` for every prime
`ℓ ≤ Q`.  If `S` is a set of integers from the `L` consecutive integers `M, …, M+L-1` that
avoid all forbidden classes, then `|S| · G(Q) ≤ L + Q²`, i.e. `|S| ≤ (L + Q²)/G(Q)`.
(Montgomery–Vaughan's sharp form has `N - 1 + Q²` with `N = L`; the large sieve available here,
`additiveLargeSieve_Ico`, gives the constant `L + δ⁻¹`, hence `L + Q²`.  Since an interval of real
length `H` contains at most `H + 1` integers this is exactly the paper's `(H + 1 + Q²)/G(Q)`,
see `arithmeticLargeSieve_real_interval`.) -/
theorem arithmeticLargeSieve (M L Q : ℕ) (Ω : ℕ → Finset ℕ)
    (hΩ : ∀ ℓ, ℓ.Prime → ℓ ≤ Q → Ω ℓ ⊆ Finset.range ℓ ∧ (Ω ℓ).card < ℓ)
    (S : Finset ℕ) (hS : S ⊆ Finset.Ico M (M + L))
    (hsift : ∀ n ∈ S, ∀ ℓ, ℓ.Prime → ℓ ≤ Q → n % ℓ ∉ Ω ℓ) :
    (S.card : ℝ) * sieveDenom Ω Q ≤ L + (Q : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos Q with hQ0 | hQ
  · subst hQ0
    simp only [sieveDenom]
    simp
  set T := Finset.Ico M (M + L)
  set a : ℕ → ℂ := fun n => if n ∈ S then 1 else 0 with ha
  set Z : ℝ := (S.card : ℝ)
  have hsumA : ∑ n ∈ T, a n = (S.card : ℂ) := by
    simp only [a, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hsumA2 : ∑ n ∈ T, ‖a n‖ ^ 2 = Z := by
    have : ∀ n, ‖a n‖ ^ 2 = if n ∈ S then (1 : ℝ) else 0 := by
      intro n; by_cases h : n ∈ S <;> simp [a, h]
    simp only [this, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hS, Finset.sum_const,
      nsmul_eq_mul, mul_one, Z]
  have hnormA : ‖∑ n ∈ T, a n‖ ^ 2 = Z ^ 2 := by
    rw [hsumA, Complex.norm_natCast]
  -- Montgomery's lemma for each squarefree `q ≤ Q`
  have hloc : ∀ q ∈ (Finset.Icc 1 Q).filter Squarefree, hWeight Ω q * Z ^ 2 ≤ reducedSum T a q := by
    intro q hq
    obtain ⟨hqI, hsq⟩ := Finset.mem_filter.mp hq
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp hqI).2
    have hle : ∀ ℓ, ℓ ∣ q → ℓ ≤ Q := fun ℓ hd => (Nat.le_of_dvd hsq.ne_zero.bot_lt hd).trans hqQ
    rw [← hnormA]
    refine montgomery_lemma Ω T q hsq (fun ℓ hℓ hd => hΩ ℓ hℓ (hle ℓ hd)) a ?_
    intro n _ ℓ hℓ hd hnΩ
    by_cases hnS : n ∈ S
    · exact absurd hnΩ (hsift n hnS ℓ hℓ (hle ℓ hd))
    · simp [a, hnS]
  have hG : sieveDenom Ω Q * Z ^ 2 ≤ ∑ q ∈ Finset.Icc 1 Q, reducedSum T a q := by
    unfold sieveDenom
    rw [Finset.sum_mul]
    calc ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, hWeight Ω q * Z ^ 2
        ≤ ∑ q ∈ (Finset.Icc 1 Q).filter Squarefree, reducedSum T a q := Finset.sum_le_sum hloc
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, reducedSum T a q :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun q _ _ => reducedSum_nonneg T a q)
  have hshift : ∑ q ∈ Finset.Icc 1 Q, reducedSum T a q = ∑ i ∈ Finset.range Q, reducedSum T a (i + 1) := by
    refine Finset.sum_nbij' (fun q => q - 1) (fun i => i + 1) ?_ ?_ ?_ ?_ ?_
    all_goals intro q hq
    all_goals simp only [Finset.mem_Icc, Finset.mem_range] at hq ⊢
    · omega
    · omega
    · omega
    · omega
    · congr 1; omega
  have hfarey : ∑ i ∈ Finset.range Q, reducedSum T a (i + 1) ≤
      ∑ p : (Σ q : Fin Q, (ZMod (q.1 + 1))ˣ),
        ‖∑ n ∈ T, a n * Complex.exp (2 * Real.pi * Complex.I * (fareyPoint p : ℝ) * n)‖ ^ 2 := by
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun i => reducedSum T a (i + 1)) Q]
    exact Finset.sum_le_sum fun i _ => reducedSum_le_units T a i.1
  have hQr : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith
  have hLS := additiveLargeSieve_Ico (δ := ((Q : ℝ) ^ 2)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ hQr) (x := fareyPoint) (fun p₁ p₂ hne m => farey_sigma_well_spaced p₁ p₂ hne m) M L a
  rw [inv_inv, hsumA2] at hLS
  have hmain : sieveDenom Ω Q * Z ^ 2 ≤ ((L : ℝ) + (Q : ℝ) ^ 2) * Z :=
    calc sieveDenom Ω Q * Z ^ 2 ≤ ∑ q ∈ Finset.Icc 1 Q, reducedSum T a q := hG
      _ = ∑ i ∈ Finset.range Q, reducedSum T a (i + 1) := hshift
      _ ≤ _ := hfarey
      _ ≤ _ := hLS
  rcases Nat.eq_zero_or_pos S.card with hZ | hZ
  · have hZ0 : Z = 0 := by simp only [Z, hZ, Nat.cast_zero]
    rw [hZ0, zero_mul]; positivity
  · have hZpos : (0 : ℝ) < Z := by simp only [Z]; exact_mod_cast hZ
    have : (Z * sieveDenom Ω Q) * Z ≤ ((L : ℝ) + (Q : ℝ) ^ 2) * Z := by
      calc (Z * sieveDenom Ω Q) * Z = sieveDenom Ω Q * Z ^ 2 := by ring
        _ ≤ _ := hmain
    exact le_of_mul_le_mul_right this hZpos


end GoldbachBelowTwo.Sieve

namespace GoldbachBelowTwo.Sieve

open ArithLS

/-- Division form: `|S| ≤ (L + Q²)/G(Q)` whenever `G(Q) > 0`. -/
theorem arithmeticLargeSieve_div (M L Q : ℕ) (Ω : ℕ → Finset ℕ)
    (hΩ : ∀ ℓ, ℓ.Prime → ℓ ≤ Q → Ω ℓ ⊆ Finset.range ℓ ∧ (Ω ℓ).card < ℓ)
    (S : Finset ℕ) (hS : S ⊆ Finset.Ico M (M + L))
    (hsift : ∀ n ∈ S, ∀ ℓ, ℓ.Prime → ℓ ≤ Q → n % ℓ ∉ Ω ℓ)
    (hG : 0 < sieveDenom Ω Q) :
    (S.card : ℝ) ≤ ((L : ℝ) + (Q : ℝ) ^ 2) / sieveDenom Ω Q := by
  rw [le_div_iff₀ hG]
  exact arithmeticLargeSieve M L Q Ω hΩ S hS hsift

/-- The full sifted set of an interval, `{n ∈ [M, M+L) : n mod ℓ ∉ Ω ℓ for all primes ℓ ≤ Q}`. -/
noncomputable def siftedSet (M L Q : ℕ) (Ω : ℕ → Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico M (M + L)).filter (fun n => ∀ ℓ, ℓ.Prime → ℓ ≤ Q → n % ℓ ∉ Ω ℓ)

theorem arithmeticLargeSieve_siftedSet (M L Q : ℕ) (Ω : ℕ → Finset ℕ)
    (hΩ : ∀ ℓ, ℓ.Prime → ℓ ≤ Q → Ω ℓ ⊆ Finset.range ℓ ∧ (Ω ℓ).card < ℓ) :
    ((siftedSet M L Q Ω).card : ℝ) * sieveDenom Ω Q ≤ L + (Q : ℝ) ^ 2 := by
  classical
  refine arithmeticLargeSieve M L Q Ω hΩ _ ?_ ?_
  · unfold siftedSet; convert Finset.filter_subset _ _
  · intro n hn
    unfold siftedSet at hn
    convert (Finset.mem_filter.mp hn).2

lemma sieveDenom_nonneg (Ω : ℕ → Finset ℕ) (Q : ℕ)
    (hΩ : ∀ ℓ, ℓ.Prime → ℓ ≤ Q → (Ω ℓ).card < ℓ) : 0 ≤ sieveDenom Ω Q := by
  unfold sieveDenom hWeight
  refine Finset.sum_nonneg fun q hq => Finset.prod_nonneg fun ℓ hℓ => ?_
  have hqQ : q ≤ Q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
  have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1; omega
  exact localWeight_nonneg Ω (hΩ ℓ (Nat.prime_of_mem_primeFactors hℓ)
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) (Nat.dvd_of_mem_primeFactors hℓ)).trans hqQ))

/-- **Paper form** (global-details, "The lengths and the weights"): survivors lying in a real
interval `[X, X + H]` of length `H ≥ 0` number at most `(H + 1 + Q²)/G(Q)`; stated
multiplicatively, `|S| · G(Q) ≤ H + 1 + Q²`. -/
theorem arithmeticLargeSieve_real_interval (X H : ℝ) (hH : 0 ≤ H) (Q : ℕ) (Ω : ℕ → Finset ℕ)
    (hΩ : ∀ ℓ, ℓ.Prime → ℓ ≤ Q → Ω ℓ ⊆ Finset.range ℓ ∧ (Ω ℓ).card < ℓ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + H)
    (hsift : ∀ n ∈ S, ∀ ℓ, ℓ.Prime → ℓ ≤ Q → n % ℓ ∉ Ω ℓ) :
    (S.card : ℝ) * sieveDenom Ω Q ≤ H + 1 + (Q : ℝ) ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]; positivity
  set m := S.min' hne
  set m' := S.max' hne
  have hmm : m ≤ m' := Finset.min'_le_max' S hne
  have hsub : S ⊆ Finset.Ico m (m + (m' - m + 1)) := by
    intro n hn
    have h1 := Finset.min'_le S n hn
    have h2 := Finset.le_max' S n hn
    rw [Finset.mem_Ico]; omega
  have hmain := arithmeticLargeSieve m (m' - m + 1) Q Ω hΩ S hsub hsift
  have hL : ((m' - m + 1 : ℕ) : ℝ) ≤ H + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hmm, Nat.cast_one]
    have := (hS m (Finset.min'_mem S hne)).1
    have := (hS m' (Finset.max'_mem S hne)).2
    linarith
  linarith

/-- Paper form, division version: `|S| ≤ (H + 1 + Q²)/G(Q)`. -/
theorem arithmeticLargeSieve_real_interval_div (X H : ℝ) (hH : 0 ≤ H) (Q : ℕ)
    (Ω : ℕ → Finset ℕ)
    (hΩ : ∀ ℓ, ℓ.Prime → ℓ ≤ Q → Ω ℓ ⊆ Finset.range ℓ ∧ (Ω ℓ).card < ℓ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, X ≤ (n : ℝ) ∧ (n : ℝ) ≤ X + H)
    (hsift : ∀ n ∈ S, ∀ ℓ, ℓ.Prime → ℓ ≤ Q → n % ℓ ∉ Ω ℓ)
    (hG : 0 < sieveDenom Ω Q) :
    (S.card : ℝ) ≤ (H + 1 + (Q : ℝ) ^ 2) / sieveDenom Ω Q := by
  rw [le_div_iff₀ hG]
  exact arithmeticLargeSieve_real_interval X H hH Q Ω hΩ S hS hsift

end GoldbachBelowTwo.Sieve

