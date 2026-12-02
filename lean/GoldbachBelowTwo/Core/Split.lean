import GoldbachBelowTwo.Core.Defs

/-!
# The splitting identity (1.1): `D_b(N) = D_{1,2}(N) - B_b(N)`

A prime-or-semiprime remainder either satisfies the factor bound or is an
excluded semiprime, never both (unique factorisation).
-/

namespace GoldbachBelowTwo

/-- Unique ordered factorisation of a semiprime. -/
theorem semiprime_unique {r q r' q' : ℕ} (hr : r.Prime) (hq : q.Prime) (hr' : r'.Prime)
    (hq' : q'.Prime) (hrq : r ≤ q) (hrq' : r' ≤ q') (h : r * q = r' * q') :
    r = r' ∧ q = q' := by
  have hdvd : r ∣ r' * q' := h ▸ dvd_mul_right r q
  rcases (Nat.Prime.dvd_mul hr).1 hdvd with h1 | h1
  · have e : r = r' := (Nat.prime_dvd_prime_iff_eq hr hr').1 h1
    subst e
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hr.pos h⟩
  · have e : r = q' := (Nat.prime_dvd_prime_iff_eq hr hq').1 h1
    subst e
    have hdvd2 : r' ∣ r * q := h ▸ dvd_mul_right r' r
    rcases (Nat.Prime.dvd_mul hr').1 hdvd2 with h2 | h2
    · have e2 : r' = r := (Nat.prime_dvd_prime_iff_eq hr' hr).1 h2
      subst e2
      exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hr.pos h⟩
    · have e2 : r' = q := (Nat.prime_dvd_prime_iff_eq hr' hq).1 h2
      subst e2
      omega

/-- A prime is not a product of two primes. -/
theorem prime_ne_mul_primes {m r q : ℕ} (hm : m.Prime) (hr : r.Prime) (hq : q.Prime) :
    m ≠ r * q := by
  intro h
  have : r ∣ m := h ▸ dvd_mul_right r q
  rcases (Nat.dvd_prime hm).1 this with h1 | h1
  · exact hr.one_lt.ne' h1
  · subst h1
    have : q = 1 := by
      have := h
      rw [eq_comm] at this
      exact (Nat.mul_eq_left hr.pos.ne').1 this
    exact hq.one_lt.ne' this

theorem twoFactor_iff (b : ℝ) (m : ℕ) : TwoFactor m ↔ FactorOK b m ∨ Excluded b m := by
  constructor
  · rintro (hp | ⟨r, q, hr, hq, hrq, hm⟩)
    · exact Or.inl (Or.inl hp)
    · rcases le_or_gt (r : ℝ) ((q : ℝ) ^ b) with h | h
      · exact Or.inl (Or.inr ⟨r, q, hr, hq, hrq, hm, h⟩)
      · exact Or.inr ⟨r, q, hr, hq, hrq, hm, h⟩
  · rintro ((hp | ⟨r, q, hr, hq, hrq, hm, -⟩) | ⟨r, q, hr, hq, hrq, hm, -⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨r, q, hr, hq, hrq, hm⟩
    · exact Or.inr ⟨r, q, hr, hq, hrq, hm⟩

theorem not_factorOK_and_excluded (b : ℝ) (m : ℕ) : ¬ (FactorOK b m ∧ Excluded b m) := by
  rintro ⟨hp | ⟨r, q, hr, hq, hrq, hm, h1⟩, ⟨r', q', hr', hq', hrq', hm', h2⟩⟩
  · exact prime_ne_mul_primes hp hr' hq' hm'
  · obtain ⟨rfl, rfl⟩ := semiprime_unique hr hq hr' hq' hrq hrq' (hm ▸ hm')
    exact absurd h1 (not_le.2 h2)

theorem B_le_D12 (b : ℝ) (N : ℕ) : B b N ≤ D12 N := by
  classical
  unfold B D12
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  refine ⟨hp.1, hp.2.1, ?_⟩
  obtain ⟨r, q, hr, hq, hrq, hm, -⟩ := hp.2.2
  exact Or.inr ⟨r, q, hr, hq, hrq, hm⟩

/-- Equation (1.1) of the paper. -/
theorem D12_eq_D_add_B (b : ℝ) (N : ℕ) : D12 N = D b N + B b N := by
  classical
  unfold D12 D B
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, twoFactor_iff b]
    tauto
  · rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_filter] at hp hp'
    exact not_factorOK_and_excluded b _ ⟨hp.2.2, hp'.2.2⟩

theorem D_eq_D12_sub_B (b : ℝ) (N : ℕ) : D b N = D12 N - B b N := by
  rw [D12_eq_D_add_B b N]; omega

/-- A prime remainder (Goldbach representation) gives a Li–Liu representation with `r = 1`. -/
theorem factorOK_of_prime (b : ℝ) {m : ℕ} (hm : m.Prime) : FactorOK b m := Or.inl hm

/-- `D_b(N) > 0` is exactly the Li–Liu proposition. -/
theorem liLiu_iff_D_pos (b : ℝ) (N : ℕ) : LiLiu b N ↔ 0 < D b N := by
  classical
  unfold LiLiu D
  rw [Finset.card_pos]
  constructor
  · rintro ⟨p, hp, hpN, hf⟩
    exact ⟨p, by simp [hp, hpN, hf]⟩
  · rintro ⟨p, hp⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact ⟨p, hp.2.1, hp.1, hp.2.2⟩

end GoldbachBelowTwo
