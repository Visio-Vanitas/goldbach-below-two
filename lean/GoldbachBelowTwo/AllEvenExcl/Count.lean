import GoldbachBelowTwo.AllEvenExcl.SieveFiber
import GoldbachBelowTwo.External.AllEvenCellPremises

/-!
# The unweighted exclusion count (paper §4.2, half-line)

For `Q ≥ 0` the primes `p < N` with `N - p = r q` in the strip `(ae:strip)` split into
`p ≤ Q`, `r ≤ Q < p` and `p, r > Q`; the last part is bounded fibre by fibre in `r` by the
arithmetic large sieve (`card_mul_GN_le`):
```
 #excl ≤ ⌊Q⌋ + ⌊Q⌋ ⌊Q^{1/b}⌋ + (lenSum b N + π(√N) (1 + ⌊Q⌋²)) / G_N(Q).
```
-/

open Real Finset

namespace GoldbachBelowTwo.AllEvenExcl

/-- The length of the `q`-interval over the prime `r`: `max(0, min(r^{1/b}, N/r) - r)`. -/
noncomputable def lenR (b : ℝ) (N r : ℕ) : ℝ := max 0 (min ((r : ℝ) ^ (1 / b)) ((N : ℝ) / r) - r)

/-- `∑_{r ≤ √N prime} max(0, min(r^{1/b}, N/r) - r)`. -/
noncomputable def lenSum (b : ℝ) (N : ℕ) : ℝ := ∑ r ∈ Nat.primesLE (Nat.sqrt N), lenR b N r

theorem excl_decomp {b : ℝ} {m : ℕ} (h : ExclSqf b m) :
    m.minFac.Prime ∧ (m / m.minFac).Prime ∧ m.minFac < m / m.minFac ∧
      m.minFac * (m / m.minFac) = m ∧ ((m / m.minFac : ℕ) : ℝ) ^ b < m.minFac := by
  obtain ⟨r, q, hr, hq, hrq, rfl, hb⟩ := h
  have hmin : (r * q).minFac = r := by
    have h1 : (r * q).minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le (dvd_mul_right r q)
    have hp : (r * q).minFac.Prime :=
      Nat.minFac_prime (by have := hr.two_le; have := hq.two_le; nlinarith)
    rcases (Nat.Prime.dvd_mul hp).1 (Nat.minFac_dvd _) with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hp hr).1 h
    · have := (Nat.prime_dvd_prime_iff_eq hp hq).1 h; omega
  rw [hmin, Nat.mul_div_cancel_left q hr.pos]
  exact ⟨hr, hq, hrq, rfl, hb⟩

/-- The main count, for any finset of excluded primes. -/
theorem card_excl_le {N : ℕ} (hNe : Even N) {b Q : ℝ} (hb : 0 < b) (hQ : 0 ≤ Q)
    (hG : 0 < GN N Q) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p < N ∧ p.Prime ∧ ExclSqf b (N - p)) :
    (E.card : ℝ) ≤ ⌊Q⌋₊ + (⌊Q⌋₊ : ℝ) * ⌊Q ^ (1 / b)⌋₊ +
      (lenSum b N + (Nat.primeCounting (Nat.sqrt N) : ℝ) * (1 + (⌊Q⌋₊ : ℝ) ^ 2)) / GN N Q := by
  classical
  set E1 : Finset ℕ := E.filter (fun p : ℕ => (p : ℝ) ≤ Q)
  set E' : Finset ℕ := E.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Q)
  set E2 : Finset ℕ := E'.filter (fun p : ℕ => ((N - p).minFac : ℝ) ≤ Q)
  set E3 : Finset ℕ := E'.filter (fun p : ℕ => ¬ ((N - p).minFac : ℝ) ≤ Q)
  have hc1 : E1.card + E'.card = E.card := card_filter_add_card_filter_not _
  have hc2 : E2.card + E3.card = E'.card := card_filter_add_card_filter_not _
  -- part 1
  have h1 : E1.card ≤ ⌊Q⌋₊ := by
    have : E1 ⊆ Icc 1 ⌊Q⌋₊ := by
      intro p hp
      obtain ⟨hpE, hpQ⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(hE p hpE).2.1.one_lt.le, Nat.le_floor hpQ⟩
    simpa using card_le_card this
  -- part 2
  have h2 : E2.card ≤ ⌊Q⌋₊ * ⌊Q ^ (1 / b)⌋₊ := by
    have hmaps : Set.MapsTo (fun p => ((N - p).minFac, (N - p) / (N - p).minFac)) E2
        (↑(Icc 1 ⌊Q⌋₊ ×ˢ Icc 1 ⌊Q ^ (1 / b)⌋₊ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro p hp
      have hp' := mem_filter.mp hp
      have hpE := (mem_filter.mp hp'.1).1
      obtain ⟨hr, hq, -, -, hqb⟩ := excl_decomp (hE p hpE).2.2
      simp only [coe_product, Set.mem_prod, coe_Icc, Set.mem_Icc]
      refine ⟨⟨hr.one_lt.le, Nat.le_floor hp'.2⟩, hq.one_lt.le, Nat.le_floor ?_⟩
      have hq0 : (0 : ℝ) ≤ ((N - p) / (N - p).minFac : ℕ) := Nat.cast_nonneg _
      calc (((N - p) / (N - p).minFac : ℕ) : ℝ)
          = ((((N - p) / (N - p).minFac : ℕ) : ℝ) ^ b) ^ (1 / b) := by
            rw [← Real.rpow_mul hq0, mul_one_div_cancel hb.ne', Real.rpow_one]
        _ ≤ Q ^ (1 / b) := Real.rpow_le_rpow (by positivity) (hqb.le.trans hp'.2)
            (by positivity)
    have hinj : Set.InjOn (fun p => ((N - p).minFac, (N - p) / (N - p).minFac)) E2 := by
      intro p hp p' hp' heq
      simp only [Prod.mk.injEq] at heq
      have hpE := (mem_filter.mp (mem_filter.mp hp).1).1
      have hpE' := (mem_filter.mp (mem_filter.mp hp').1).1
      have e1 := (excl_decomp (hE p hpE).2.2).2.2.2.1
      have e2 := (excl_decomp (hE p' hpE').2.2).2.2.2.1
      have := (hE p hpE).1
      have := (hE p' hpE').1
      rw [heq.2, heq.1] at e1
      omega
    simpa using card_le_card_of_injOn _ hmaps hinj
  -- part 3: fibres
  set R := Nat.primesLE (Nat.sqrt N)
  set c : ℝ := 1 + (⌊Q⌋₊ : ℝ) ^ 2 with hcdef
  have hmaps3 : Set.MapsTo (fun p => (N - p).minFac) E3 R := by
    intro p hp
    have hpE := (mem_filter.mp (mem_filter.mp hp).1).1
    obtain ⟨hr, -, hrq, hm, -⟩ := excl_decomp (hE p hpE).2.2
    have := (hE p hpE).1
    simp only [Set.mem_setOf_eq, R, mem_coe, Nat.mem_primesLE]
    refine ⟨Nat.le_sqrt.2 ?_, hr⟩
    have : (N - p).minFac * (N - p).minFac ≤ (N - p).minFac * ((N - p) / (N - p).minFac) :=
      Nat.mul_le_mul_left _ hrq.le
    omega
  have hfib : ∀ r ∈ R, ((E3.filter (fun p => (N - p).minFac = r)).card : ℝ) ≤
      (lenR b N r + c) / GN N Q := by
    intro r hrR
    have hr := Nat.prime_of_mem_primesLE hrR
    set F := E3.filter (fun p => (N - p).minFac = r)
    rw [le_div_iff₀ hG]
    by_cases hrQ : Q < r
    swap
    · have : F = ∅ := by
        refine filter_false_of_mem (fun p hp heq => ?_)
        exact (mem_filter.mp hp).2 (heq ▸ (not_lt.mp hrQ))
      rw [this, card_empty, Nat.cast_zero, zero_mul]
      have : 0 ≤ lenR b N r := le_max_left _ _
      positivity
    have hcardS : (F.image (fun p => (N - p) / r)).card = F.card := by
      refine card_image_of_injOn (fun p hp p' hp' heq => ?_)
      have hpE := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
      have hpE' := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp').1).1).1
      have e1 := (excl_decomp (hE p hpE).2.2).2.2.2.1
      have e2 := (excl_decomp (hE p' hpE').2.2).2.2.2.1
      rw [(mem_filter.mp hp).2] at e1
      rw [(mem_filter.mp hp').2] at e2
      have := (hE p hpE).1
      have := (hE p' hpE').1
      rw [heq] at e1
      omega
    rw [← hcardS, hcdef, ← add_assoc]
    refine card_mul_GN_le hNe hr hQ hrQ _ r (lenR b N r) (le_max_left _ _) ?_ ?_
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      have hpF := mem_filter.mp hp
      have hpE := (mem_filter.mp (mem_filter.mp hpF.1).1).1
      obtain ⟨-, hqp, hrq, hm, hqb⟩ := excl_decomp (hE p hpE).2.2
      rw [hpF.2] at hrq hm hqb
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
      constructor
      · exact_mod_cast hrq.le
      · have hq0 : (0 : ℝ) ≤ ((N - p) / r : ℕ) := Nat.cast_nonneg _
        have hA : (((N - p) / r : ℕ) : ℝ) ≤ (r : ℝ) ^ (1 / b) := by
          calc (((N - p) / r : ℕ) : ℝ) = ((((N - p) / r : ℕ) : ℝ) ^ b) ^ (1 / b) := by
                rw [← Real.rpow_mul hq0, mul_one_div_cancel hb.ne', Real.rpow_one]
            _ ≤ (r : ℝ) ^ (1 / b) := Real.rpow_le_rpow (by positivity) hqb.le (by positivity)
        have hB : (((N - p) / r : ℕ) : ℝ) ≤ (N : ℝ) / r := by
          rw [le_div_iff₀ hr0]
          have : r * ((N - p) / r) ≤ N := by omega
          exact_mod_cast (by rw [mul_comm]; exact this : ((N - p) / r) * r ≤ N)
        have := le_min hA hB
        unfold lenR
        have := le_max_right 0 (min ((r : ℝ) ^ (1 / b)) ((N : ℝ) / r) - r)
        linarith
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      have hpF := mem_filter.mp hp
      have hp3 := mem_filter.mp hpF.1
      have hp' := mem_filter.mp hp3.1
      have hpE := hp'.1
      obtain ⟨hpN, hpp, hex⟩ := hE p hpE
      obtain ⟨-, hqp, hrq, hm, -⟩ := excl_decomp hex
      rw [hpF.2] at hrq hm hqp
      have hNp : N - r * ((N - p) / r) = p := by omega
      refine ⟨hqp, ?_, by omega, by rw [hNp]; exact hpp, by rw [hNp]; exact not_le.mp hp'.2⟩
      exact hrQ.trans (by exact_mod_cast hrq)
  have h3 : (E3.card : ℝ) ≤ (lenSum b N + (Nat.primeCounting (Nat.sqrt N) : ℝ) * c) / GN N Q := by
    rw [card_eq_sum_card_fiberwise hmaps3, Nat.cast_sum]
    refine (sum_le_sum hfib).trans (le_of_eq ?_)
    rw [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, lenSum,
      Nat.primesLE_card_eq_primeCounting]
  have e : (E.card : ℝ) = E1.card + E2.card + E3.card := by
    rw [← hc1, ← hc2]; push_cast; ring
  rw [e]
  have h1' : (E1.card : ℝ) ≤ ⌊Q⌋₊ := by exact_mod_cast h1
  have h2' : (E2.card : ℝ) ≤ (⌊Q⌋₊ : ℝ) * ⌊Q ^ (1 / b)⌋₊ := by exact_mod_cast h2
  linarith

end GoldbachBelowTwo.AllEvenExcl
