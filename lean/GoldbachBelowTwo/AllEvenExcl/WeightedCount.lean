import GoldbachBelowTwo.AllEvenExcl.WeightedFiber
import GoldbachBelowTwo.AllEvenExcl.Count

/-!
# The linearly weighted exclusion (paper §4.2, triangular bridge)

`∑_{p ∈ excl} (N - p)/N ≤ ⌊Q⌋ + ⌊Q⌋ ⌊Q^{1/b}⌋ + (lenSumW b N + π(√N)(1 + ⌊Q⌋²))/G_N(Q)`,
where `lenSumW b N = ∑_{r ≤ √N} r ((r + H_r)² - r²)/(2N)` is the summed integral of `f(rq/N) = rq/N`
over the `q`-intervals.
-/

open Real Finset

namespace GoldbachBelowTwo.AllEvenExcl

/-- `∫_r^{r+H_r} (r t/N) dt = r((r + H_r)² - r²)/(2N)`. -/
noncomputable def lenWR (b : ℝ) (N r : ℕ) : ℝ :=
  r * (((r : ℝ) + lenR b N r) ^ 2 - (r : ℝ) ^ 2) / (2 * N)

/-- `∑_{r ≤ √N prime} r((r + H_r)² - r²)/(2N)`. -/
noncomputable def lenSumW (b : ℝ) (N : ℕ) : ℝ := ∑ r ∈ Nat.primesLE (Nat.sqrt N), lenWR b N r

theorem card_le_floor {E : Finset ℕ} {Q : ℝ} (hP : ∀ p ∈ E, p.Prime)
    (hEQ : ∀ p ∈ E, (p : ℝ) ≤ Q) : E.card ≤ ⌊Q⌋₊ := by
  have : E ⊆ Icc 1 ⌊Q⌋₊ := fun p hp => mem_Icc.mpr ⟨(hP p hp).one_lt.le, Nat.le_floor (hEQ p hp)⟩
  simpa using card_le_card this

theorem card_le_floor_mul {N : ℕ} {b Q : ℝ} (hb : 0 < b) {E : Finset ℕ}
    (hE : ∀ p ∈ E, p < N ∧ p.Prime ∧ ExclSqf b (N - p))
    (hEQ : ∀ p ∈ E, ((N - p).minFac : ℝ) ≤ Q) : E.card ≤ ⌊Q⌋₊ * ⌊Q ^ (1 / b)⌋₊ := by
  classical
  have hmaps : Set.MapsTo (fun p => ((N - p).minFac, (N - p) / (N - p).minFac)) E
      (↑(Icc 1 ⌊Q⌋₊ ×ˢ Icc 1 ⌊Q ^ (1 / b)⌋₊ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p hp
    obtain ⟨hr, hq, -, -, hqb⟩ := excl_decomp (hE p hp).2.2
    have hrQ := hEQ p hp
    have hQ : 0 ≤ Q := le_trans (Nat.cast_nonneg _) hrQ
    simp only [coe_product, Set.mem_prod, coe_Icc, Set.mem_Icc]
    refine ⟨⟨hr.one_lt.le, Nat.le_floor hrQ⟩, hq.one_lt.le, Nat.le_floor ?_⟩
    have hq0 : (0 : ℝ) ≤ ((N - p) / (N - p).minFac : ℕ) := Nat.cast_nonneg _
    calc (((N - p) / (N - p).minFac : ℕ) : ℝ)
        = ((((N - p) / (N - p).minFac : ℕ) : ℝ) ^ b) ^ (1 / b) := by
          rw [← Real.rpow_mul hq0, mul_one_div_cancel hb.ne', Real.rpow_one]
      _ ≤ Q ^ (1 / b) := Real.rpow_le_rpow (by positivity) (hqb.le.trans hrQ) (by positivity)
  have hinj : Set.InjOn (fun p => ((N - p).minFac, (N - p) / (N - p).minFac)) E := by
    intro p hp p' hp' heq
    simp only [Prod.mk.injEq] at heq
    have e1 := (excl_decomp (hE p hp).2.2).2.2.2.1
    have e2 := (excl_decomp (hE p' hp').2.2).2.2.2.1
    have := (hE p hp).1
    have := (hE p' hp').1
    rw [heq.2, heq.1] at e1
    omega
  simpa using card_le_card_of_injOn _ hmaps hinj

theorem wsum_excl_le {N : ℕ} (hNe : Even N) (hN : 0 < N) {b Q : ℝ} (hb : 0 < b) (hQ : 0 ≤ Q)
    (hG : 0 < GN N Q) (E : Finset ℕ)
    (hE : ∀ p ∈ E, p < N ∧ p.Prime ∧ ExclSqf b (N - p)) :
    ∑ p ∈ E, ((N - p : ℕ) : ℝ) / N ≤ ⌊Q⌋₊ + (⌊Q⌋₊ : ℝ) * ⌊Q ^ (1 / b)⌋₊ +
      (lenSumW b N + (Nat.primeCounting (Nat.sqrt N) : ℝ) * (1 + (⌊Q⌋₊ : ℝ) ^ 2)) / GN N Q := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set E1 : Finset ℕ := E.filter (fun p : ℕ => (p : ℝ) ≤ Q)
  set E' : Finset ℕ := E.filter (fun p : ℕ => ¬ (p : ℝ) ≤ Q)
  set E2 : Finset ℕ := E'.filter (fun p : ℕ => ((N - p).minFac : ℝ) ≤ Q)
  set E3 : Finset ℕ := E'.filter (fun p : ℕ => ¬ ((N - p).minFac : ℝ) ≤ Q)
  set w : ℕ → ℝ := fun p => ((N - p : ℕ) : ℝ) / N with hw
  have hw1 : ∀ p, w p ≤ 1 := fun p => by
    simp only [hw]; rw [div_le_one hN0]; exact_mod_cast Nat.sub_le N p
  have hs1 : ∑ p ∈ E, w p = ∑ p ∈ E1, w p + ∑ p ∈ E', w p := (sum_filter_add_sum_filter_not _ _ _).symm
  have hs2 : ∑ p ∈ E', w p = ∑ p ∈ E2, w p + ∑ p ∈ E3, w p := (sum_filter_add_sum_filter_not _ _ _).symm
  have hle_card : ∀ F : Finset ℕ, ∑ p ∈ F, w p ≤ F.card := fun F => by
    have := sum_le_sum (fun p (_ : p ∈ F) => hw1 p)
    simpa using this
  have h1 : (E1.card : ℝ) ≤ ⌊Q⌋₊ := by
    exact_mod_cast card_le_floor (fun p hp => (hE p (mem_filter.mp hp).1).2.1)
      (fun p hp => (mem_filter.mp hp).2)
  have h2 : (E2.card : ℝ) ≤ (⌊Q⌋₊ : ℝ) * ⌊Q ^ (1 / b)⌋₊ := by
    exact_mod_cast card_le_floor_mul hb (fun p hp => hE p (mem_filter.mp (mem_filter.mp hp).1).1)
      (fun p hp => (mem_filter.mp hp).2)
  -- fibres
  set R := Nat.primesLE (Nat.sqrt N)
  set c : ℝ := 1 + (⌊Q⌋₊ : ℝ) ^ 2 with hcdef
  have hmaps3 : ∀ p ∈ E3, (N - p).minFac ∈ R := by
    intro p hp
    have hpE := (mem_filter.mp (mem_filter.mp hp).1).1
    obtain ⟨hr, -, hrq, hm, -⟩ := excl_decomp (hE p hpE).2.2
    have := (hE p hpE).1
    simp only [R, Nat.mem_primesLE]
    refine ⟨Nat.le_sqrt.2 ?_, hr⟩
    have : (N - p).minFac * (N - p).minFac ≤ (N - p).minFac * ((N - p) / (N - p).minFac) :=
      Nat.mul_le_mul_left _ hrq.le
    omega
  have hfib : ∀ r ∈ R, ∑ p ∈ E3.filter (fun p => (N - p).minFac = r), w p ≤
      (lenWR b N r + c) / GN N Q := by
    intro r hrR
    have hr := Nat.prime_of_mem_primesLE hrR
    have hrN : (r : ℝ) * r ≤ N := by
      exact_mod_cast (Nat.mul_self_le_mul_self (Nat.le_of_mem_primesLE hrR)).trans (Nat.sqrt_le N)
    set F := E3.filter (fun p => (N - p).minFac = r)
    rw [le_div_iff₀ hG]
    have hlen0 : 0 ≤ lenR b N r := le_max_left _ _
    have hW0 : 0 ≤ lenWR b N r := by
      unfold lenWR
      have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      apply div_nonneg _ (by positivity)
      apply mul_nonneg this; nlinarith
    by_cases hrQ : Q < r
    swap
    · have : F = ∅ := by
        refine filter_false_of_mem (fun p hp heq => ?_)
        exact (mem_filter.mp hp).2 (heq ▸ (not_lt.mp hrQ))
      rw [this, sum_empty, zero_mul]
      positivity
    have hfacts : ∀ p ∈ F, p < N ∧ p.Prime ∧ r * ((N - p) / r) = N - p ∧
        ((N - p) / r).Prime ∧ r < (N - p) / r ∧ (((N - p) / r : ℕ) : ℝ) ^ b < r ∧ ¬ (p : ℝ) ≤ Q := by
      intro p hp
      have hpF := mem_filter.mp hp
      have hp' := mem_filter.mp (mem_filter.mp hpF.1).1
      obtain ⟨hpN, hpp, hex⟩ := hE p hp'.1
      obtain ⟨-, hqp, hrq, hm, hqb⟩ := excl_decomp hex
      rw [hpF.2] at hqp hrq hm hqb
      exact ⟨hpN, hpp, hm, hqp, hrq, hqb, hp'.2⟩
    have hcardS : ∑ p ∈ F, w p = r / N * ∑ q ∈ F.image (fun p => (N - p) / r), (q : ℝ) := by
      rw [sum_image (fun p hp p' hp' heq => by
        have e1 := (hfacts p hp).2.2.1
        have e2 := (hfacts p' hp').2.2.1
        have := (hfacts p hp).1
        have := (hfacts p' hp').1
        rw [heq] at e1
        omega), mul_sum]
      refine sum_congr rfl (fun p hp => ?_)
      simp only [hw]
      rw [show ((N - p : ℕ) : ℝ) = (r : ℝ) * ((N - p) / r : ℕ) by
        exact_mod_cast (hfacts p hp).2.2.1.symm]
      ring
    rw [hcardS]
    have hmain := sum_mul_GN_le hNe hr hQ hrQ (F.image (fun p => (N - p) / r)) (lenR b N r) hlen0
      (by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
        obtain ⟨hpN, hpp, hm, hqp, hrq, hqb, -⟩ := hfacts p hp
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
            have : (N - p) / r * r ≤ N := by rw [mul_comm]; omega
            exact_mod_cast this
          have := le_min hA hB
          unfold lenR
          have := le_max_right 0 (min ((r : ℝ) ^ (1 / b)) ((N : ℝ) / r) - r)
          linarith)
      (by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
        obtain ⟨hpN, hpp, hm, hqp, hrq, hqb, hpQ⟩ := hfacts p hp
        have hNp : N - r * ((N - p) / r) = p := by omega
        refine ⟨hqp, hrQ.trans (by exact_mod_cast hrq), by omega, by rw [hNp]; exact hpp,
          by rw [hNp]; exact not_le.mp hpQ⟩)
    -- r (r + H) ≤ N
    have hrT : (r : ℝ) * (r + lenR b N r) ≤ N := by
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.pos
      unfold lenR
      rcases le_total (min ((r : ℝ) ^ (1 / b)) ((N : ℝ) / r) - r) 0 with h | h
      · rw [max_eq_left h]; linarith
      · rw [max_eq_right h]
        have : min ((r : ℝ) ^ (1 / b)) ((N : ℝ) / r) ≤ N / r := min_le_right _ _
        have : (r : ℝ) * (N / r) = N := by field_simp
        nlinarith
    have hrN0 : (0 : ℝ) ≤ r / N := by positivity
    calc r / N * (∑ q ∈ F.image (fun p => (N - p) / r), (q : ℝ)) * GN N Q
        = r / N * ((∑ q ∈ F.image (fun p => (N - p) / r), (q : ℝ)) * GN N Q) := by ring
      _ ≤ r / N * (r * lenR b N r + lenR b N r ^ 2 / 2 + (r + lenR b N r) * c) :=
          mul_le_mul_of_nonneg_left hmain hrN0
      _ = lenWR b N r + (r * (r + lenR b N r)) / N * c := by
          unfold lenWR; field_simp; ring
      _ ≤ lenWR b N r + c := by
          have : (r * (r + lenR b N r)) / N ≤ 1 := by rw [div_le_one hN0]; exact hrT
          have hc0 : 0 ≤ c := by positivity
          nlinarith
  have h3 : ∑ p ∈ E3, w p ≤ (lenSumW b N + (Nat.primeCounting (Nat.sqrt N) : ℝ) * c) / GN N Q := by
    rw [← sum_fiberwise_of_maps_to hmaps3]
    refine (sum_le_sum hfib).trans (le_of_eq ?_)
    rw [← sum_div, sum_add_distrib, sum_const, nsmul_eq_mul, lenSumW,
      Nat.primesLE_card_eq_primeCounting]
  have := hle_card E1
  have := hle_card E2
  show ∑ p ∈ E, w p ≤ _
  rw [hs1, hs2]
  linarith

end GoldbachBelowTwo.AllEvenExcl
