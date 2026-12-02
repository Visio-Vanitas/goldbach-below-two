import GoldbachBelowTwo.Certificates.Pos170.Data01
import GoldbachBelowTwo.Certificates.Pos170.Data02
import GoldbachBelowTwo.Certificates.Pos170.Data03
import GoldbachBelowTwo.Certificates.Pos170.Data04
import GoldbachBelowTwo.Certificates.Pos170.Data05
import GoldbachBelowTwo.Certificates.Pos170.Data06
import GoldbachBelowTwo.Certificates.Pos170.Data07
import GoldbachBelowTwo.Certificates.Pos170.Data08
import GoldbachBelowTwo.Certificates.Pos170.Data09
import GoldbachBelowTwo.Certificates.Pos170.Data10
import GoldbachBelowTwo.Certificates.Pos170.Data11
import GoldbachBelowTwo.Certificates.Pos170.Data12
import GoldbachBelowTwo.Certificates.Pos170.Data13
import GoldbachBelowTwo.Certificates.Pos170.Data14
import GoldbachBelowTwo.Certificates.Pos170.Data15
import GoldbachBelowTwo.Certificates.Pos170.Data16
import GoldbachBelowTwo.Certificates.Pos170.Data17
import GoldbachBelowTwo.Certificates.Pos170.Data18
import GoldbachBelowTwo.Certificates.Pos170.Data19
import GoldbachBelowTwo.Certificates.Pos170.Data20
import GoldbachBelowTwo.Certificates.Data

/-!
# The positive part of the `1 + 1.70` certificate (paper §3.5, `signed-threshold.tex`)

Data exported by `scripts/export_pos170.py` from `advance-replay.py` (run on
`advance-actual-seed.json`, as `advance-official-manifest.py` does), in 20 chunk files
`Pos170/DataNN.lean` (each checked by the kernel in parts of 100 patterns).

* `posPats` : the `15,629` angular patterns (of `32,044`) on which the signed weight is
  positive, with the replay's mass, local improvements and band-15 subinterval masses
  (`Pos170.PosPat`). `posPats_spec`: for each, `SignedWeight.patternUnits b = W > 0`
  (the exported weight *is* the weight of `Defs.lean`), labels `< 25`.
  `posPats_b_nodup`: the patterns are distinct.
* `posPats_cost` : `Σ cost = positiveCostQ`, `positiveCostQ_cast : (positiveCostQ : ℝ) =
  Cert.positiveCost`, where `PosPat.cost` is the replay's formula (upper coefficient
  `K = 6.633834718896` minus local improvements; for band-15 patterns the best of the
  replay's options with the subinterval deductions).
* `segs_charge` : `Σ pen·fee` over the twenty band-15 subintervals is `microChargeQ`,
  `microChargeQ_cast : (microChargeQ : ℝ) = Cert.microCharge`; `segs_pen_nonneg`,
  `segs_in_band15` (the subintervals are contiguous, increasing, and lie in band 15).

All checks are `decide +kernel` on exact rationals / integers (no `native_decide`).
-/

namespace GoldbachBelowTwo.Pos170

open SignedWeight

/-- The 15,629 positive angular patterns. -/
def posPats : List PosPat := chunk01 ++ chunk02 ++ chunk03 ++ chunk04 ++ chunk05 ++ chunk06 ++ chunk07 ++ chunk08 ++ chunk09 ++ chunk10 ++ chunk11 ++ chunk12 ++ chunk13 ++ chunk14 ++ chunk15 ++ chunk16 ++ chunk17 ++ chunk18 ++ chunk19 ++ chunk20

theorem posPats_units : posPats.all PosPat.unitsOK = true := by
  simp only [posPats, List.all_append, chunk01_units, chunk02_units, chunk03_units, chunk04_units, chunk05_units, chunk06_units, chunk07_units, chunk08_units, chunk09_units, chunk10_units, chunk11_units, chunk12_units, chunk13_units, chunk14_units, chunk15_units, chunk16_units, chunk17_units, chunk18_units, chunk19_units, chunk20_units, Bool.and_self]

theorem posPats_spec : ∀ e ∈ posPats, patternUnits e.b = e.W ∧ 0 < e.W ∧ ∀ x ∈ e.b, x < 25 := by
  intro e he
  have h := posPats_units
  rw [List.all_eq_true] at h
  exact PosPat.unitsOK_spec e (h e he)

/-- Strictly increasing codes above `prev` (kernel-friendly check). -/
def chainB : ℕ → List PosPat → Bool
  | _, [] => true
  | prev, e :: l => decide (prev < enc e.b) && chainB (enc e.b) l

theorem chainB_spec : ∀ (prev : ℕ) (l : List PosPat), chainB prev l = true →
    (l.map fun e => enc e.b).Pairwise (· < ·) ∧ ∀ e ∈ l, prev < enc e.b
  | _, [], _ => by simp
  | prev, e :: l, h => by
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨ih1, ih2⟩ := chainB_spec _ l h.2
    refine ⟨List.pairwise_cons.2 ⟨?_, ih1⟩, ?_⟩
    · intro x hx
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 hx
      exact ih2 e' he'
    · intro e' he'
      rcases List.mem_cons.1 he' with rfl | he'
      · exact h.1
      · exact lt_trans h.1 (ih2 e' he')

/-- One block of the sortedness argument. -/
theorem block_step (lo hi : ℕ) (c T : List PosPat) (hlo : lo ≤ hi) (hc : chainB lo c = true)
    (hhi : c.all (fun e => decide (enc e.b ≤ hi)) = true)
    (hT : (T.map fun e => enc e.b).Pairwise (· < ·)) (hT' : ∀ e ∈ T, hi < enc e.b) :
    ((c ++ T).map fun e => enc e.b).Pairwise (· < ·) ∧ ∀ e ∈ c ++ T, lo < enc e.b := by
  obtain ⟨h1, h2⟩ := chainB_spec lo c hc
  rw [List.all_eq_true] at hhi
  refine ⟨?_, ?_⟩
  · rw [List.map_append, List.pairwise_append]
    refine ⟨h1, hT, ?_⟩
    intro a ha b hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hb
    exact lt_of_le_of_lt (of_decide_eq_true (hhi e he)) (hT' e' he')
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact h2 e he
    · exact lt_of_le_of_lt hlo (hT' e he)

theorem chunk01_sorted : chainB 0 chunk01 = true ∧ chunk01.all (fun e => decide (enc e.b ≤ 6192930641428483)) = true := by decide +kernel

theorem chunk02_sorted : chainB 6192930641428483 chunk02 = true ∧ chunk02.all (fun e => decide (enc e.b ≤ 7037218065489922)) = true := by decide +kernel

theorem chunk03_sorted : chainB 7037218065489922 chunk03 = true ∧ chunk03.all (fun e => decide (enc e.b ≤ 10378827434827984898)) = true := by decide +kernel

theorem chunk04_sorted : chainB 10378827434827984898 chunk04 = true ∧ chunk04.all (fun e => decide (enc e.b ≤ 12684670375305424897)) = true := by decide +kernel

theorem chunk05_sorted : chainB 12684670375305424897 chunk05 = true ∧ chunk05.all (fun e => decide (enc e.b ≤ 13837310404952338433)) = true := by decide +kernel

theorem chunk06_sorted : chainB 13837310404952338433 chunk06 = true ∧ chunk06.all (fun e => decide (enc e.b ≤ 13838436442298134529)) = true := by decide +kernel

theorem chunk07_sorted : chainB 13838436442298134529 chunk07 = true ∧ chunk07.all (fun e => decide (enc e.b ≤ 14991076471928262657)) = true := by decide +kernel

theorem chunk08_sorted : chainB 14991076471928262657 chunk08 = true ∧ chunk08.all (fun e => decide (enc e.b ≤ 16143434957828665346)) = true := by decide +kernel

theorem chunk09_sorted : chainB 16143434957828665346 chunk09 = true ∧ chunk09.all (fun e => decide (enc e.b ≤ 16144842401398136834)) = true := by decide +kernel

theorem chunk10_sorted : chainB 16144842401398136834 chunk10 = true ∧ chunk10.all (fun e => decide (enc e.b ≤ 17297200749960241153)) = true := by decide +kernel

theorem chunk11_sorted : chainB 17297200749960241153 chunk11 = true ∧ chunk11.all (fun e => decide (enc e.b ≤ 18449559373299589122)) = true := by decide +kernel

theorem chunk12_sorted : chainB 18449559373299589122 chunk12 = true ∧ chunk12.all (fun e => decide (enc e.b ≤ 19602480671764779009)) = true := by decide +kernel

theorem chunk13_sorted : chainB 19602480671764779009 chunk13 = true ∧ chunk13.all (fun e => decide (enc e.b ≤ 20755965263713673217)) = true := by decide +kernel

theorem chunk14_sorted : chainB 20755965263713673217 chunk14 = true ∧ chunk14.all (fun e => decide (enc e.b ≤ 24213603671468941313)) = true := by decide +kernel

theorem chunk15_sorted : chainB 24213603671468941313 chunk15 = true ∧ chunk15.all (fun e => decide (enc e.b ≤ 37783544675150440968194)) = true := by decide +kernel

theorem chunk16_sorted : chainB 37783544675150440968194 chunk16 = true ∧ chunk16.all (fun e => decide (enc e.b ≤ 42509370485621315866625)) = true := by decide +kernel

theorem chunk17_sorted : chainB 42509370485621315866625 chunk17 = true ∧ chunk17.all (fun e => decide (enc e.b ≤ 47234043092837645422593)) = true := by decide +kernel

theorem chunk18_sorted : chainB 47234043092837645422593 chunk18 = true ∧ chunk18.all (fun e => decide (enc e.b ≤ 51958714574291607756801)) = true := by decide +kernel

theorem chunk19_sorted : chainB 51958714574291607756801 chunk19 = true ∧ chunk19.all (fun e => decide (enc e.b ≤ 61399989620079413170177)) = true := by decide +kernel

theorem chunk20_sorted : chainB 61399989620079413170177 chunk20 = true ∧ chunk20.all (fun e => decide (enc e.b ≤ 85018737874261822672897)) = true := by decide +kernel

/-- The codes of the 15,629 patterns are strictly increasing. -/
theorem posPats_enc_pairwise : (posPats.map fun e => enc e.b).Pairwise (· < ·) := by
  have t20 := block_step 61399989620079413170177 85018737874261822672897 chunk20 [] (by norm_num) chunk20_sorted.1 chunk20_sorted.2 (by simp) (by simp)
  rw [List.append_nil] at t20
  have t19 := block_step 51958714574291607756801 61399989620079413170177 chunk19 _ (by norm_num) chunk19_sorted.1 chunk19_sorted.2 t20.1 t20.2
  have t18 := block_step 47234043092837645422593 51958714574291607756801 chunk18 _ (by norm_num) chunk18_sorted.1 chunk18_sorted.2 t19.1 t19.2
  have t17 := block_step 42509370485621315866625 47234043092837645422593 chunk17 _ (by norm_num) chunk17_sorted.1 chunk17_sorted.2 t18.1 t18.2
  have t16 := block_step 37783544675150440968194 42509370485621315866625 chunk16 _ (by norm_num) chunk16_sorted.1 chunk16_sorted.2 t17.1 t17.2
  have t15 := block_step 24213603671468941313 37783544675150440968194 chunk15 _ (by norm_num) chunk15_sorted.1 chunk15_sorted.2 t16.1 t16.2
  have t14 := block_step 20755965263713673217 24213603671468941313 chunk14 _ (by norm_num) chunk14_sorted.1 chunk14_sorted.2 t15.1 t15.2
  have t13 := block_step 19602480671764779009 20755965263713673217 chunk13 _ (by norm_num) chunk13_sorted.1 chunk13_sorted.2 t14.1 t14.2
  have t12 := block_step 18449559373299589122 19602480671764779009 chunk12 _ (by norm_num) chunk12_sorted.1 chunk12_sorted.2 t13.1 t13.2
  have t11 := block_step 17297200749960241153 18449559373299589122 chunk11 _ (by norm_num) chunk11_sorted.1 chunk11_sorted.2 t12.1 t12.2
  have t10 := block_step 16144842401398136834 17297200749960241153 chunk10 _ (by norm_num) chunk10_sorted.1 chunk10_sorted.2 t11.1 t11.2
  have t09 := block_step 16143434957828665346 16144842401398136834 chunk09 _ (by norm_num) chunk09_sorted.1 chunk09_sorted.2 t10.1 t10.2
  have t08 := block_step 14991076471928262657 16143434957828665346 chunk08 _ (by norm_num) chunk08_sorted.1 chunk08_sorted.2 t09.1 t09.2
  have t07 := block_step 13838436442298134529 14991076471928262657 chunk07 _ (by norm_num) chunk07_sorted.1 chunk07_sorted.2 t08.1 t08.2
  have t06 := block_step 13837310404952338433 13838436442298134529 chunk06 _ (by norm_num) chunk06_sorted.1 chunk06_sorted.2 t07.1 t07.2
  have t05 := block_step 12684670375305424897 13837310404952338433 chunk05 _ (by norm_num) chunk05_sorted.1 chunk05_sorted.2 t06.1 t06.2
  have t04 := block_step 10378827434827984898 12684670375305424897 chunk04 _ (by norm_num) chunk04_sorted.1 chunk04_sorted.2 t05.1 t05.2
  have t03 := block_step 7037218065489922 10378827434827984898 chunk03 _ (by norm_num) chunk03_sorted.1 chunk03_sorted.2 t04.1 t04.2
  have t02 := block_step 6192930641428483 7037218065489922 chunk02 _ (by norm_num) chunk02_sorted.1 chunk02_sorted.2 t03.1 t03.2
  have t01 := block_step 0 6192930641428483 chunk01 _ (by norm_num) chunk01_sorted.1 chunk01_sorted.2 t02.1 t02.2
  simpa only [posPats, List.append_assoc] using t01.1

/-- The 15,629 patterns are pairwise distinct. -/
theorem posPats_b_nodup : (posPats.map PosPat.b).Nodup := by
  have h := posPats_enc_pairwise
  have h' : ((posPats.map PosPat.b).map enc).Nodup := by
    rw [List.map_map]
    exact h.imp (fun hab => Nat.ne_of_lt hab)
  exact List.Nodup.of_map enc h'

/-- `actual_positive_cost` of `advance-actual-seed.json` (= `Cert.positiveCost`). -/
def positiveCostQ : ℚ :=
  6326261122411904740243015076585264978411 / 125000000000000000000000000000000000000

/-- The replay's positive-part cost is the sum of the 15,629 pattern costs. -/
theorem posPats_cost : (posPats.map PosPat.cost).sum = positiveCostQ := by
  simp only [posPats, List.map_append, List.sum_append, chunk01_cost, chunk02_cost, chunk03_cost, chunk04_cost, chunk05_cost, chunk06_cost, chunk07_cost, chunk08_cost, chunk09_cost, chunk10_cost, chunk11_cost, chunk12_cost, chunk13_cost, chunk14_cost, chunk15_cost, chunk16_cost, chunk17_cost, chunk18_cost, chunk19_cost, chunk20_cost]
  norm_num [positiveCostQ]

theorem positiveCostQ_cast : ((positiveCostQ : ℚ) : ℝ) = Cert.positiveCost := by
  unfold positiveCostQ Cert.positiveCost; push_cast; norm_num

/-- `total_marker_fee` (= `Cert.microCharge`). -/
def microChargeQ : ℚ := 1145352555484476613653 / 1000000000000000000000

/-- The micro charge is `Σ pen · fee` over the twenty band-15 subintervals. -/
theorem segs_charge : (segs.map fun s => s.2.2.1 * s.2.2.2).sum = microChargeQ := by decide +kernel

theorem microChargeQ_cast : ((microChargeQ : ℚ) : ℝ) = Cert.microCharge := by
  unfold microChargeQ Cert.microCharge; push_cast; norm_num

theorem segs_length : segs.length = 20 := by decide +kernel

theorem segs_pen_nonneg : ∀ s ∈ segs, 0 ≤ s.2.2.1 := by decide +kernel

/-- The deductions are nonincreasing: `pens = segment_penalty_numerators / 10^7`. -/
theorem pens_eq : pens = [15849056, 10188679, 10188679, 10188679, 10188679, 7924528, 7924528,
    7924528, 7924528, 7924528, 7924528, 7924528, 7924528, 7924528, 7924528, 7924528, 7924528,
    7924528, 7924528, 0].map (fun n : ℕ => (n : ℚ) / 10000000) := by decide +kernel

/-- The subintervals are nonempty, contiguous, and inside band 15 `[e_15, e_16)`. -/
theorem segs_in_band15 :
    (∀ s ∈ segs, bandStart 15 ≤ s.1 ∧ s.1 < s.2.1 ∧ s.2.1 ≤ bandStart 16) ∧
    (segs.map fun s => s.1).tail = (segs.map fun s => s.2.1).dropLast := by decide +kernel

end GoldbachBelowTwo.Pos170
