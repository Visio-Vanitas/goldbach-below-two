import GoldbachBelowTwo.Upper170.RestUpperKernel.Core
import GoldbachBelowTwo.Certificates.Pos170.Coeff
import GoldbachBelowTwo.Distribution.Elementary
import Mathlib.NumberTheory.Chebyshev

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

open Real Finset

namespace GoldbachBelowTwo.Upper170.RestUpper

open Pos170 SignedWeight RestUpperKernel
open GoldbachBelowTwo.Distribution GoldbachBelowTwo.Distribution.Elementary

/-- Local alias definitionally equal to `Pos170.sortedLabels`. -/
noncomputable def sortedLabelsK (N m : ℕ) : List ℕ := (labels N m).insertionSort (· ≤ ·)

theorem patternUnits_sort_bridge (l : List ℕ) :
    patternUnits l = patternUnits (l.insertionSort (· ≤ ·)) := by
  have hs : (l.insertionSort (· ≤ ·)).insertionSort (· ≤ ·) = l.insertionSort (· ≤ ·) :=
    List.Pairwise.insertionSort_eq (List.pairwise_insertionSort _ l)
  unfold patternUnits
  rw [hs]

theorem two_le_E7_bridge : 2 ≤ E 7 14000 :=
  le_trans (by decide : 2 ≤ E 0 14000) (E_mono_index (Nat.zero_le 7) 14000)

/-- `isSortedB` kernel checker for sorted band-label lists. -/
def isSortedB : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a ≤ b) && isSortedB (b :: t)

theorem isSortedB_spec : ∀ l : List ℕ, isSortedB l = true → l.Pairwise (· ≤ ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [isSortedB, Bool.and_eq_true, decide_eq_true_eq] at h
    have htail := isSortedB_spec (b :: t) h.2
    rw [List.pairwise_cons] at htail ⊢
    refine ⟨?_, List.pairwise_cons.mpr htail⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact le_trans h.1 (htail.1 x hx)

def isValidPatK (b : List ℕ) : Bool :=
  isSortedB b && decide (3 ≤ b.length) && decide (sumBs b < bandDen) && decide (bandDen < sumBe b)

theorem isValidPatK_spec (b : List ℕ) (h : isValidPatK b = true) :
    b.Pairwise (· ≤ ·) ∧ 3 ≤ b.length ∧ sumBs b < bandDen ∧ bandDen < sumBe b := by
  simp only [isValidPatK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨isSortedB_spec b h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-! ### Part 1: Equivalence between `RestUpperKernel` and `SignedWeight.patternUnits` -/

private theorem bucketsK_eq_buckets : bucketsK = Pos170.buckets := rfl

private theorem lookBK_eq_lookB (n : ℕ) : lookBK n = Pos170.lookB n := by
  unfold lookBK Pos170.lookB
  rw [bucketsK_eq_buckets]

private theorem encK_eq_enc (l : List ℕ) : encK l = Pos170.enc l := rfl

private theorem coarseKeyK_eq : ∀ t < 16, coarseKeyK t = SignedWeight.coarseKey t := by
  decide +kernel

private theorem coeffF_of_all_lt (l : List ℕ) (h : ∀ x ∈ l, x < 4095) :
    coeffF l = lookBK (encK l) := by
  have hall : l.all (fun x => decide (x < 4095)) = true :=
    List.all_eq_true.mpr (fun x hx => decide_eq_true (h x hx))
  unfold coeffF
  simp only [hall, ↓reduceIte]
  rw [← lookBK_eq_lookB, ← encK_eq_enc]

private theorem coeffF_singleton_eq (a : ℕ) (ha : a < 16) : coeffF [a] = look1 a := by
  rw [coeffF_of_all_lt [a] (by intro x hx; simp at hx; omega)]
  simp only [encK, List.foldr_cons, List.foldr_nil, mul_zero, add_zero]
  exact (look1_eq a (by omega)).symm

private theorem coeffF_upper_zero (j : ℕ) (hj1 : 16 ≤ j) (hj2 : j < 24) : coeffF [j] = 0 := by
  rw [coeffF_of_all_lt [j] (by intro x hx; simp at hx; omega)]
  simp only [encK, List.foldr_cons, List.foldr_nil, mul_zero, add_zero]
  exact (look1_eq j hj2).symm.trans (look1_upper_zero j hj2 hj1)

private theorem coeffF_2001_eq : coeffF [2001] = 53207547 := by
  rw [coeffF_of_all_lt [2001] (by intro x hx; simp at hx; omega)]
  exact look2001_eq

private theorem coeffF_pair_eq (a b : ℕ) (ha : a < 16) (hb : b < 16) :
    coeffF [a, b] = look2 a b := by
  rw [coeffF_of_all_lt [a, b] (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx <;> [omega; (simp at hx; omega)])]
  simp only [encK, List.foldr_cons, List.foldr_nil, mul_zero, add_zero]
  exact (look2_eq a ha b hb).symm

private theorem coeffF_triple_eq (a b c : ℕ) (ha : a < 16) (hb : b < 16) (hc : c < 16) :
    coeffF [a, b, c] = look3 a b c := by
  have h3 : ∀ x ∈ ([a, b, c] : List ℕ), x < 4095 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx; · omega
    rcases List.mem_cons.mp hx with rfl | hx; · omega
    simp at hx; omega
  have henc : encK [a, b, c] = a + 1 + 4096 * (b + 1 + 4096 * (c + 1)) := by
    rw [encK, List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_nil,
      Nat.mul_zero, Nat.add_zero]
  exact (coeffF_of_all_lt [a, b, c] h3).trans ((congrArg lookBK henc).trans (look3_eq a b c ha hb hc).symm)

private theorem coeffF_quad_eq (a b c d : ℕ)
    (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16) :
    coeffF [a, b, c, d] = look4 a b c d := by
  have h4 : ∀ x ∈ ([a, b, c, d] : List ℕ), x < 4095 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx; · omega
    rcases List.mem_cons.mp hx with rfl | hx; · omega
    rcases List.mem_cons.mp hx with rfl | hx; · omega
    simp at hx; omega
  have henc : encK [a, b, c, d] = a + 1 + 4096 * (b + 1 + 4096 * (c + 1 + 4096 * (d + 1))) := by
    rw [encK, List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_nil,
      Nat.mul_zero, Nat.add_zero]
  exact (coeffF_of_all_lt [a, b, c, d] h4).trans ((congrArg lookBK henc).trans (look4_eq a b c d ha hb hc hd).symm)

private theorem coarseKeyK_bounds : ∀ t < 16, 100 ≤ coarseKeyK t ∧ coarseKeyK t < 112 := by
  decide +kernel

private theorem coeffF_coarse_eq (a b : ℕ) (ha1 : 100 ≤ a) (ha2 : a < 112)
    (hb1 : 100 ≤ b) (hb2 : b < 112) : coeffF [a, b] = lookCoarse a b := by
  rw [coeffF_of_all_lt [a, b] (by intro x hx; rcases List.mem_cons.mp hx with rfl | hx <;> [omega; (simp at hx; omega)])]
  simp only [encK, List.foldr_cons, List.foldr_nil, mul_zero, add_zero]
  have ha' : a = 100 + (a - 100) := by omega
  have hb' : b = 100 + (b - 100) := by omega
  rw [ha', hb']
  exact (lookCoarse_eq (a - 100) (by omega) (b - 100) (by omega)).symm

private theorem sumSub1F_eq (l : List ℕ) (hl : ∀ x ∈ l, x < 16) :
    ((l.sublistsLen 1).map coeffF).sum = sumSub1F l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := hl a (by simp)
    have ht : ∀ x ∈ t, x < 16 := fun x hx => hl x (by simp [hx])
    rw [List.sublistsLen_succ_cons, List.map_append, List.sum_append, ih ht,
      List.sublistsLen_zero, List.map_cons, List.map_nil, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, coeffF_singleton_eq a ha, sumSub1F, add_comm]

private theorem sumSub2FAux_eq (a : ℕ) (ha : a < 16) (l : List ℕ) (hl : ∀ x ∈ l, x < 16) :
    (((l.sublistsLen 1).map (a :: ·)).map coeffF).sum = sumSub2FAux a l := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    have hb := hl b (by simp)
    have ht : ∀ x ∈ t, x < 16 := fun x hx => hl x (by simp [hx])
    rw [List.sublistsLen_succ_cons, List.map_append, List.map_append, List.sum_append, ih ht,
      List.sublistsLen_zero, List.map_cons, List.map_nil, List.map_cons, List.map_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      coeffF_pair_eq a b ha hb, sumSub2FAux, add_comm]

private theorem sumSub2F_eq (l : List ℕ) (hl : ∀ x ∈ l, x < 16) :
    ((l.sublistsLen 2).map coeffF).sum = sumSub2F l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := hl a (by simp)
    have ht : ∀ x ∈ t, x < 16 := fun x hx => hl x (by simp [hx])
    rw [List.sublistsLen_succ_cons, List.map_append, List.sum_append, ih ht,
      sumSub2FAux_eq a ha t ht, sumSub2F, add_comm]

private theorem sumSub3FAux2_eq (a b : ℕ) (ha : a < 16) (hb : b < 16)
    (l : List ℕ) (hl : ∀ x ∈ l, x < 16) :
    (((l.sublistsLen 1).map (fun s => a :: b :: s)).map coeffF).sum = sumSub3FAux2 a b l := by
  induction l with
  | nil => rfl
  | cons c t ih =>
    have hc := hl c (by simp)
    have ht : ∀ x ∈ t, x < 16 := fun x hx => hl x (by simp [hx])
    rw [List.sublistsLen_succ_cons, List.map_append, List.map_append, List.sum_append, ih ht,
      List.sublistsLen_zero, List.map_cons, List.map_nil, List.map_cons, List.map_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      coeffF_triple_eq a b c ha hb hc, sumSub3FAux2, add_comm]

private theorem sumSub3FAux1_eq (a : ℕ) (ha : a < 16) (l : List ℕ) (hl : ∀ x ∈ l, x < 16) :
    (((l.sublistsLen 2).map (a :: ·)).map coeffF).sum = sumSub3FAux1 a l := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    have hb := hl b (by simp)
    have ht : ∀ x ∈ t, x < 16 := fun x hx => hl x (by simp [hx])
    rw [List.sublistsLen_succ_cons, List.map_append, List.map_append, List.sum_append, ih ht]
    have hmap : ((t.sublistsLen 1).map (List.cons b)).map (List.cons a) = (t.sublistsLen 1).map (fun s => a :: b :: s) := by
      rw [List.map_map]; rfl
    rw [hmap, sumSub3FAux2_eq a b ha hb t ht, sumSub3FAux1, add_comm]

private theorem sumSub3F_eq (l : List ℕ) (hl : ∀ x ∈ l, x < 16) :
    ((l.sublistsLen 3).map coeffF).sum = sumSub3F l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := hl a (by simp)
    have ht : ∀ x ∈ t, x < 16 := fun x hx => hl x (by simp [hx])
    rw [List.sublistsLen_succ_cons, List.map_append, List.sum_append, ih ht,
      sumSub3FAux1_eq a ha t ht, sumSub3F, add_comm]

private theorem sumSub4FAux3_eq (a b c : ℕ) (ha : a < 16) (hb : b < 16) (hc : c < 16)
    (l : List ℕ) (hl : ∀ x ∈ l, x < 16) :
    (((l.sublistsLen 1).map (fun s => a :: b :: c :: s)).map coeffF).sum =
      sumSub4FAux3 a b c l := by
  induction l with
  | nil => rfl
  | cons d t ih =>
    have hd := hl d (by simp)
    have ht : ∀ x ∈ t, x < 16 := fun x hx => hl x (by simp [hx])
    rw [List.sublistsLen_succ_cons, List.map_append, List.map_append, List.sum_append, ih ht,
      List.sublistsLen_zero, List.map_cons, List.map_nil, List.map_cons, List.map_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      coeffF_quad_eq a b c d ha hb hc hd, sumSub4FAux3, add_comm]

private theorem sumSub4FAux2_eq (a b : ℕ) (ha : a < 16) (hb : b < 16)
    (l : List ℕ) (hl : ∀ x ∈ l, x < 16) :
    (((l.sublistsLen 2).map (fun s => a :: b :: s)).map coeffF).sum = sumSub4FAux2 a b l := by
  induction l with
  | nil => rfl
  | cons c t ih =>
    have hc := hl c (by simp)
    have ht : ∀ x ∈ t, x < 16 := fun x hx => hl x (by simp [hx])
    rw [List.sublistsLen_succ_cons, List.map_append, List.map_append, List.sum_append, ih ht]
    have hmap : ((t.sublistsLen 1).map (List.cons c)).map (fun s => a :: b :: s) = (t.sublistsLen 1).map (fun s => a :: b :: c :: s) := by
      rw [List.map_map]; rfl
    rw [hmap, sumSub4FAux3_eq a b c ha hb hc t ht, sumSub4FAux2, add_comm]

private theorem sumSub4FAux1_eq (a : ℕ) (ha : a < 16) (l : List ℕ) (hl : ∀ x ∈ l, x < 16) :
    (((l.sublistsLen 3).map (a :: ·)).map coeffF).sum = sumSub4FAux1 a l := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    have hb := hl b (by simp)
    have ht : ∀ x ∈ t, x < 16 := fun x hx => hl x (by simp [hx])
    rw [List.sublistsLen_succ_cons, List.map_append, List.map_append, List.sum_append, ih ht]
    have hmap : ((t.sublistsLen 2).map (List.cons b)).map (List.cons a) = (t.sublistsLen 2).map (fun s => a :: b :: s) := by
      rw [List.map_map]; rfl
    rw [hmap, sumSub4FAux2_eq a b ha hb t ht, sumSub4FAux1, add_comm]

private theorem sumSub4F_eq (l : List ℕ) (hl : ∀ x ∈ l, x < 16) :
    ((l.sublistsLen 4).map coeffF).sum = sumSub4F l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := hl a (by simp)
    have ht : ∀ x ∈ t, x < 16 := fun x hx => hl x (by simp [hx])
    rw [List.sublistsLen_succ_cons, List.map_append, List.sum_append, ih ht,
      sumSub4FAux1_eq a ha t ht, sumSub4F, add_comm]

private theorem sumCoarseAux_eq (a : ℕ) (ha1 : 100 ≤ a) (ha2 : a < 112)
    (l : List ℕ) (hl : ∀ x ∈ l, 100 ≤ x ∧ x < 112) :
    (((l.sublistsLen 1).map (a :: ·)).map coeffF).sum = sumCoarseAux a l := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    have hb := hl b (by simp)
    have ht : ∀ x ∈ t, 100 ≤ x ∧ x < 112 := fun x hx => hl x (by simp [hx])
    rw [List.sublistsLen_succ_cons, List.map_append, List.map_append, List.sum_append, ih ht,
      List.sublistsLen_zero, List.map_cons, List.map_nil, List.map_cons, List.map_nil,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      coeffF_coarse_eq a b ha1 ha2 hb.1 hb.2, sumCoarseAux, add_comm]

private theorem sumCoarse_eq (l : List ℕ) (hl : ∀ x ∈ l, 100 ≤ x ∧ x < 112) :
    ((l.sublistsLen 2).map coeffF).sum = sumCoarse l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := hl a (by simp)
    have ht : ∀ x ∈ t, 100 ≤ x ∧ x < 112 := fun x hx => hl x (by simp [hx])
    rw [List.sublistsLen_succ_cons, List.map_append, List.sum_append, ih ht,
      sumCoarseAux_eq a ha.1 ha.2 t ht, sumCoarse, add_comm]

theorem patternUnits_eq_unitsFastK (s : List ℕ) (hpw : s.Pairwise (· ≤ ·)) :
    SignedWeight.patternUnits s = unitsFastK s := by
  rw [patternUnits_eq_fast]
  unfold unitsWith unitsFastK
  rw [List.Pairwise.insertionSort_eq hpw]
  dsimp only
  set tagged := s.filter (fun x => decide (x < 16))
  have htag : ∀ x ∈ tagged, x < 16 := by
    intro x hx
    simp only [tagged, List.mem_filter, decide_eq_true_eq] at hx
    exact hx.2
  have h1 := sumSub1F_eq tagged htag
  have h2 := sumSub2F_eq tagged htag
  have h3 := sumSub3F_eq tagged htag
  have h4 := sumSub4F_eq tagged htag
  have hcmap : tagged.map SignedWeight.coarseKey = tagged.map coarseKeyK := by
    apply List.map_congr_left
    intro x hx
    exact (coarseKeyK_eq x (htag x hx)).symm
  have hcbounds : ∀ x ∈ tagged.map coarseKeyK, 100 ≤ x ∧ x < 112 := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    exact coarseKeyK_bounds t (htag t ht)
  have hcoarse := sumCoarse_eq (tagged.map coarseKeyK) hcbounds
  have hupper : ((s.filter (fun j => decide (16 ≤ j ∧ j < 24))).map fun j => coeffF [j]).sum = 0 := by
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    simp only [List.mem_filter, decide_eq_true_eq] at hj
    exact coeffF_upper_zero j hj.2.1 hj.2.2
  have h0 : (if 0 ∈ s then coeffF [2001] else 0) =
      (if s.contains 0 = true then 53207547 else 0) := by
    by_cases h : 0 ∈ s <;> simp [h, coeffF_2001_eq]
  have hsub : ([1, 2, 3, 4].map fun t => ((tagged.sublistsLen t).map coeffF).sum).sum =
      sumSub1F tagged + sumSub2F tagged + sumSub3F tagged + sumSub4F tagged := by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, h1, h2, h3, h4]
    omega
  rw [h0, hsub, hcmap, hcoarse, hupper, add_zero]
  change 18 * (10000000 : ℤ) - _ + _ + _ = _
  omega


/-! ### Part 3: Uniform upper bound on `max (signedWeight N m) 0` for `length < 12` -/

private theorem look1_le : ∀ a < 16, look1 a ≤ 200000000 := by decide +kernel
private theorem look2_le : ∀ a < 16, ∀ b < 16, look2 a b ≤ 200000000 := by decide +kernel
private theorem look3_0_le : ∀ b < 16, ∀ c < 16, look3 0 b c ≤ 200000000 := by decide +kernel
private theorem look3_1_le : ∀ b < 16, ∀ c < 16, look3 1 b c ≤ 200000000 := by decide +kernel
private theorem look3_2_le : ∀ b < 16, ∀ c < 16, look3 2 b c ≤ 200000000 := by decide +kernel
private theorem look3_3_le : ∀ b < 16, ∀ c < 16, look3 3 b c ≤ 200000000 := by decide +kernel
private theorem look3_le (a : ℕ) (_ha : a < 16) (b : ℕ) (hb : b < 16) (c : ℕ) (hc : c < 16) :
    look3 a b c ≤ 200000000 := by
  match a with
  | 0 => exact look3_0_le b hb c hc
  | 1 => exact look3_1_le b hb c hc
  | 2 => exact look3_2_le b hb c hc
  | 3 => exact look3_3_le b hb c hc
  | _ + 4 => simp [look3]
private theorem lookCoarse_le :
    ∀ a < 16, ∀ b < 16, lookCoarse (coarseKeyK a) (coarseKeyK b) ≤ 200000000 := by decide +kernel

private theorem look4_le (a b c d : ℕ) : look4 a b c d ≤ 200000000 := by
  unfold look4; split <;> omega

private theorem sumSub1F_le (l : List ℕ) (hl : ∀ x ∈ l, x < 16) :
    sumSub1F l ≤ (l.length : ℤ) * 200000000 := by
  induction l with
  | nil => simp [sumSub1F]
  | cons a t ih =>
    have ha := look1_le a (hl a (by simp))
    have ht := ih (fun x hx => hl x (by simp [hx]))
    simp only [sumSub1F, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private theorem sumSub2FAux_le (a : ℕ) (ha : a < 16) (l : List ℕ) (hl : ∀ x ∈ l, x < 16) :
    sumSub2FAux a l ≤ (l.length : ℤ) * 200000000 := by
  induction l with
  | nil => simp [sumSub2FAux]
  | cons b t ih =>
    have hb := look2_le a ha b (hl b (by simp))
    have ht := ih (fun x hx => hl x (by simp [hx]))
    simp only [sumSub2FAux, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private theorem sumSub2F_le (l : List ℕ) (hl : ∀ x ∈ l, x < 16) :
    sumSub2F l ≤ (l.length : ℤ) ^ 2 * 200000000 := by
  induction l with
  | nil => simp [sumSub2F]
  | cons a t ih =>
    have ha := hl a (by simp)
    have ht_mem : ∀ x ∈ t, x < 16 := fun x hx => hl x (by simp [hx])
    have h1 := sumSub2FAux_le a ha t ht_mem
    have h2 := ih ht_mem
    simp only [sumSub2F, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

private theorem sumSub3FAux2_le (a b : ℕ) (ha : a < 16) (hb : b < 16)
    (l : List ℕ) (hl : ∀ x ∈ l, x < 16) :
    sumSub3FAux2 a b l ≤ (l.length : ℤ) * 200000000 := by
  induction l with
  | nil => simp [sumSub3FAux2]
  | cons c t ih =>
    have hc := look3_le a ha b hb c (hl c (by simp))
    have ht := ih (fun x hx => hl x (by simp [hx]))
    simp only [sumSub3FAux2, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private theorem sumSub3FAux1_le (a : ℕ) (ha : a < 16) (l : List ℕ) (hl : ∀ x ∈ l, x < 16) :
    sumSub3FAux1 a l ≤ (l.length : ℤ) ^ 2 * 200000000 := by
  induction l with
  | nil => simp [sumSub3FAux1]
  | cons b t ih =>
    have hb := hl b (by simp)
    have ht_mem : ∀ x ∈ t, x < 16 := fun x hx => hl x (by simp [hx])
    have h1 := sumSub3FAux2_le a b ha hb t ht_mem
    have h2 := ih ht_mem
    simp only [sumSub3FAux1, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

private theorem sumSub3F_le (l : List ℕ) (hl : ∀ x ∈ l, x < 16) :
    sumSub3F l ≤ (l.length : ℤ) ^ 3 * 200000000 := by
  induction l with
  | nil => simp [sumSub3F]
  | cons a t ih =>
    have ha := hl a (by simp)
    have ht_mem : ∀ x ∈ t, x < 16 := fun x hx => hl x (by simp [hx])
    have h1 := sumSub3FAux1_le a ha t ht_mem
    have h2 := ih ht_mem
    simp only [sumSub3F, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hnn : (0 : ℤ) ≤ t.length := Nat.cast_nonneg _
    nlinarith [sq_nonneg (t.length : ℤ)]

private theorem sumSub4FAux3_le (a b c : ℕ) (l : List ℕ) :
    sumSub4FAux3 a b c l ≤ (l.length : ℤ) * 200000000 := by
  induction l with
  | nil => simp [sumSub4FAux3]
  | cons d t ih =>
    have hd := look4_le a b c d
    simp only [sumSub4FAux3, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private theorem sumSub4FAux2_le (a b : ℕ) (l : List ℕ) :
    sumSub4FAux2 a b l ≤ (l.length : ℤ) ^ 2 * 200000000 := by
  induction l with
  | nil => simp [sumSub4FAux2]
  | cons c t ih =>
    have h1 := sumSub4FAux3_le a b c t
    simp only [sumSub4FAux2, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

private theorem sumSub4FAux1_le (a : ℕ) (l : List ℕ) :
    sumSub4FAux1 a l ≤ (l.length : ℤ) ^ 3 * 200000000 := by
  induction l with
  | nil => simp [sumSub4FAux1]
  | cons b t ih =>
    have h1 := sumSub4FAux2_le a b t
    simp only [sumSub4FAux1, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hnn : (0 : ℤ) ≤ t.length := Nat.cast_nonneg _
    nlinarith [sq_nonneg (t.length : ℤ)]

private theorem sumSub4F_le (l : List ℕ) :
    sumSub4F l ≤ (l.length : ℤ) ^ 4 * 200000000 := by
  induction l with
  | nil => simp [sumSub4F]
  | cons a t ih =>
    have h1 := sumSub4FAux1_le a t
    simp only [sumSub4F, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hnn : (0 : ℤ) ≤ t.length := Nat.cast_nonneg _
    have hsq : (0 : ℤ) ≤ (t.length : ℤ) ^ 2 := sq_nonneg _
    have hcu : (0 : ℤ) ≤ (t.length : ℤ) ^ 3 := by nlinarith
    nlinarith

private theorem sumCoarseAux_map_le (a : ℕ) (ha : a < 16) (l : List ℕ) (hl : ∀ x ∈ l, x < 16) :
    sumCoarseAux (coarseKeyK a) (l.map coarseKeyK) ≤ (l.length : ℤ) * 200000000 := by
  induction l with
  | nil => simp [sumCoarseAux]
  | cons b t ih =>
    have hb := lookCoarse_le a ha b (hl b (by simp))
    have ht := ih (fun x hx => hl x (by simp [hx]))
    simp only [List.map_cons, sumCoarseAux, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private theorem sumCoarse_map_le (l : List ℕ) (hl : ∀ x ∈ l, x < 16) :
    sumCoarse (l.map coarseKeyK) ≤ (l.length : ℤ) ^ 2 * 200000000 := by
  induction l with
  | nil => simp [sumCoarse]
  | cons a t ih =>
    have ha := hl a (by simp)
    have ht_mem : ∀ x ∈ t, x < 16 := fun x hx => hl x (by simp [hx])
    have h1 := sumCoarseAux_map_le a ha t ht_mem
    have h2 := ih ht_mem
    simp only [List.map_cons, sumCoarse, List.length_cons, Nat.cast_add, Nat.cast_one]
    nlinarith

private theorem unitsFastK_le_of_length_lt_12 (s : List ℕ) (hlen : s.length < 12) :
    unitsFastK s ≤ 10 ^ 13 := by
  unfold unitsFastK
  dsimp only
  set tagged := s.filter (fun x => decide (x < 16))
  have htag : ∀ x ∈ tagged, x < 16 := by
    intro x hx; simp only [tagged, List.mem_filter, decide_eq_true_eq] at hx; exact hx.2
  have htl : (tagged.length : ℤ) ≤ 11 := by
    have : tagged.length ≤ s.length := List.length_filter_le _ _
    omega
  have htnn : (0 : ℤ) ≤ tagged.length := Nat.cast_nonneg _
  have h1 := sumSub1F_le tagged htag
  have h2 := sumSub2F_le tagged htag
  have h3 := sumSub3F_le tagged htag
  have h4 := sumSub4F_le tagged
  have hc := sumCoarse_map_le tagged htag
  have hsub0 : (0 : ℤ) ≤ if s.contains 0 = true then 53207547 else 0 := by split <;> omega
  have hsq : (tagged.length : ℤ) ^ 2 ≤ 121 := by nlinarith
  have hcu : (tagged.length : ℤ) ^ 3 ≤ 1331 := by nlinarith
  have hq : (tagged.length : ℤ) ^ 4 ≤ 14641 := by nlinarith
  linarith

theorem max_signedWeight_le (N m : ℕ) (hlen : (sortedLabelsK N m).length < 12) :
    max (signedWeight N m) 0 ≤ (10 ^ 6 : ℝ) := by
  apply max_le _ (by norm_num)
  unfold signedWeight
  split_ifs with hR
  · have hs : SignedWeight.patternUnits (labels N m) = SignedWeight.patternUnits (sortedLabelsK N m) :=
      patternUnits_sort_bridge (labels N m)
    have hpw : (sortedLabelsK N m).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
    rw [hs, patternUnits_eq_unitsFastK _ hpw]
    have hu : (unitsFastK (sortedLabelsK N m) : ℝ) ≤ (10 : ℝ) ^ 13 := by
      exact_mod_cast unitsFastK_le_of_length_lt_12 _ hlen
    have hden : (weightDen : ℝ) = 10 ^ 7 := by unfold weightDen; norm_num
    rw [hden]
    linarith
  · norm_num


/-! ### Part 4: Band-label arithmetic (`bsOf`, `beOf`, `bandLabel`, `sortedLabelsK`) -/

private theorem bsOf_eq_bandStart : ∀ i < 25, (bsOf i : ℚ) / (bandDen : ℚ) = bandStart i := by
  decide +kernel

private theorem beOf_eq_bandStart : ∀ i < 24, (beOf i : ℚ) / (bandDen : ℚ) = bandStart (i + 1) := by
  decide +kernel

private theorem beOf_24 : beOf 24 = bandDen := rfl

theorem bandLabel_lt_25 (N q : ℕ) : bandLabel N q < 25 := by
  unfold bandLabel
  have hle : ((Finset.range 24).filter (fun k => ((bandStart (k + 1) : ℚ) : ℝ) ≤ logRatio N q)).card
      ≤ (Finset.range 24).card := Finset.card_filter_le _ _
  rw [Finset.card_range] at hle
  omega

private theorem bandStart_strictMono {i j : ℕ} (_hi : i < 25) (hj : j < 25) (hij : i < j) :
    ((bandStart i : ℚ) : ℝ) < ((bandStart j : ℚ) : ℝ) := by
  have hq : bandStart i < bandStart j := by
    have haux : ∀ b < 25, ∀ a < b, bandStart a < bandStart b := by decide +kernel
    exact haux j hj i hij
  exact_mod_cast hq

private theorem bandLabel_eq_card_Iio (N q : ℕ) :
    bandLabel N q = ((Finset.range 24).filter (fun k => ((bandStart (k + 1) : ℚ) : ℝ) ≤ logRatio N q)).card :=
  rfl

/-- Characterization of `bandLabel N q`: `e_{i} ≤ logRatio N q < e_{i+1}` (for `i < 24`),
and `e_{24} ≤ logRatio N q` when `i = 24`. -/
private theorem bsOf_le_logRatio (N q : ℕ) (hrough : ((roughExp : ℚ) : ℝ) ≤ logRatio N q) :
    (bsOf (bandLabel N q) : ℝ) / (bandDen : ℝ) ≤ logRatio N q := by
  set i := bandLabel N q
  have hi25 : i < 25 := bandLabel_lt_25 N q
  have hcast : (bsOf i : ℝ) / (bandDen : ℝ) = ((bandStart i : ℚ) : ℝ) := by
    have hq := congrArg ((↑) : ℚ → ℝ) (bsOf_eq_bandStart i hi25)
    simpa using hq
  rw [hcast]
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · rw [h0, bandStart_zero]; exact hrough
  · set S := (Finset.range 24).filter (fun k => ((bandStart (k + 1) : ℚ) : ℝ) ≤ logRatio N q)
    have hScard : S.card = i := rfl
    by_contra hlt
    push Not at hlt
    have hsub : S ⊆ Finset.range (i - 1) := by
      intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_range] at hk ⊢
      by_contra hge
      push Not at hge
      have hle : i ≤ k + 1 := by omega
      have h1 : ((bandStart i : ℚ) : ℝ) ≤ ((bandStart (k + 1) : ℚ) : ℝ) := by
        rcases eq_or_lt_of_le hle with heq | hlt'
        · rw [heq]
        · exact (bandStart_strictMono hi25 (by omega) hlt').le
      linarith
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range, hScard] at hcard
    omega

private theorem logRatio_lt_beOf (N q : ℕ) (hN : 1 < N) (hqN : q < N) :
    logRatio N q < (beOf (bandLabel N q) : ℝ) / (bandDen : ℝ) := by
  set i := bandLabel N q
  have hi25 : i < 25 := bandLabel_lt_25 N q
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi25) with h24 | hi24
  · rw [h24, beOf_24, div_self (by norm_num [bandDen])]
    unfold logRatio
    have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
    rw [div_lt_one hlogN]
    rcases Nat.eq_zero_or_pos q with rfl | hqpos
    · rw [Nat.cast_zero, Real.log_zero]; exact hlogN
    · exact Real.log_lt_log (by exact_mod_cast hqpos) (by exact_mod_cast hqN)
  · have hcast : (beOf i : ℝ) / (bandDen : ℝ) = ((bandStart (i + 1) : ℚ) : ℝ) := by
      have hq := congrArg ((↑) : ℚ → ℝ) (beOf_eq_bandStart i hi24)
      simpa using hq
    rw [hcast]
    by_contra hge
    push Not at hge
    set S := (Finset.range 24).filter (fun k => ((bandStart (k + 1) : ℚ) : ℝ) ≤ logRatio N q)
    have hScard : S.card = i := rfl
    have hsub : Finset.range (i + 1) ⊆ S := by
      intro k hk
      rw [Finset.mem_range] at hk
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      have hle : k + 1 ≤ i + 1 := by omega
      rcases eq_or_lt_of_le hle with heq | hlt'
      · rw [heq]; exact hge
      · exact le_trans (bandStart_strictMono (by omega) (by omega) hlt').le hge
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range, hScard] at hcard
    omega

private theorem bandLabel_mono {N q₁ q₂ : ℕ} (hN : 1 < N) (hq₁ : 0 < q₁) (h : q₁ ≤ q₂) :
    bandLabel N q₁ ≤ bandLabel N q₂ := by
  unfold bandLabel
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  refine ⟨hk.1, le_trans hk.2 ?_⟩
  unfold logRatio
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast hq₁) (by exact_mod_cast h)) hlogN.le

/-- `sortedLabelsK N m` is a permutation of `(m.primeFactors.sort (· ≤ ·)).map (bandLabel N)` —
and in fact equals it directly since `bandLabel N` is monotone! -/
theorem sortedLabelsK_eq_map_sort (N m : ℕ) (hN : 1 < N) :
    sortedLabelsK N m = (m.primeFactors.sort (· ≤ ·)).map (bandLabel N) := by
  have hperm_list : m.primeFactorsList.dedup.Perm (m.primeFactors.sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (Finset.sort_nodup _ _)).mpr ?_
    intro x
    rw [List.mem_dedup, Finset.mem_sort, Nat.mem_primeFactorsList']
    constructor
    · intro h; exact Nat.mem_primeFactors.mpr ⟨h.1, h.2.1, h.2.2⟩
    · intro h; rcases Nat.mem_primeFactors.mp h with ⟨h1, h2, h3⟩; exact ⟨h1, h2, h3⟩
  have hperm_labels : (sortedLabelsK N m).Perm ((m.primeFactors.sort (· ≤ ·)).map (bandLabel N)) :=
    (List.perm_insertionSort _ _).trans (hperm_list.map (bandLabel N))
  have hpw1 : (sortedLabelsK N m).Pairwise (· ≤ ·) := List.pairwise_insertionSort _ _
  have hpw2 : ((m.primeFactors.sort (· ≤ ·)).map (bandLabel N)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    have hsort : (m.primeFactors.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    refine hsort.imp_of_mem ?_
    intro a b ha hb hab
    rw [Finset.mem_sort] at ha
    exact bandLabel_mono hN (Nat.prime_of_mem_primeFactors ha).pos hab
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hpw1 hpw2 hperm_labels

private theorem sum_logRatio_primeFactors_lt (N m : ℕ) (hN : 1 < N) (hm0 : 0 < m) (hmN : m < N) :
    ∑ q ∈ m.primeFactors, logRatio N q < 1 := by
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hrad_dvd : (∏ q ∈ m.primeFactors, q) ∣ m := Nat.prod_primeFactors_dvd m
  have hrad_le : ∏ q ∈ m.primeFactors, q ≤ m := Nat.le_of_dvd hm0 hrad_dvd
  have hrad_lt : ∏ q ∈ m.primeFactors, q < N := lt_of_le_of_lt hrad_le hmN
  have hrad_pos : 0 < ∏ q ∈ m.primeFactors, q :=
    Finset.prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors hq).pos)
  unfold logRatio
  rw [← Finset.sum_div, div_lt_one hlogN,
    ← Real.log_prod (fun q hq => by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero),
    ← Nat.cast_prod]
  exact Real.log_lt_log (by exact_mod_cast hrad_pos) (by exact_mod_cast hrad_lt)

theorem sumBs_sortedLabelsK_lt (N m : ℕ) (hN : 1 < N) (hmN : m < N) (hR : IsRough N m) :
    sumBs (sortedLabelsK N m) < bandDen := by
  have hden : (0 : ℝ) < (bandDen : ℝ) := by norm_num [bandDen]
  have hreal : (sumBs (sortedLabelsK N m) : ℝ) / (bandDen : ℝ) < 1 := by
    rw [sortedLabelsK_eq_map_sort N m hN]
    unfold sumBs
    rw [List.map_map, Nat.cast_list_sum, List.map_map]
    have hsum_eq :
        ((m.primeFactors.sort (· ≤ ·)).map (fun q => (bsOf (bandLabel N q) : ℝ))).sum =
        ∑ q ∈ m.primeFactors, (bsOf (bandLabel N q) : ℝ) := by
      rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList m.primeFactors,
        Multiset.map_coe, Multiset.sum_coe]
      exact ((Finset.sort_perm_toList _ _).map _).sum_eq
    rw [show (((m.primeFactors.sort (· ≤ ·)).map ((Nat.cast : ℕ → ℝ) ∘ bsOf ∘ bandLabel N)).sum) =
        ∑ q ∈ m.primeFactors, (bsOf (bandLabel N q) : ℝ) from hsum_eq,
      Finset.sum_div]
    calc ∑ q ∈ m.primeFactors, (bsOf (bandLabel N q) : ℝ) / (bandDen : ℝ)
        ≤ ∑ q ∈ m.primeFactors, logRatio N q :=
          Finset.sum_le_sum (fun q hq => bsOf_le_logRatio N q (hR.2 q hq))
      _ < 1 := sum_logRatio_primeFactors_lt N m hN (lt_trans Nat.zero_lt_one hR.1) hmN
  have hlt : (sumBs (sortedLabelsK N m) : ℝ) < (bandDen : ℝ) := (div_lt_one hden).mp hreal
  exact_mod_cast hlt

theorem sortedLabelsK_length_lt_12 (N m : ℕ) (hN : 1 < N) (hmN : m < N) (hR : IsRough N m) :
    (sortedLabelsK N m).length < 12 := by
  refine length_lt_12_of_sumBs_lt (sortedLabelsK N m) ?_ (sumBs_sortedLabelsK_lt N m hN hmN hR)
  intro x hx
  rw [sortedLabelsK_eq_map_sort N m hN, List.mem_map] at hx
  obtain ⟨q, _, rfl⟩ := hx
  exact bandLabel_lt_25 N q

theorem sortedLabelsK_length_ge_3_of_squarefree (N m : ℕ) (hN : 1 < N)
    (hR : IsRough N m) (hsq : Squarefree m) (hnt : ¬ TwoFactor m) :
    3 ≤ (sortedLabelsK N m).length := by
  rw [sortedLabelsK_eq_map_sort N m hN, List.length_map, Finset.length_sort]
  by_contra hlt
  push Not at hlt
  have hprod : ∏ q ∈ m.primeFactors, q = m := Nat.prod_primeFactors_of_squarefree hsq
  have hcard : m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 ∨ m.primeFactors.card = 2 := by
    omega
  rcases hcard with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hprod
    have := hR.1; omega
  · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
    rw [hq, Finset.prod_singleton] at hprod
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (by rw [hq]; simp)
    rw [← hprod] at hnt
    exact hnt (Or.inl hqp)
  · obtain ⟨r, q, hrq, hset⟩ := Finset.card_eq_two.mp h2
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
    rw [hset, Finset.prod_pair hrq] at hprod
    rcases le_total r q with hle | hle
    · exact hnt (Or.inr ⟨r, q, hrp, hqp, hle, hprod.symm⟩)
    · exact hnt (Or.inr ⟨q, r, hqp, hrp, hle, by rw [mul_comm, hprod]⟩)


section Analytic
open scoped Classical

/-! ### Part 5: Analytic tail bounds (non-squarefree + `sumBe ≤ bandDen`) -/

/-- Telescoping bound `∑_{q ∈ Icc a b} 1 / q^2 ≤ 1 / (a - 1)` for `2 ≤ a`. -/
private theorem sum_inv_sq_Icc_le (a b : ℕ) (ha : 2 ≤ a) :
    ∑ q ∈ Finset.Icc a b, (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 / ((a : ℝ) - 1) := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty_of_lt hab, Finset.sum_empty]
    have : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
    positivity
  · push Not at hab
    have hterm : ∀ q ∈ Finset.Icc a b,
        (1 : ℝ) / ((q : ℝ) ^ 2) ≤ 1 / ((q : ℝ) - 1) - 1 / (q : ℝ) := by
      intro q hq
      rw [Finset.mem_Icc] at hq
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (show 2 ≤ q by omega)
      have hq0 : (0 : ℝ) < q := by linarith
      have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
      rw [div_sub_div _ _ hq1.ne' hq0.ne']
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc ∑ q ∈ Finset.Icc a b, (1 : ℝ) / ((q : ℝ) ^ 2)
        ≤ ∑ q ∈ Finset.Icc a b, (1 / ((q : ℝ) - 1) - 1 / (q : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 1 / ((a : ℝ) - 1) - 1 / (b : ℝ) := by
          clear hterm
          induction b, hab using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            rw [Finset.sum_Icc_succ_top (by omega), ih]
            push_cast
            ring
      _ ≤ 1 / ((a : ℝ) - 1) := by
          have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
          linarith

/-- Count of `p ∈ range N` with `IsRough N (N - p)` and `¬ Squarefree (N - p)` is at most
`N / (N^{417/5000} - 1)`. -/
theorem card_rough_nonsquarefree_le (N : ℕ) (hN2 : 2 ≤ N) (hL : (10000 : ℝ) ≤ Real.log N) :
    (((Finset.range N).filter (fun p => IsRough N (N - p) ∧ ¬ Squarefree (N - p))).card : ℝ)
      ≤ (N : ℝ) / ((N : ℝ) ^ (417 / 5000 : ℝ) - 1) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN : 0 < Real.log N := by linarith
  set Q0 : ℕ := Nat.ceil ((N : ℝ) ^ (417 / 5000 : ℝ))
  have hNa_gt2 : (2 : ℝ) < (N : ℝ) ^ (417 / 5000 : ℝ) := by
    rw [Real.rpow_def_of_pos hNpos]
    have : (1 : ℝ) < Real.log N * (417 / 5000) := by linarith
    have he := Real.exp_one_gt_d9
    calc (2 : ℝ) < Real.exp 1 := by linarith
      _ ≤ Real.exp (Real.log N * (417 / 5000)) := Real.exp_le_exp.mpr this.le
  have hQ0_ge3 : 3 ≤ Q0 := by
    have : (2 : ℝ) < (Q0 : ℝ) := lt_of_lt_of_le hNa_gt2 (Nat.le_ceil _)
    have : 2 < Q0 := by exact_mod_cast this
    omega
  have hQ0_ge : (N : ℝ) ^ (417 / 5000 : ℝ) ≤ Q0 := Nat.le_ceil _
  -- Every such p has a prime q with Q0 ≤ q ≤ N and q^2 ∣ (N - p)
  set Bad := (Finset.range N).filter (fun p => IsRough N (N - p) ∧ ¬ Squarefree (N - p))
  have hsub : Bad ⊆ (Finset.Icc Q0 N).biUnion
      (fun q => (Finset.range N).filter (fun p => q ^ 2 ∣ (N - p))) := by
    intro p hp
    simp only [Bad, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hpN, hR, hnsq⟩ := hp
    have hmpos : 0 < N - p := by omega
    have hnot : ¬ ∀ q : ℕ, q.Prime → ¬ q ^ 2 ∣ (N - p) := by
      intro hall
      exact hnsq ((Nat.squarefree_iff_prime_squarefree).mpr fun q hq => by
        have := hall q hq; simpa [sq] using this)
    push Not at hnot
    obtain ⟨q, hqp, hq2⟩ := hnot
    have hq_dvd : q ∣ (N - p) := dvd_trans (dvd_pow_self q (by norm_num)) hq2
    have hq_mem : q ∈ (N - p).primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hq_dvd, by omega⟩
    have hq_rough : ((roughExp : ℚ) : ℝ) ≤ logRatio N q := hR.2 q hq_mem
    have hq_rpow : (N : ℝ) ^ (417 / 5000 : ℝ) ≤ (q : ℝ) := by
      have hqpos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
      have hexp : (417 / 5000 : ℝ) ≤ ((roughExp : ℚ) : ℝ) := by
        unfold roughExp; push_cast; norm_num
      have hlogq : (417 / 5000 : ℝ) * Real.log N ≤ Real.log q := by
        have h1 : (417 / 5000 : ℝ) ≤ Real.log q / Real.log N := le_trans hexp hq_rough
        exact (le_div_iff₀ hlogN).mp h1
      rw [Real.rpow_def_of_pos hNpos, ← Real.exp_log hqpos]
      apply Real.exp_le_exp.mpr
      linarith
    have hq_ge : Q0 ≤ q := Nat.ceil_le.mpr hq_rpow
    have hq_le : q ≤ N := le_trans (Nat.le_of_dvd hmpos hq_dvd) (by omega)
    rw [Finset.mem_biUnion]
    exact ⟨q, Finset.mem_Icc.mpr ⟨hq_ge, hq_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpN, hq2⟩⟩
  have hfiber : ∀ q ∈ Finset.Icc Q0 N,
      (((Finset.range N).filter (fun p => q ^ 2 ∣ (N - p))).card : ℝ) ≤ (N : ℝ) / ((q : ℝ) ^ 2) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hqpos : 0 < q := by omega
    have hq2pos : 0 < q ^ 2 := by positivity
    -- Map p ↦ (N - p) / q^2 injectively into Finset.Icc 1 (N / q^2)
    have hcard : ((Finset.range N).filter (fun p => q ^ 2 ∣ (N - p))).card ≤ N / q ^ 2 := by
      have hinj : Set.InjOn (fun p => (N - p) / q ^ 2)
          (((Finset.range N).filter (fun p => q ^ 2 ∣ (N - p)) : Finset ℕ) : Set ℕ) := by
        intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂
        have h1 := Nat.div_mul_cancel hp₁.2
        have h2 := Nat.div_mul_cancel hp₂.2
        dsimp only at heq
        have : N - p₁ = N - p₂ := by
          calc N - p₁ = (N - p₁) / q ^ 2 * q ^ 2 := h1.symm
            _ = (N - p₂) / q ^ 2 * q ^ 2 := by rw [heq]
            _ = N - p₂ := h2
        omega
      have himg : ((Finset.range N).filter (fun p => q ^ 2 ∣ (N - p))).image
          (fun p => (N - p) / q ^ 2) ⊆ Finset.Icc 1 (N / q ^ 2) := by
        intro k hk
        rw [Finset.mem_image] at hk
        obtain ⟨p, hp, rfl⟩ := hk
        simp only [Finset.mem_filter, Finset.mem_range] at hp
        rw [Finset.mem_Icc]
        refine ⟨?_, Nat.div_le_div_right (by omega)⟩
        have hpos : 0 < N - p := by omega
        have hge : q ^ 2 ≤ N - p := Nat.le_of_dvd hpos hp.2
        exact (Nat.le_div_iff_mul_le hq2pos).mpr (by simpa using hge)
      calc ((Finset.range N).filter (fun p => q ^ 2 ∣ (N - p))).card
          = (((Finset.range N).filter (fun p => q ^ 2 ∣ (N - p))).image
              (fun p => (N - p) / q ^ 2)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (N / q ^ 2)).card := Finset.card_le_card himg
        _ = N / q ^ 2 := by simp
    calc (((Finset.range N).filter (fun p => q ^ 2 ∣ (N - p))).card : ℝ)
        ≤ (N / q ^ 2 : ℕ) := by exact_mod_cast hcard
      _ ≤ (N : ℝ) / ((q : ℝ) ^ 2) := by
          have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self N (q ^ 2)
  have h1 : (Bad.card : ℝ) ≤
      ∑ q ∈ Finset.Icc Q0 N, (N : ℝ) / ((q : ℝ) ^ 2) := by
    calc (Bad.card : ℝ)
        ≤ (((Finset.Icc Q0 N).biUnion
            (fun q => (Finset.range N).filter (fun p => q ^ 2 ∣ (N - p)))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ q ∈ Finset.Icc Q0 N,
            (((Finset.range N).filter (fun p => q ^ 2 ∣ (N - p))).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ q ∈ Finset.Icc Q0 N, (N : ℝ) / ((q : ℝ) ^ 2) := Finset.sum_le_sum hfiber
  have h2 : ∑ q ∈ Finset.Icc Q0 N, (N : ℝ) / ((q : ℝ) ^ 2)
      ≤ (N : ℝ) / ((Q0 : ℝ) - 1) := by
    have hmul : ∑ q ∈ Finset.Icc Q0 N, (N : ℝ) / ((q : ℝ) ^ 2) =
        (N : ℝ) * ∑ q ∈ Finset.Icc Q0 N, (1 : ℝ) / ((q : ℝ) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    rw [hmul, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le Q0 N (by omega)) hNpos.le
  have h3 : (N : ℝ) / ((Q0 : ℝ) - 1) ≤ (N : ℝ) / ((N : ℝ) ^ (417 / 5000 : ℝ) - 1) := by
    apply div_le_div_of_nonneg_left hNpos.le (by linarith) (by linarith)
  exact le_trans (le_trans h1 h2) h3

/-- Chebyshev prime count in a rough band `[N^{100/1149}, X]`:
at most `16 · X / log N` primes. -/
private theorem card_rough_primes_le (N : ℕ) (hN : 1 < N) (X : ℝ) (hX : 0 ≤ X) :
    (((Finset.Icc 2 (Nat.floor X)).filter
        (fun q => q.Prime ∧ ((roughExp : ℚ) : ℝ) ≤ logRatio N q)).card : ℝ)
      ≤ 16 * X / Real.log N := by
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  set S := (Finset.Icc 2 (Nat.floor X)).filter
      (fun q => q.Prime ∧ ((roughExp : ℚ) : ℝ) ≤ logRatio N q)
  have hlow : ∀ q ∈ S, (100 / 1149 : ℝ) * Real.log N ≤ Real.log q := by
    intro q hq
    simp only [S, Finset.mem_filter] at hq
    have h1 := hq.2.2
    unfold roughExp logRatio at h1
    push_cast at h1
    exact (le_div_iff₀ hlogN).mp h1
  have hsub : S ⊆ Nat.primesLE (Nat.floor X) := by
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hq
    simp only [Nat.primesLE, Nat.mem_primesBelow]
    exact ⟨Nat.lt_succ_of_le hq.1.2, hq.2.1⟩
  have hsum : (S.card : ℝ) * ((100 / 1149 : ℝ) * Real.log N) ≤ Chebyshev.theta (Nat.floor X : ℕ) := by
    calc (S.card : ℝ) * ((100 / 1149 : ℝ) * Real.log N)
        = ∑ _q ∈ S, ((100 / 1149 : ℝ) * Real.log N) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ S, Real.log q := Finset.sum_le_sum hlow
      _ ≤ ∑ q ∈ Nat.primesLE (Nat.floor X), Real.log q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => Real.log_natCast_nonneg q)
      _ = Chebyshev.theta (Nat.floor X : ℕ) := (Chebyshev.theta_eq_sum_primesLE_log (Nat.floor X)).symm
  have htheta : Chebyshev.theta (Nat.floor X : ℕ) ≤ Real.log 4 * X := by
    calc Chebyshev.theta (Nat.floor X : ℕ)
        ≤ Real.log 4 * (Nat.floor X : ℝ) := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
      _ ≤ Real.log 4 * X := mul_le_mul_of_nonneg_left (Nat.floor_le hX) (Real.log_nonneg (by norm_num))
  have hlog4 : Real.log 4 < 139 / 100 := by
    have h2 : Real.log 2 < 694 / 1000 := by linarith [Real.log_two_lt_d9]
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    linarith
  have h16 : Real.log 4 * (1149 / 100 : ℝ) ≤ 16 := by nlinarith
  have hstep : (S.card : ℝ) * ((100 / 1149 : ℝ) * Real.log N) ≤ Real.log 4 * X :=
    le_trans hsum htheta
  rw [le_div_iff₀ hlogN]
  nlinarith

/-- Product bound on lists `qs` of length `l.length` whose `i`-th entry lies in `P (l[i])`. -/
private theorem card_list_box_le (P : ℕ → Finset ℕ) :
    ∀ l : List ℕ, ∃ B : Finset (List ℕ),
      (∀ (qs : List ℕ) (hlen : qs.length = l.length),
        (∀ (i : ℕ) (hi : i < l.length), qs[i]'(by omega) ∈ P (l[i]'hi)) → qs ∈ B) ∧
      (B.card : ℝ) ≤ (l.map fun x => ((P x).card : ℝ)).prod
  | [] => ⟨{[]}, fun qs hlen _ => by
      cases qs with
      | nil => simp
      | cons _ _ => simp at hlen, by simp⟩
  | a :: t => by
    obtain ⟨Bt, hBt_mem, hBt_card⟩ := card_list_box_le P t
    refine ⟨(P a ×ˢ Bt).image (fun p => p.1 :: p.2), ?_, ?_⟩
    · intro qs hlen hcoord
      cases qs with
      | nil => simp at hlen
      | cons q qt =>
        rw [Finset.mem_image]
        refine ⟨(q, qt), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
        · exact hcoord 0 (by simp)
        · apply hBt_mem qt (by simp at hlen; omega)
          intro i hi
          exact hcoord (i + 1) (Nat.succ_lt_succ hi)
    · calc (((P a ×ˢ Bt).image (fun p => p.1 :: p.2)).card : ℝ)
          ≤ ((P a ×ˢ Bt).card : ℝ) := by exact_mod_cast Finset.card_image_le
        _ = ((P a).card : ℝ) * (Bt.card : ℝ) := by rw [Finset.card_product, Nat.cast_mul]
        _ ≤ ((P a).card : ℝ) * (t.map fun x => ((P x).card : ℝ)).prod :=
            mul_le_mul_of_nonneg_left hBt_card (Nat.cast_nonneg _)
        _ = ((a :: t).map fun x => ((P x).card : ℝ)).prod := by simp

/-- For a fixed pattern `l` with `3 ≤ l.length < 12` and `sumBe l ≤ bandDen`, the number of
squarefree rough `m < N` with `sortedLabelsK N m = l` is at most `16^11 · N / (log N)^3`. -/
theorem card_squarefree_of_pattern_le (N : ℕ) (hN : 1 < N) (hlog1 : 1 ≤ Real.log N)
    (l : List ℕ) (hlen3 : 3 ≤ l.length) (hlen12 : l.length < 12) (hbe : sumBe l ≤ bandDen) :
    (((Finset.range N).filter (fun m => Squarefree m ∧ IsRough N m ∧ sortedLabelsK N m = l)).card : ℝ)
      ≤ (16 : ℝ) ^ 11 * (N : ℝ) / (Real.log N) ^ 3 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN : 0 < Real.log N := by linarith
  have hden : (0 : ℝ) < (bandDen : ℝ) := by norm_num [bandDen]
  let P : ℕ → Finset ℕ := fun b =>
    (Finset.Icc 2 (Nat.floor ((N : ℝ) ^ ((beOf b : ℝ) / (bandDen : ℝ))))).filter
      (fun q => q.Prime ∧ ((roughExp : ℚ) : ℝ) ≤ logRatio N q)
  obtain ⟨B, hB_mem, hB_card⟩ := card_list_box_le P l
  set M := (Finset.range N).filter (fun m => Squarefree m ∧ IsRough N m ∧ sortedLabelsK N m = l)
  have hinj : Set.InjOn (fun m : ℕ => m.primeFactors.sort (· ≤ ·)) (M : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    simp only [M, Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
    dsimp only at heq
    have hpf : m₁.primeFactors = m₂.primeFactors := by
      ext q
      rw [← Finset.mem_sort (r := (· ≤ ·)), heq, Finset.mem_sort]
    rw [← Nat.prod_primeFactors_of_squarefree hm₁.2.1,
      ← Nat.prod_primeFactors_of_squarefree hm₂.2.1, hpf]
  have himg : M.image (fun m : ℕ => m.primeFactors.sort (· ≤ ·)) ⊆ B := by
    intro qs hqs
    rw [Finset.mem_image] at hqs
    obtain ⟨m, hm, rfl⟩ := hqs
    simp only [M, Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨hmN, _, hR, hlab⟩ := hm
    rw [sortedLabelsK_eq_map_sort N m hN] at hlab
    have hlen_eq : (m.primeFactors.sort (· ≤ ·)).length = l.length := by
      rw [← hlab, List.length_map]
    apply hB_mem _ hlen_eq
    intro i hi
    set q := (m.primeFactors.sort (· ≤ ·))[i]'(by omega)
    have hq_mem : q ∈ m.primeFactors :=
      (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _)
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hqN : q < N :=
      lt_of_le_of_lt (Nat.le_of_dvd (lt_trans Nat.zero_lt_one hR.1) (Nat.dvd_of_mem_primeFactors hq_mem)) hmN
    have hq_lab : bandLabel N q = l[i]'hi := by
      have := congrArg (fun xs => xs[i]?) hlab
      simp [hlen_eq, hi] at this
      exact this
    have hq_lt_be : logRatio N q < (beOf (l[i]'hi) : ℝ) / (bandDen : ℝ) := by
      rw [← hq_lab]; exact logRatio_lt_beOf N q hN hqN
    have hq_le_rpow : (q : ℝ) ≤ (N : ℝ) ^ ((beOf (l[i]'hi) : ℝ) / (bandDen : ℝ)) := by
      have hqpos : (0 : ℝ) < q := by exact_mod_cast hqp.pos
      have hlogq : Real.log q < ((beOf (l[i]'hi) : ℝ) / (bandDen : ℝ)) * Real.log N := by
        unfold logRatio at hq_lt_be
        exact (div_lt_iff₀ hlogN).mp hq_lt_be
      rw [Real.rpow_def_of_pos hNpos, ← Real.exp_log hqpos]
      exact Real.exp_le_exp.mpr (by linarith)
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hqp.two_le, Nat.le_floor hq_le_rpow⟩, hqp, hR.2 q hq_mem⟩
  have hM_le_B : (M.card : ℝ) ≤ (B.card : ℝ) := by
    rw [← Finset.card_image_of_injOn hinj]
    exact_mod_cast Finset.card_le_card himg
  have hprod_le : (l.map fun b => ((P b).card : ℝ)).prod ≤
      (l.map fun b => 16 * (N : ℝ) ^ ((beOf b : ℝ) / (bandDen : ℝ)) / Real.log N).prod := by
    have hgen : ∀ xs : List ℕ,
        (xs.map fun b => ((P b).card : ℝ)).prod ≤
        (xs.map fun b => 16 * (N : ℝ) ^ ((beOf b : ℝ) / (bandDen : ℝ)) / Real.log N).prod := by
      intro xs
      induction xs with
      | nil => simp
      | cons b t ih =>
        simp only [List.map_cons, List.prod_cons]
        have hb := card_rough_primes_le N hN ((N : ℝ) ^ ((beOf b : ℝ) / (bandDen : ℝ)))
          (Real.rpow_nonneg hNpos.le _)
        have hnn : 0 ≤ (t.map fun b => ((P b).card : ℝ)).prod :=
          List.prod_nonneg (fun _ hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact Nat.cast_nonneg _)
        exact mul_le_mul hb ih hnn (by positivity)
    exact hgen l
  have hprod_eval :
      (l.map fun b => 16 * (N : ℝ) ^ ((beOf b : ℝ) / (bandDen : ℝ)) / Real.log N).prod =
      (16 : ℝ) ^ l.length * (N : ℝ) ^ ((sumBe l : ℝ) / (bandDen : ℝ)) / (Real.log N) ^ l.length := by
    have hgen : ∀ xs : List ℕ,
        (xs.map fun b => 16 * (N : ℝ) ^ ((beOf b : ℝ) / (bandDen : ℝ)) / Real.log N).prod =
        (16 : ℝ) ^ xs.length * (N : ℝ) ^ ((sumBe xs : ℝ) / (bandDen : ℝ)) / (Real.log N) ^ xs.length := by
      intro xs
      induction xs with
      | nil => simp [sumBe]
      | cons b t ih =>
        simp only [List.map_cons, List.prod_cons, List.length_cons, sumBe, List.sum_cons,
          Nat.cast_add, add_div, Real.rpow_add hNpos, pow_succ] at ih ⊢
        rw [ih]
        ring
    exact hgen l
  have hNpow : (N : ℝ) ^ ((sumBe l : ℝ) / (bandDen : ℝ)) ≤ (N : ℝ) := by
    have hexp : (sumBe l : ℝ) / (bandDen : ℝ) ≤ 1 := by
      rw [div_le_one hden]; exact_mod_cast hbe
    calc (N : ℝ) ^ ((sumBe l : ℝ) / (bandDen : ℝ))
        ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) hexp
      _ = N := Real.rpow_one _
  have h16pow : (16 : ℝ) ^ l.length ≤ (16 : ℝ) ^ 11 :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hlogpow : (Real.log N) ^ 3 ≤ (Real.log N) ^ l.length :=
    pow_le_pow_right₀ hlog1 hlen3
  calc (M.card : ℝ)
      ≤ (B.card : ℝ) := hM_le_B
    _ ≤ (l.map fun b => ((P b).card : ℝ)).prod := hB_card
    _ ≤ (l.map fun b => 16 * (N : ℝ) ^ ((beOf b : ℝ) / (bandDen : ℝ)) / Real.log N).prod := hprod_le
    _ = (16 : ℝ) ^ l.length * (N : ℝ) ^ ((sumBe l : ℝ) / (bandDen : ℝ)) / (Real.log N) ^ l.length := hprod_eval
    _ ≤ (16 : ℝ) ^ 11 * (N : ℝ) / (Real.log N) ^ 3 := by
        apply div_le_div₀ (by positivity)
          (mul_le_mul h16pow hNpow (Real.rpow_nonneg hNpos.le _) (by positivity))
          (by positivity) hlogpow

/-- All lists of length `k` with entries `< 25`, as a `Finset (List ℕ)` of cardinality `≤ 25^k`. -/
def listsOver25 : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | k + 1 => ((Finset.range 25) ×ˢ listsOver25 k).image (fun p => p.1 :: p.2)

theorem mem_listsOver25 : ∀ (k : ℕ) (l : List ℕ),
    l.length = k → (∀ x ∈ l, x < 25) → l ∈ listsOver25 k
  | 0, [], _, _ => by simp [listsOver25]
  | 0, _ :: _, hlen, _ => by simp at hlen
  | k + 1, [], hlen, _ => by simp at hlen
  | k + 1, a :: t, hlen, hlt => by
    simp only [listsOver25, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    refine ⟨(a, t), ⟨hlt a (by simp), mem_listsOver25 k t (by simp at hlen; omega)
      (fun x hx => hlt x (by simp [hx]))⟩, rfl⟩

theorem card_listsOver25_le : ∀ k : ℕ, (listsOver25 k).card ≤ 25 ^ k
  | 0 => by simp [listsOver25]
  | k + 1 => by
    calc (listsOver25 (k + 1)).card
        ≤ ((Finset.range 25) ×ˢ listsOver25 k).card := Finset.card_image_le
      _ = 25 * (listsOver25 k).card := by rw [Finset.card_product, Finset.card_range]
      _ ≤ 25 * 25 ^ k := Nat.mul_le_mul_left 25 (card_listsOver25_le k)
      _ = 25 ^ (k + 1) := by ring

end Analytic

end GoldbachBelowTwo.Upper170.RestUpper
