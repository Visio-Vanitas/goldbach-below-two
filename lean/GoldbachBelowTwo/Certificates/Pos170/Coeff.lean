import GoldbachBelowTwo.Certificates.Pos170.Tables
import GoldbachBelowTwo.Certificates.SignedWeight.Defs

/-!
# Positive-part data of the `1 + 1.70` certificate: record type, cost formula, fast weight

* `PosPat` : one positive angular pattern of `advance-replay.py`:
  `b` (sorted band labels of the distinct prime factors), `W` (weight `× 10^7`, positive),
  `mNum` (mass `m = mNum / 10^15`, units `H_N`), `d`, `loc` (the replay's local improvements
  `d` and `local`), and for patterns containing band 15: `vNum` (`v = vNum/10^20`, mass of the
  first subinterval), `xs` (masses `x_i = xs_i / 10^20` of subintervals `1..19`), `sl` (slope)
  and `ceil` (optional rate ceiling).
* `PosPat.cost` : exactly the replay's contribution of the pattern to `cost`
  (`actual_positive_cost`), see `scripts/export_pos170.py`.
* `unitsWith`, `coeffF` : `patternUnits` with the coefficient lookup replaced by a bucketed
  lookup on the injective code `enc`; `coeffF_eq : coeffF = coeff`, hence
  `patternUnits_eq_fast : patternUnits l = unitsWith coeffF l`. This only speeds up the kernel
  check `PosPat.unitsOK` (`W = patternUnits b`, `W > 0`, labels `< 25`).
-/

namespace GoldbachBelowTwo.Pos170

open SignedWeight

/-- The upper-sieve coefficient `K = 6.633834718896`. -/
def K : ℚ := 414614669931 / 62500000000

/-- The floor slope `1536/233` of the replay. -/
def floorQ : ℚ := 1536 / 233

/-- The twenty deductions `pen_0 ≥ … ≥ pen_19` of the band-15 subintervals. -/
def pens : List ℚ := segs.map fun s => s.2.2.1

structure PosPat where
  b : List ℕ
  W : ℤ
  mNum : ℕ
  d : ℚ
  loc : ℚ
  vNum : ℕ
  xs : List ℕ
  sl : ℚ
  ceil : Option ℚ

namespace PosPat

/-- `w = W / 10^7`. -/
def w (e : PosPat) : ℚ := (e.W : ℚ) / 10000000

/-- Number of labels `15` in the pattern. -/
def r (e : PosPat) : ℕ := e.b.count 15

/-- The contribution of the pattern to `actual_positive_cost` (`advance-replay.py`). -/
def cost (e : PosPat) : ℚ :=
  let w := e.w
  let m : ℚ := (e.mNum : ℚ) / 1000000000000000
  if e.r = 0 then w * (K * m - max e.d e.loc) else
  let r : ℚ := e.r
  let a := min w (r * pens.headD 0)
  let vv : ℚ := (e.vNum : ℚ) / 100000000000000000000
  let z := ((pens.tail.zip e.xs).map fun p => min w (r * p.1) * ((p.2 : ℚ) / 100000000000000000000)).sum
  let Y := a * vv + z
  let o0 := w * e.d + e.sl * a * vv + floorQ * z
  let o1 := (w - a) * e.d + K * Y
  let more : List ℚ :=
    if e.d < e.loc then
      match e.ceil with
      | none => [(w - a) * e.loc + K * Y]
      | some c => [(w - a) * e.loc + K * Y, w * e.loc + (K - c) * Y]
    else []
  w * K * m - more.foldl max (max o0 o1)

end PosPat

/-- Decode a raw exported row
`[nb, *b, W, mNum, dN, dD, locN, locD, vNum, nx, *xs, slN, slD, cflag, cN, cD]`. -/
def decode (l : List ℕ) : PosPat :=
  let nb := l.headD 0
  let t := l.drop (1 + nb)
  let nx := t.getD 7 0
  let u := t.drop (8 + nx)
  { b := (l.drop 1).take nb
    W := (t.getD 0 0 : ℤ)
    mNum := t.getD 1 0
    d := mkRat (t.getD 2 0 : ℤ) (t.getD 3 1)
    loc := mkRat (t.getD 4 0 : ℤ) (t.getD 5 1)
    vNum := t.getD 6 0
    xs := (t.drop 8).take nx
    sl := mkRat (u.getD 0 0 : ℤ) (u.getD 1 1)
    ceil := if u.getD 2 0 = 0 then none else some (mkRat (u.getD 3 0 : ℤ) (u.getD 4 1)) }

/-- Injective (on entries `< 4095`) base-4096 code of a key. -/
def enc (l : List ℕ) : ℕ := l.foldr (fun x n => x + 1 + 4096 * n) 0

theorem enc_inj : ∀ l₁ l₂ : List ℕ, (∀ x ∈ l₁, x < 4095) → (∀ x ∈ l₂, x < 4095) →
    enc l₁ = enc l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: l₂, _, _, h => by simp [enc] at h; omega
  | x :: l₁, [], _, _, h => by simp [enc] at h
  | x :: l₁, y :: l₂, h₁, h₂, h => by
    have hx := h₁ x (by simp)
    have hy := h₂ y (by simp)
    simp only [enc, List.foldr_cons] at h
    have hxy : x = y := by omega
    have hl : enc l₁ = enc l₂ := by unfold enc; omega
    rw [hxy, enc_inj l₁ l₂ (fun z hz => h₁ z (by simp [hz])) (fun z hz => h₂ z (by simp [hz])) hl]

/-- The signed rows with encoded keys. -/
def encRows : List (ℕ × ℤ) := signedRows.map fun r => (enc r.1, r.2)

theorem buckets_eq : ∀ i < 16, buckets.getD i [] = encRows.filter (fun r => r.1 % 16 == i) := by
  decide +kernel

theorem signedRows_small : ∀ r ∈ signedRows, ∀ x ∈ r.1, x < 4095 := by decide +kernel

/-- Bucketed coefficient lookup by code. -/
def lookB (n : ℕ) : ℤ := (((buckets.getD (n % 16) []).filter (fun r => r.1 == n)).map Prod.snd).sum

/-- Fast coefficient lookup (falls back to `coeff` on keys with large entries). -/
def coeffF (c : List ℕ) : ℤ :=
  if c.all (fun x => decide (x < 4095)) then lookB (enc c) else coeff c

theorem lookB_eq (n : ℕ) : lookB n = ((encRows.filter (fun r => r.1 == n)).map Prod.snd).sum := by
  unfold lookB
  rw [buckets_eq _ (Nat.mod_lt _ (by norm_num)), List.filter_filter]
  congr 2
  apply List.filter_congr
  intro r _
  by_cases h : r.1 = n
  · simp [h]
  · simp [h]

theorem coeffF_eq : coeffF = coeff := by
  funext c
  unfold coeffF
  split_ifs with hc
  · rw [lookB_eq]
    unfold coeff encRows
    rw [List.filter_map, List.map_map]
    simp only [List.all_eq_true, decide_eq_true_eq] at hc
    congr 1
    have : (signedRows.filter ((fun r : ℕ × ℤ => r.1 == enc c) ∘ fun r => (enc r.1, r.2)))
        = signedRows.filter (fun r => decide (r.1 = c)) := by
      apply List.filter_congr
      intro r hr
      rw [Function.comp_apply, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      constructor
      · intro h; exact enc_inj _ _ (signedRows_small r hr) hc h
      · intro h; rw [h]
    rw [this]
    rfl
  · rfl

/-- `patternUnits` with a coefficient function as parameter. -/
def unitsWith (cf : List ℕ → ℤ) (l : List ℕ) : ℤ :=
  let s := l.insertionSort (· ≤ ·)
  let tagged := s.filter (fun x => decide (x < 16))
  18 * (weightDen : ℤ)
    - (if 0 ∈ s then cf [2001] else 0)
    + ([1, 2, 3, 4].map fun t => ((tagged.sublistsLen t).map cf).sum).sum
    + (((tagged.map coarseKey).sublistsLen 2).map cf).sum
    + ((s.filter (fun j => decide (16 ≤ j ∧ j < 24))).map fun j => cf [j]).sum

theorem patternUnits_eq_fast (l : List ℕ) : patternUnits l = unitsWith coeffF l := by
  rw [coeffF_eq]; rfl

/-- The kernel check on one pattern: `W = patternUnits b > 0`, labels `< 25`. -/
def PosPat.unitsOK (e : PosPat) : Bool :=
  decide (unitsWith coeffF e.b = e.W) && decide (0 < e.W) && e.b.all (fun x => decide (x < 25))

theorem PosPat.unitsOK_spec (e : PosPat) (h : e.unitsOK = true) :
    patternUnits e.b = e.W ∧ 0 < e.W ∧ ∀ x ∈ e.b, x < 25 := by
  simp only [PosPat.unitsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨(patternUnits_eq_fast _).trans h.1.1, h.1.2, h.2⟩

end GoldbachBelowTwo.Pos170
