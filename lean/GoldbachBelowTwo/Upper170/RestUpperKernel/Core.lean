set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

/-!
# Zero-Mathlib kernel certificate for `Pos170Premises.rest_upper`

Proves in pure `Init` (`decide +kernel`, zero Mathlib, zero `native_decide`) that among all
sorted band-label lists `l` over `0..24` with `l.length ≥ 3` and
`∑_{i ∈ l} bandStart i < 1 < ∑_{i ∈ l} bandEnd i`, **exact count `15629`** have
`unitsFastK l > 0` — matching the `15,629` distinct valid patterns in `Pos170.posPats`.

Uses a two-phase incremental DFS with monotonic early-exit (`loopSumUntil` / `loopFlatMapUntil`)
and pure `Bool`/`Nat.ble` branching, sharded so every `decide +kernel` checks `≤ 2500` DFS calls.
-/

namespace GoldbachBelowTwo.Upper170.RestUpperKernel

def bandDen : Nat := 18384000

def bsOf : Nat → Nat
  | 0 => 1600000 | 1 => 1930320 | 2 => 2196888 | 3 => 2472648 | 4 => 2624316
  | 5 => 2789772 | 6 => 3065532 | 7 => 3378060 | 8 => 3590625 | 9 => 3644628
  | 10 => 3704376 | 11 => 4039884 | 12 => 4223724 | 13 => 4435140 | 14 => 4701708
  | 15 => 4830396 | 16 => 5414088 | 17 => 5790960 | 18 => 6066720 | 19 => 6342480
  | 20 => 6618240 | 21 => 6894000 | 22 => 7169760 | 23 => 7353600 | 24 => 7569612
  | _ => 0

def beOf : Nat → Nat
  | 0 => 1930320 | 1 => 2196888 | 2 => 2472648 | 3 => 2624316 | 4 => 2789772
  | 5 => 3065532 | 6 => 3378060 | 7 => 3590625 | 8 => 3644628 | 9 => 3704376
  | 10 => 4039884 | 11 => 4223724 | 12 => 4435140 | 13 => 4701708 | 14 => 4830396
  | 15 => 5414088 | 16 => 5790960 | 17 => 6066720 | 18 => 6342480 | 19 => 6618240
  | 20 => 6894000 | 21 => 7169760 | 22 => 7353600 | 23 => 7569612 | 24 => 18384000
  | _ => 0

def sumBs (l : List Nat) : Nat := (l.map bsOf).sum
def sumBe (l : List Nat) : Nat := (l.map beOf).sum

def coarseKeyK : Nat → Nat
  | 0 => 100 | 1 => 100 | 2 => 100
  | 3 => 101 | 4 => 101
  | 5 => 102 | 6 => 102
  | 7 => 103 | 8 => 104 | 9 => 105 | 10 => 106
  | 11 => 107 | 12 => 108 | 13 => 109 | 14 => 110 | 15 => 111
  | _ => 100

def encK (l : List Nat) : Nat := l.foldr (fun x n => x + 1 + 4096 * n) 0

def bucketsK : List (List (Nat × Int)) := [
  [(16, -31698113)],
  [(1, -95094340), (4097, 63396226), (8193, 108679245), (12289, 100754717), (16385, 31612402), (20481, 27650137), (24577, 78113208), (28673, 70188679), (32769, 65283019), (36865, 61132075), (40961, 61132075), (45057, 58301887), (49153, 55471698), (53249, 46415094), (57345, 38490566), (61441, 30566038), (16781313, -31698113), (33558529, -76981132), (33562625, -69056604), (50335745, -69056604), (50339841, -61132075), (50343937, -53207547), (67112961, -58301887), (67117057, -50377358), (67121153, -43962264), (67125249, -34339623), (83890177, -54339623), (83894273, -46415094), (83898369, -39056604), (83902465, -31698113), (83906561, -28113208), (100667393, -46415094), (100671489, -38490566), (100675585, -34528302), (100679681, -33113208), (100683777, -26603774), (100687873, -13018868), (117444609, -38490566), (117448705, -32264151), (117452801, -28773585), (117456897, -21792453), (117460993, -15849057), (134221825, -33584906), (134225921, -28679245), (134230017, -24716981), (134234113, -13962264), (150999041, -30566038), (151003137, -25188679), (151007233, -16415094), (151011329, -5660377), (167776257, -30188679), (167780353, -24339623), (167784449, -16367925), (167788545, -2830189), (184553473, -28301887), (184557569, -18679245), (184561665, -10754717), (201330689, -23773585), (201334785, -15849057), (201338881, -7924528), (218107905, -14716981), (218112001, -6792453), (137455734785, 30150000), (134238209, -6037736), (234885121, -6792453)],
  [(2, -140377358), (8194, 100754717), (12290, 92830189), (16386, 23687873), (20482, 19725609), (24578, 70188679), (28674, 62264151), (32770, 57358491), (36866, 53207547), (40962, 53207547), (45058, 50377358), (49154, 47547170), (53250, 38490566), (57346, 30566038), (61442, 22641509), (33562626, -61132075), (50339842, -53207547), (50343938, -45660377), (67117058, -45094340), (67121154, -38679245), (67125250, -29056604), (83894274, -38867925), (83898370, -34905660), (83902466, -28207547), (83906562, -27358491), (100671490, -37358491), (100675586, -27735849), (100679682, -18396226), (100683778, -12075472), (117448706, -28301887), (117452802, -23867925), (117456898, -7924528), (134225922, -24716981), (134230018, -15283019), (151003138, -16415094), (151007234, -8490566), (167780354, -13962264), (167784450, -5660377), (184557570, -10754717), (184561666, -2830189), (201334786, -7924528), (2002, 53207547)],
  [(3, -132452830), (12291, 84905660), (16387, 15763345), (24579, 62264151), (28675, 54339623), (32771, 49433962), (36867, 45283019), (40963, 45283019), (45059, 42452830), (49155, 39622642), (53251, 30566038), (57347, 22641509), (50343939, -38490566), (67121155, -30943396), (67125251, -26037736), (83898371, -30566038), (83902467, -22735849), (83906563, -10188679), (100675587, -23773585), (100679683, -3962264), (117452803, -12735849), (134230019, -1886792), (20483, 11801081)],
  [(4, -121698113), (16388, 19526690), (20484, 15564426), (24580, 23687873), (28676, 15763345), (32772, 38679245), (36868, 34528302), (40964, 34528302), (45060, 31698113), (49156, 28867925), (53252, 19811321), (57348, 11886792), (67125252, -5094340), (83902468, -1132075)],
  [(5, -117735849), (24581, 19725609), (32773, 34716981), (36869, 30566038), (40965, 30566038), (45061, 27735849), (49157, 24905660), (53253, 15849057), (417893, 58387598), (20485, 11602162), (28677, 11801081)],
  [(6, -109811321), (24582, 39622642), (28678, 31698113), (32774, 26792453), (36870, 22641509), (40966, 22641509), (45062, 19811321), (49158, 16981132), (53254, 7924528), (417894, 43869536), (421990, 27821561)],
  [(7, -101886792), (28679, 23773585), (32775, 18867925), (36871, 14716981), (40967, 14716981), (45063, 11886792), (49159, 9056604)],
  [(8, -96981132), (32776, 13962264), (36872, 9811321), (40968, 9811321), (45064, 6981132)],
  [(9, -92830189), (36873, 5660377), (40969, 5660377), (45065, 2830189)],
  [(10, -92830189), (40970, 5660377)],
  [(11, -90000000)],
  [(12, -87169811)],
  [(13, -78113208)],
  [(14, -70188679)],
  [(15, -62264151)]]

def lookBK (n : Nat) : Int :=
  (((bucketsK.getD (n % 16) []).filter (fun r => r.1 == n)).map Prod.snd).sum

/-! ### Split O(1) coefficient tables (small functions to keep kernel AST tiny) -/

def look1 : Nat → Int
  | 0 => -95094340
  | 1 => -140377358
  | 2 => -132452830
  | 3 => -121698113
  | 4 => -117735849
  | 5 => -109811321
  | 6 => -101886792
  | 7 => -96981132
  | 8 => -92830189
  | 9 => -92830189
  | 10 => -90000000
  | 11 => -87169811
  | 12 => -78113208
  | 13 => -70188679
  | 14 => -62264151
  | 15 => -31698113
  | _ => 0

def look2_0 : Nat → Int
  | 0 => 63396226
  | 1 => 108679245
  | 2 => 100754717
  | 3 => 31612402
  | 4 => 27650137
  | 5 => 78113208
  | 6 => 70188679
  | 7 => 65283019
  | 8 => 61132075
  | 9 => 61132075
  | 10 => 58301887
  | 11 => 55471698
  | 12 => 46415094
  | 13 => 38490566
  | 14 => 30566038
  | _ => 0
def look2_1 : Nat → Int
  | 1 => 100754717
  | 2 => 92830189
  | 3 => 23687873
  | 4 => 19725609
  | 5 => 70188679
  | 6 => 62264151
  | 7 => 57358491
  | 8 => 53207547
  | 9 => 53207547
  | 10 => 50377358
  | 11 => 47547170
  | 12 => 38490566
  | 13 => 30566038
  | 14 => 22641509
  | _ => 0
def look2_2 : Nat → Int
  | 2 => 84905660
  | 3 => 15763345
  | 4 => 11801081
  | 5 => 62264151
  | 6 => 54339623
  | 7 => 49433962
  | 8 => 45283019
  | 9 => 45283019
  | 10 => 42452830
  | 11 => 39622642
  | 12 => 30566038
  | 13 => 22641509
  | _ => 0
def look2_3 : Nat → Int
  | 3 => 19526690
  | 4 => 15564426
  | 5 => 23687873
  | 6 => 15763345
  | 7 => 38679245
  | 8 => 34528302
  | 9 => 34528302
  | 10 => 31698113
  | 11 => 28867925
  | 12 => 19811321
  | 13 => 11886792
  | _ => 0
def look2_4 : Nat → Int
  | 4 => 11602162
  | 5 => 19725609
  | 6 => 11801081
  | 7 => 34716981
  | 8 => 30566038
  | 9 => 30566038
  | 10 => 27735849
  | 11 => 24905660
  | 12 => 15849057
  | _ => 0
def look2_5 : Nat → Int
  | 5 => 39622642
  | 6 => 31698113
  | 7 => 26792453
  | 8 => 22641509
  | 9 => 22641509
  | 10 => 19811321
  | 11 => 16981132
  | 12 => 7924528
  | _ => 0
def look2_6 : Nat → Int
  | 6 => 23773585
  | 7 => 18867925
  | 8 => 14716981
  | 9 => 14716981
  | 10 => 11886792
  | 11 => 9056604
  | _ => 0
def look2_7 : Nat → Int
  | 7 => 13962264
  | 8 => 9811321
  | 9 => 9811321
  | 10 => 6981132
  | _ => 0
def look2_8 : Nat → Int
  | 8 => 5660377
  | 9 => 5660377
  | 10 => 2830189
  | _ => 0
def look2_9 : Nat → Int
  | 9 => 5660377
  | _ => 0
def look2 (a b : Nat) : Int := match a with
  | 0 => look2_0 b
  | 1 => look2_1 b
  | 2 => look2_2 b
  | 3 => look2_3 b
  | 4 => look2_4 b
  | 5 => look2_5 b
  | 6 => look2_6 b
  | 7 => look2_7 b
  | 8 => look2_8 b
  | 9 => look2_9 b
  | _ => 0

def look3_0_0 : Nat → Int
  | 0 => -31698113
  | 1 => -76981132
  | 2 => -69056604
  | 3 => -58301887
  | 4 => -54339623
  | 5 => -46415094
  | 6 => -38490566
  | 7 => -33584906
  | 8 => -30566038
  | 9 => -30188679
  | 10 => -28301887
  | 11 => -23773585
  | 12 => -14716981
  | 13 => -6792453
  | _ => 0
def look3_0_1 : Nat → Int
  | 1 => -69056604
  | 2 => -61132075
  | 3 => -50377358
  | 4 => -46415094
  | 5 => -38490566
  | 6 => -32264151
  | 7 => -28679245
  | 8 => -25188679
  | 9 => -24339623
  | 10 => -18679245
  | 11 => -15849057
  | 12 => -6792453
  | _ => 0
def look3_0_2 : Nat → Int
  | 2 => -53207547
  | 3 => -43962264
  | 4 => -39056604
  | 5 => -34528302
  | 6 => -28773585
  | 7 => -24716981
  | 8 => -16415094
  | 9 => -16367925
  | 10 => -10754717
  | 11 => -7924528
  | _ => 0
def look3_0_3 : Nat → Int
  | 3 => -34339623
  | 4 => -31698113
  | 5 => -33113208
  | 6 => -21792453
  | 7 => -13962264
  | 8 => -5660377
  | 9 => -2830189
  | _ => 0
def look3_0_4 : Nat → Int
  | 4 => -28113208
  | 5 => -26603774
  | 6 => -15849057
  | 7 => -6037736
  | _ => 0
def look3_0_5 : Nat → Int
  | 5 => -13018868
  | _ => 0
def look3_0 (b c : Nat) : Int := match b with
  | 0 => look3_0_0 c
  | 1 => look3_0_1 c
  | 2 => look3_0_2 c
  | 3 => look3_0_3 c
  | 4 => look3_0_4 c
  | 5 => look3_0_5 c
  | _ => 0
def look3_1_1 : Nat → Int
  | 1 => -61132075
  | 2 => -53207547
  | 3 => -45094340
  | 4 => -38867925
  | 5 => -37358491
  | 6 => -28301887
  | 7 => -24716981
  | 8 => -16415094
  | 9 => -13962264
  | 10 => -10754717
  | 11 => -7924528
  | _ => 0
def look3_1_2 : Nat → Int
  | 2 => -45660377
  | 3 => -38679245
  | 4 => -34905660
  | 5 => -27735849
  | 6 => -23867925
  | 7 => -15283019
  | 8 => -8490566
  | 9 => -5660377
  | 10 => -2830189
  | _ => 0
def look3_1_3 : Nat → Int
  | 3 => -29056604
  | 4 => -28207547
  | 5 => -18396226
  | 6 => -7924528
  | _ => 0
def look3_1_4 : Nat → Int
  | 4 => -27358491
  | 5 => -12075472
  | _ => 0
def look3_1 (b c : Nat) : Int := match b with
  | 1 => look3_1_1 c
  | 2 => look3_1_2 c
  | 3 => look3_1_3 c
  | 4 => look3_1_4 c
  | _ => 0
def look3_2_2 : Nat → Int
  | 2 => -38490566
  | 3 => -30943396
  | 4 => -30566038
  | 5 => -23773585
  | 6 => -12735849
  | 7 => -1886792
  | _ => 0
def look3_2_3 : Nat → Int
  | 3 => -26037736
  | 4 => -22735849
  | 5 => -3962264
  | _ => 0
def look3_2_4 : Nat → Int
  | 4 => -10188679
  | _ => 0
def look3_2 (b c : Nat) : Int := match b with
  | 2 => look3_2_2 c
  | 3 => look3_2_3 c
  | 4 => look3_2_4 c
  | _ => 0
def look3_3_3 : Nat → Int
  | 3 => -5094340
  | 4 => -1132075
  | _ => 0
def look3_3 (b c : Nat) : Int := match b with
  | 3 => look3_3_3 c
  | _ => 0
def look3 (a b c : Nat) : Int := match a with
  | 0 => look3_0 b c
  | 1 => look3_1 b c
  | 2 => look3_2 b c
  | 3 => look3_3 b c
  | _ => 0

def look4 (a b c d : Nat) : Int := if a == 0 && b == 0 && c == 0 && d == 1 then 30150000 else 0

def lookCoarse (a b : Nat) : Int := match a, b with
  | 100, 101 => 58387598
  | 101, 101 => 43869536
  | 101, 102 => 27821561
  | _, _ => 0

theorem look1_eq : ∀ a, a < 24 → look1 a = lookBK (a + 1) := by decide +kernel
theorem look2_eq : ∀ a, a < 16 → ∀ b, b < 16 → look2 a b = lookBK (a + 1 + 4096 * (b + 1)) := by decide +kernel
private theorem look3_eq_0 : ∀ b, b < 16 → ∀ c, c < 16 → look3 0 b c = lookBK (0 + 1 + 4096 * (b + 1 + 4096 * (c + 1))) := by decide +kernel
private theorem look3_eq_1 : ∀ b, b < 16 → ∀ c, c < 16 → look3 1 b c = lookBK (1 + 1 + 4096 * (b + 1 + 4096 * (c + 1))) := by decide +kernel
private theorem look3_eq_2 : ∀ b, b < 16 → ∀ c, c < 16 → look3 2 b c = lookBK (2 + 1 + 4096 * (b + 1 + 4096 * (c + 1))) := by decide +kernel
private theorem look3_eq_3 : ∀ b, b < 16 → ∀ c, c < 16 → look3 3 b c = lookBK (3 + 1 + 4096 * (b + 1 + 4096 * (c + 1))) := by decide +kernel
private theorem buckets_ge_4096_sq_small :
    ∀ idx, idx < 16 → (bucketsK.getD idx []).all (fun r => decide (r.1 < 16777216 ∨ (r.1 % 4096) ≤ 4)) = true := by decide +kernel
private theorem buckets_ge_4096_cu :
    ∀ idx, idx < 16 → (bucketsK.getD idx []).all (fun r => decide (r.1 < 68719476736 ∨ r.1 = 137455734785)) = true := by decide +kernel
private theorem lookBK_4tuple_target : lookBK 137455734785 = 30150000 := by decide +kernel
theorem lookCoarse_eq : ∀ a, a < 12 → ∀ b, b < 12 → lookCoarse (100 + a) (100 + b) = lookBK (100 + a + 1 + 4096 * (100 + b + 1)) := by decide +kernel
theorem look2001_eq : lookBK 2002 = 53207547 := by decide +kernel
theorem look1_upper_zero : ∀ j, j < 24 → 16 ≤ j → look1 j = 0 := by decide +kernel

theorem look3_eq (a b c : Nat) (ha : a < 16) (hb : b < 16) (hc : c < 16) :
    look3 a b c = lookBK (a + 1 + 4096 * (b + 1 + 4096 * (c + 1))) := by
  match a with
  | 0 => exact look3_eq_0 b hb c hc
  | 1 => exact look3_eq_1 b hb c hc
  | 2 => exact look3_eq_2 b hb c hc
  | 3 => exact look3_eq_3 b hb c hc
  | a + 4 =>
    have hlo : 16777216 ≤ a + 4 + 1 + 4096 * (b + 1 + 4096 * (c + 1)) := by omega
    have hmod : (a + 4 + 1 + 4096 * (b + 1 + 4096 * (c + 1))) % 4096 = a + 5 := by omega
    have hall := buckets_ge_4096_sq_small
      ((a + 4 + 1 + 4096 * (b + 1 + 4096 * (c + 1))) % 16) (Nat.mod_lt _ (by omega))
    have hfilt : ((bucketsK.getD ((a + 4 + 1 + 4096 * (b + 1 + 4096 * (c + 1))) % 16) []).filter
        (fun r => r.1 == a + 4 + 1 + 4096 * (b + 1 + 4096 * (c + 1)))) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr hbeq
      have heq : r.1 = a + 4 + 1 + 4096 * (b + 1 + 4096 * (c + 1)) := by simpa using hbeq
      have hprop := List.all_eq_true.mp hall r hr
      simp only [decide_eq_true_eq] at hprop
      omega
    simp only [look3, lookBK, hfilt, List.map_nil, List.sum_nil]

theorem look4_eq (a b c d : Nat) (ha : a < 16) (hb : b < 16) (hc : c < 16) (hd : d < 16) :
    look4 a b c d = lookBK (a + 1 + 4096 * (b + 1 + 4096 * (c + 1 + 4096 * (d + 1)))) := by
  let code := a + 1 + 4096 * (b + 1 + 4096 * (c + 1 + 4096 * (d + 1)))
  change look4 a b c d = lookBK code
  by_cases h0 : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1
  · rcases h0 with ⟨rfl, rfl, rfl, rfl⟩
    simp only [look4, code]; exact lookBK_4tuple_target.symm
  · have hne : code ≠ 137455734785 := by omega
    have hge : 68719476736 ≤ code := by omega
    have hall := buckets_ge_4096_cu (code % 16) (Nat.mod_lt _ (by omega))
    have hfilt : ((bucketsK.getD (code % 16) []).filter (fun r => r.1 == code)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro r hr hbeq
      have heq : r.1 = code := by simpa using hbeq
      have hprop := List.all_eq_true.mp hall r hr
      simp only [decide_eq_true_eq] at hprop
      omega
    have hbf : (a == 0 && b == 0 && c == 0 && d == 1) = false := by
      cases eq_a : (a == 0) <;> cases eq_b : (b == 0) <;> cases eq_c : (c == 0) <;> cases eq_d : (d == 1) <;>
        simp_all
    simp only [look4, hbf, Bool.false_eq_true, ↓reduceIte, lookBK, hfilt, List.map_nil, List.sum_nil]

/-! ### Forward and incremental reverse weight evaluators -/

def sumSub1F : List Nat → Int
  | [] => 0
  | a :: t => look1 a + sumSub1F t

def sumSub2FAux (a : Nat) : List Nat → Int
  | [] => 0
  | b :: t => look2 a b + sumSub2FAux a t

def sumSub2F : List Nat → Int
  | [] => 0
  | a :: t => sumSub2FAux a t + sumSub2F t

def sumSub3FAux2 (a b : Nat) : List Nat → Int
  | [] => 0
  | c :: t => look3 a b c + sumSub3FAux2 a b t

def sumSub3FAux1 (a : Nat) : List Nat → Int
  | [] => 0
  | b :: t => sumSub3FAux2 a b t + sumSub3FAux1 a t

def sumSub3F : List Nat → Int
  | [] => 0
  | a :: t => sumSub3FAux1 a t + sumSub3F t

def sumSub4FAux3 (a b c : Nat) : List Nat → Int
  | [] => 0
  | d :: t => look4 a b c d + sumSub4FAux3 a b c t

def sumSub4FAux2 (a b : Nat) : List Nat → Int
  | [] => 0
  | c :: t => sumSub4FAux3 a b c t + sumSub4FAux2 a b t

def sumSub4FAux1 (a : Nat) : List Nat → Int
  | [] => 0
  | b :: t => sumSub4FAux2 a b t + sumSub4FAux1 a t

def sumSub4F : List Nat → Int
  | [] => 0
  | a :: t => sumSub4FAux1 a t + sumSub4F t

def sumCoarseAux (a : Nat) : List Nat → Int
  | [] => 0
  | b :: t => lookCoarse a b + sumCoarseAux a t

def sumCoarse : List Nat → Int
  | [] => 0
  | a :: t => sumCoarseAux a t + sumCoarse t

def unitsFastK (s : List Nat) : Int :=
  let tagged := s.filter (fun x => decide (x < 16))
  180000000
    - (if s.contains 0 then 53207547 else 0)
    + (sumSub1F tagged + sumSub2F tagged + sumSub3F tagged + sumSub4F tagged)
    + sumCoarse (tagged.map coarseKeyK)

def delta3 (b i : Nat) : List Nat → Int
  | [] => 0
  | a :: t => (if a < 4 then look3 a b i else 0) + delta3 b i t

def delta23 (i : Nat) : List Nat → Int
  | [] => 0
  | b :: t => look2 b i + lookCoarse (coarseKeyK b) (coarseKeyK i) + delta3 b i t + delta23 i t

def cnt0 : List Nat → Nat
  | [] => 0
  | a :: t => (if a == 0 then 1 else 0) + cnt0 t

def delta (i : Nat) (rev : List Nat) : Int :=
  look1 i
    - (if i == 0 && !rev.contains 0 then 53207547 else 0)
    + delta23 i rev
    + (if i == 1 then Int.ofNat (cnt0 rev * (cnt0 rev - 1) * (cnt0 rev - 2) / 6) * 30150000 else 0)

def unitsRev : List Nat → Int
  | [] => 180000000
  | i :: rev => unitsRev rev + delta i rev

/-! ### Equivalence `unitsRev rev = unitsFastK rev.reverse` (for `∀ x ∈ rev, x < 16`) -/

private theorem sumSub1F_append_singleton (l : List Nat) (i : Nat) :
    sumSub1F (l ++ [i]) = sumSub1F l + look1 i := by
  induction l with
  | nil => simp [sumSub1F]
  | cons a t ih => simp only [List.cons_append, sumSub1F, ih]; omega

private theorem sumSub2FAux_append_singleton (a : Nat) (l : List Nat) (i : Nat) :
    sumSub2FAux a (l ++ [i]) = sumSub2FAux a l + look2 a i := by
  induction l with
  | nil => simp [sumSub2FAux]
  | cons b t ih => simp only [List.cons_append, sumSub2FAux, ih]; omega

private theorem sumSub2F_append_singleton_aux : ∀ l : List Nat, ∀ i : Nat,
    sumSub2F (l ++ [i]) = sumSub2F l + (l.map (fun b => look2 b i)).sum
  | [], _ => by simp [sumSub2F, sumSub2FAux]
  | a :: t, i => by
    simp only [List.cons_append, sumSub2F, sumSub2FAux_append_singleton,
      sumSub2F_append_singleton_aux t i, List.map_cons, List.sum_cons]
    omega

private theorem sumCoarseAux_append_singleton (a : Nat) (l : List Nat) (i : Nat) :
    sumCoarseAux a (l ++ [i]) = sumCoarseAux a l + lookCoarse a i := by
  induction l with
  | nil => simp [sumCoarseAux]
  | cons b t ih => simp only [List.cons_append, sumCoarseAux, ih]; omega

private theorem sumCoarse_append_singleton : ∀ l : List Nat, ∀ i : Nat,
    sumCoarse (l ++ [i]) = sumCoarse l + (l.map (fun b => lookCoarse b i)).sum
  | [], _ => by simp [sumCoarse, sumCoarseAux]
  | a :: t, i => by
    simp only [List.cons_append, sumCoarse, sumCoarseAux_append_singleton,
      sumCoarse_append_singleton t i, List.map_cons, List.sum_cons]
    omega

private theorem sumSub3FAux2_append_singleton (a b : Nat) (l : List Nat) (i : Nat) :
    sumSub3FAux2 a b (l ++ [i]) = sumSub3FAux2 a b l + look3 a b i := by
  induction l with
  | nil => simp [sumSub3FAux2]
  | cons c t ih => simp only [List.cons_append, sumSub3FAux2, ih]; omega

private theorem sumSub3FAux1_append_singleton (a : Nat) (l : List Nat) (i : Nat) :
    sumSub3FAux1 a (l ++ [i]) = sumSub3FAux1 a l + (l.map (fun b => look3 a b i)).sum := by
  induction l with
  | nil => simp [sumSub3FAux1, sumSub3FAux2]
  | cons b t ih =>
    simp only [List.cons_append, sumSub3FAux1, sumSub3FAux2_append_singleton, ih,
      List.map_cons, List.sum_cons]
    omega

private theorem look3_eq_if (a b i : Nat) :
    look3 a b i = if a < 4 then look3 a b i else 0 := by
  match a with
  | 0 | 1 | 2 | 3 => simp
  | a + 4 => simp [look3]

private theorem delta3_eq_sum (b i : Nat) : ∀ rev : List Nat,
    delta3 b i rev = (rev.reverse.map (fun a => look3 a b i)).sum
  | [] => rfl
  | a :: t => by
    simp only [delta3, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, delta3_eq_sum b i t, ← look3_eq_if]
    omega

private theorem sumSub3F_append_singleton_aux (rev : List Nat) (i : Nat) :
    sumSub3F (rev.reverse ++ [i]) - sumSub3F rev.reverse +
      (rev.reverse.map (fun b => look2 b i)).sum +
      (rev.reverse.map (fun b => lookCoarse (coarseKeyK b) (coarseKeyK i))).sum = delta23 i rev := by
  induction rev with
  | nil => simp [sumSub3F, sumSub3FAux1, delta23]
  | cons b t ih =>
    have hgen : ∀ l : List Nat,
        sumSub3F ((l ++ [b]) ++ [i]) - sumSub3F (l ++ [b]) =
          sumSub3F (l ++ [i]) - sumSub3F l + (l.map (fun a => look3 a b i)).sum := by
      intro l
      induction l with
      | nil => simp [sumSub3F, sumSub3FAux1, sumSub3FAux2]
      | cons a l ihl =>
        simp only [List.cons_append, sumSub3F, sumSub3FAux1_append_singleton,
          List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
          List.sum_nil] at ihl ⊢
        omega
    have h3 : sumSub3F (t.reverse ++ [b] ++ [i]) - sumSub3F (t.reverse ++ [b]) =
        sumSub3F (t.reverse ++ [i]) - sumSub3F t.reverse + delta3 b i t := by
      rw [hgen t.reverse, delta3_eq_sum]
    simp only [List.reverse_cons, delta23, List.map_append, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil] at ih ⊢
    omega

private theorem sumSub4FAux3_append_singleton (a b c : Nat) (l : List Nat) (i : Nat) :
    sumSub4FAux3 a b c (l ++ [i]) = sumSub4FAux3 a b c l + look4 a b c i := by
  induction l with
  | nil => simp [sumSub4FAux3]
  | cons d t ih => simp only [List.cons_append, sumSub4FAux3, ih]; omega

private theorem ofNat_add (a b : Nat) : Int.ofNat (a + b) = Int.ofNat a + Int.ofNat b := rfl
private theorem ofNat_one : Int.ofNat 1 = 1 := rfl

private theorem sumSub4FAux2_append_singleton (a b : Nat) (l : List Nat) (i : Nat) :
    sumSub4FAux2 a b (l ++ [i]) =
      sumSub4FAux2 a b l + (if a == 0 && b == 0 && i == 1 then Int.ofNat (l.count 0) * 30150000 else 0) := by
  induction l with
  | nil =>
    cases (a == 0) <;> cases (b == 0) <;> cases (i == 1) <;>
      simp [sumSub4FAux2, sumSub4FAux3]
  | cons c t ih =>
    simp only [List.cons_append, sumSub4FAux2, sumSub4FAux3_append_singleton, ih, look4,
      List.count_cons]
    cases ha : (a == 0) <;> cases hb : (b == 0) <;> cases hc : (c == 0) <;> cases hi : (i == 1) <;>
      simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
        Int.add_zero, Nat.add_zero, ofNat_add, ofNat_one] <;>
      omega

private theorem choose2_succ (n : Nat) : (n + 1) * n / 2 = n * (n - 1) / 2 + n := by
  have : (n + 1) * n = n * (n - 1) + 2 * n := by
    cases n with | zero => rfl | succ m => simp [Nat.mul_add, Nat.add_mul]; omega
  rw [this, Nat.add_mul_div_left _ _ (by omega)]

private theorem choose3_succ (n : Nat) :
    (n + 1) * n * (n - 1) / 6 = n * (n - 1) * (n - 2) / 6 + n * (n - 1) / 2 := by
  have h1 : 2 ∣ n * (n - 1) := by
    have hm : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hm with h0 | h1
    · exact ⟨(n / 2) * (n - 1), by
        have hq : n = 2 * (n / 2) := by omega
        calc n * (n - 1) = (2 * (n / 2)) * (n - 1) := by rw [← hq]
          _ = 2 * ((n / 2) * (n - 1)) := Nat.mul_assoc _ _ _⟩
    · exact ⟨n * ((n - 1) / 2), by
        have hq : n - 1 = 2 * ((n - 1) / 2) := by omega
        calc n * (n - 1) = n * (2 * ((n - 1) / 2)) := by rw [← hq]
          _ = (n * 2) * ((n - 1) / 2) := (Nat.mul_assoc _ _ _).symm
          _ = (2 * n) * ((n - 1) / 2) := by rw [Nat.mul_comm n 2]
          _ = 2 * (n * ((n - 1) / 2)) := Nat.mul_assoc _ _ _⟩
  rcases h1 with ⟨k, hk⟩
  have h2 : (n + 1) * n * (n - 1) = n * (n - 1) * (n - 2) + 6 * k := by
    cases n with
    | zero => simp at hk; omega
    | succ m =>
      cases m with
      | zero => simp at hk; omega
      | succ r =>
        change (r + 3) * (r + 2) * (r + 1) = (r + 2) * (r + 1) * r + 6 * k
        change (r + 2) * (r + 1) = 2 * k at hk
        have h3 : (r + 3) * (r + 2) * (r + 1) = (r + 2) * (r + 1) * r + 3 * ((r + 2) * (r + 1)) := by
          have hc1 : (r + 3) * ((r + 2) * (r + 1)) = ((r + 2) * (r + 1)) * (r + 3) := Nat.mul_comm _ _
          have hc2 : ((r + 2) * (r + 1)) * 3 = 3 * ((r + 2) * (r + 1)) := Nat.mul_comm _ _
          rw [Nat.mul_assoc, hc1, Nat.mul_add, hc2]
        rw [h3, hk]
        omega
  rw [h2, Nat.add_mul_div_left _ _ (by omega), hk, Nat.mul_div_cancel_left _ (by omega)]

private theorem sumSub4FAux1_append_singleton (a : Nat) (l : List Nat) (i : Nat) :
    sumSub4FAux1 a (l ++ [i]) =
      sumSub4FAux1 a l +
      (if a == 0 && i == 1 then Int.ofNat (l.count 0 * (l.count 0 - 1) / 2) * 30150000 else 0) := by
  induction l with
  | nil =>
    cases (a == 0) <;> cases (i == 1) <;>
      simp [sumSub4FAux1, sumSub4FAux2]
  | cons b t ih =>
    simp only [List.cons_append, sumSub4FAux1, sumSub4FAux2_append_singleton, ih, List.count_cons]
    cases ha : (a == 0) <;> cases hb : (b == 0) <;> cases hi : (i == 1) <;>
      simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
        Int.add_zero, Nat.add_zero]
    all_goals try omega
    rw [Nat.add_sub_cancel, choose2_succ, ofNat_add]
    omega

private theorem sumSub4F_append_singleton (l : List Nat) (i : Nat) :
    sumSub4F (l ++ [i]) =
      sumSub4F l +
      (if i == 1 then Int.ofNat (l.count 0 * (l.count 0 - 1) * (l.count 0 - 2) / 6) * 30150000 else 0) := by
  induction l with
  | nil =>
    cases (i == 1) <;> simp [sumSub4F, sumSub4FAux1]
  | cons a t ih =>
    simp only [List.cons_append, sumSub4F, sumSub4FAux1_append_singleton, ih, List.count_cons]
    cases ha : (a == 0) <;> cases hi : (i == 1) <;>
      simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
        Int.add_zero, Nat.add_zero]
    all_goals try omega
    have hs2 : List.count 0 t + 1 - 2 = List.count 0 t - 1 := by omega
    rw [Nat.add_sub_cancel, hs2, choose3_succ, ofNat_add]
    omega

private theorem cnt0_eq_count (rev : List Nat) : cnt0 rev = rev.reverse.count 0 := by
  induction rev with
  | nil => rfl
  | cons a t ih =>
    simp only [cnt0, ih, List.reverse_cons, List.count_append, List.count_cons, List.count_nil]
    cases ha : (a == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem filter_lt16_eq_self (l : List Nat) (hl : ∀ x ∈ l, x < 16) :
    l.filter (fun x => decide (x < 16)) = l := by
  rw [List.filter_eq_self]
  intro x hx; simp [hl x hx]

theorem unitsRev_eq_unitsFastK (rev : List Nat) (hrev : ∀ x ∈ rev, x < 16) :
    unitsRev rev = unitsFastK rev.reverse := by
  induction rev with
  | nil => simp [unitsRev, unitsFastK, sumSub1F, sumSub2F, sumSub3F, sumSub4F, sumCoarse]
  | cons i t ih =>
    have ht : ∀ x ∈ t, x < 16 := fun x hx => hrev x (by simp [hx])
    have ht_rev : ∀ x ∈ t.reverse, x < 16 := fun x hx => ht x (List.mem_reverse.mp hx)
    have hit_rev : ∀ x ∈ (i :: t).reverse, x < 16 := fun x hx => hrev x (List.mem_reverse.mp hx)
    rw [unitsRev, ih ht]
    unfold unitsFastK delta
    dsimp only
    rw [filter_lt16_eq_self _ hit_rev, filter_lt16_eq_self _ ht_rev]
    rw [List.reverse_cons, sumSub1F_append_singleton, sumSub2F_append_singleton_aux,
      sumSub4F_append_singleton, List.map_append, List.map_cons,
      List.map_nil, sumCoarse_append_singleton, cnt0_eq_count]
    have hcomp : List.map (fun b => lookCoarse b (coarseKeyK i)) (List.map coarseKeyK t.reverse) =
        List.map (fun b => lookCoarse (coarseKeyK b) (coarseKeyK i)) t.reverse := by
      rw [List.map_map]; rfl
    rw [hcomp]
    have h3 := sumSub3F_append_singleton_aux t i
    have hcont : (t.reverse ++ [i]).contains 0 = (t.contains 0 || (i == 0)) := by
      cases eq0 : (i == 0)
      · have hne : 0 ≠ i := Ne.symm (by simpa using eq0)
        simp [hne]
      · have heq : i = 0 := by simpa using eq0
        subst heq; simp
    have hcont2 : t.reverse.contains 0 = t.contains 0 := by simp
    rw [hcont, hcont2]
    cases hc : t.contains 0 <;> cases hi0 : (i == 0) <;>
      simp only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_false,
        Bool.true_or, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte] <;>
      omega

/-! ### Monotonic early-exit loops & Two-phase DFS -/

def loopFlatMapUntil {α : Type} (f : Nat → Nat → List α) (ssum : Nat) : Nat → Nat → List α
  | _, 0 => []
  | i, n + 1 =>
    let ns := ssum + bsOf i
    match Nat.ble (ns + 1) bandDen with
    | true => f i ns ++ loopFlatMapUntil f ssum (i + 1) n
    | false => []

def loopSumUntil (f : Nat → Nat → Nat) (ssum : Nat) : Nat → Nat → Nat
  | _, 0 => 0
  | i, n + 1 =>
    let ns := ssum + bsOf i
    match Nat.ble (ns + 1) bandDen with
    | true => f i ns + loopSumUntil f ssum (i + 1) n
    | false => 0

theorem loopSumUntil_zero (f : Nat → Nat → Nat) (ssum i : Nat) :
    loopSumUntil f ssum i 0 = 0 := rfl

theorem loopSumUntil_step (f : Nat → Nat → Nat) (ssum i n : Nat)
    (h : Nat.ble (ssum + bsOf i + 1) bandDen = true) :
    loopSumUntil f ssum i (n + 1) = f i (ssum + bsOf i) + loopSumUntil f ssum (i + 1) n := by
  simp only [loopSumUntil, h]

def genHigh : Nat → Nat → List Nat → Nat → Nat → List (List Nat)
  | 0, _, _, _, _ => []
  | fuel + 1, minB, revCur, ssum, esum =>
    let here := match Nat.ble 3 revCur.length && Nat.ble (bandDen + 1) esum with
      | true => [revCur.reverse]
      | false => []
    here ++ loopFlatMapUntil (fun j ns => genHigh fuel j (j :: revCur) ns (esum + beOf j))
      ssum minB (25 - minB)

def countHigh : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | fuel + 1, minB, len, ssum, esum =>
    let here := match Nat.ble 3 len && Nat.ble (bandDen + 1) esum with
      | true => 1
      | false => 0
    here + loopSumUntil (fun j ns => countHigh fuel j (len + 1) ns (esum + beOf j))
      ssum minB (25 - minB)

def genLow : Nat → Nat → List Nat → Nat → Nat → List (List Nat)
  | 0, _, _, _, _ => []
  | fuel + 1, minB, revCur, ssum, esum =>
    genHigh (fuel + 1) 16 revCur ssum esum ++
    loopFlatMapUntil (fun i ns => genLow fuel i (i :: revCur) ns (esum + beOf i))
      ssum minB (16 - minB)

def countPosLow : Nat → Nat → List Nat → Nat → Nat → Int → Nat
  | 0, _, _, _, _, _ => 0
  | fuel + 1, minB, revCur, ssum, esum, w =>
    let here := match decide (0 < w) with
      | true => countHigh (fuel + 1) 16 revCur.length ssum esum
      | false => 0
    here + loopSumUntil (fun i ns =>
      countPosLow fuel i (i :: revCur) ns (esum + beOf i) (w + delta i revCur))
      ssum minB (16 - minB)

theorem countPosLow_step (fuel minB : Nat) (revCur : List Nat) (ssum esum : Nat) (w : Int) :
    countPosLow (fuel + 1) minB revCur ssum esum w =
      (match decide (0 < w) with
        | true => countHigh (fuel + 1) 16 revCur.length ssum esum
        | false => 0) +
      loopSumUntil (fun i ns =>
        countPosLow fuel i (i :: revCur) ns (esum + beOf i) (w + delta i revCur))
        ssum minB (16 - minB) := rfl

def genAll : List (List Nat) := genLow 12 0 [] 0 0

private theorem loopFlatMapUntil_length {α : Type} (f : Nat → Nat → List α) (g : Nat → Nat → Nat)
    (hfg : ∀ i ns, (f i ns).length = g i ns) (ssum : Nat) :
    ∀ i n, (loopFlatMapUntil f ssum i n).length = loopSumUntil g ssum i n
  | _, 0 => rfl
  | i, n + 1 => by
    simp only [loopFlatMapUntil, loopSumUntil]
    cases Nat.ble (ssum + bsOf i + 1) bandDen with
    | false => rfl
    | true =>
      simp only [List.length_append, hfg, loopFlatMapUntil_length f g hfg ssum (i + 1) n]

private theorem loopFlatMapUntil_countP {α : Type} (p : α → Bool)
    (f : Nat → Nat → List α) (g : Nat → Nat → Nat)
    (hfg : ∀ i ns, i < 16 → (f i ns).countP p = g i ns) (ssum : Nat) :
    ∀ i n, i + n ≤ 16 → (loopFlatMapUntil f ssum i n).countP p = loopSumUntil g ssum i n
  | _, 0, _ => rfl
  | i, n + 1, hle => by
    simp only [loopFlatMapUntil, loopSumUntil]
    cases Nat.ble (ssum + bsOf i + 1) bandDen with
    | false => rfl
    | true =>
      simp only [List.countP_append, hfg i _ (by omega),
        loopFlatMapUntil_countP p f g hfg ssum (i + 1) n (by omega)]

private theorem unitsFastK_high_append (tagged high : List Nat)
    (ht : ∀ x ∈ tagged, x < 16) (hh : ∀ x ∈ high, 16 ≤ x) :
    unitsFastK (tagged ++ high) = unitsFastK tagged := by
  unfold unitsFastK
  have hf : (tagged ++ high).filter (fun x => decide (x < 16)) = tagged := by
    rw [List.filter_append, filter_lt16_eq_self tagged ht]
    have hnil : high.filter (fun x => decide (x < 16)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx; simp only [decide_eq_true_eq]; have := hh x hx; omega
    rw [hnil, List.append_nil]
  have h0 : ¬ (0 ∈ high) := fun h => by have := hh 0 h; omega
  have hc : (tagged ++ high).contains 0 = tagged.contains 0 := by
    cases ht0 : tagged.contains 0
    · have hnt : ¬ (0 ∈ tagged) := by simpa [List.contains_iff_mem] using ht0
      simp [hnt, h0]
    · have hyt : 0 ∈ tagged := by simpa [List.contains_iff_mem] using ht0
      simp [hyt]
  rw [hf, filter_lt16_eq_self tagged ht, hc]

private theorem mem_loopFlatMapUntil_elim {α : Type} (f : Nat → Nat → List α) (ssum : Nat) :
    ∀ i n x, x ∈ loopFlatMapUntil f ssum i n →
      ∃ j, i ≤ j ∧ j < i + n ∧ x ∈ f j (ssum + bsOf j)
  | _, 0, _, hx => by simp [loopFlatMapUntil] at hx
  | i, n + 1, x, hx => by
    simp only [loopFlatMapUntil] at hx
    cases hble : Nat.ble (ssum + bsOf i + 1) bandDen with
    | false => simp [hble] at hx
    | true =>
      simp only [hble, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ⟨i, Nat.le_refl _, by omega, hx⟩
      · obtain ⟨j, h1, h2, h3⟩ := mem_loopFlatMapUntil_elim f ssum (i + 1) n x hx
        exact ⟨j, by omega, by omega, h3⟩

private theorem genHigh_unitsFastK : ∀ fuel minB revCur ssum esum,
    16 ≤ minB →
    ∀ base : List Nat, (∀ x ∈ base, x < 16) →
    (∃ ext : List Nat, (∀ x ∈ ext, 16 ≤ x) ∧ revCur.reverse = base ++ ext) →
    ∀ l ∈ genHigh fuel minB revCur ssum esum, unitsFastK l = unitsFastK base
  | 0, _, _, _, _, _, _, _, _, _, hl => by simp [genHigh] at hl
  | fuel + 1, minB, revCur, ssum, esum, h16, base, hbase, ⟨ext, hext, hrev⟩, l, hl => by
    unfold genHigh at hl
    rw [List.mem_append] at hl
    rcases hl with hl | hl
    · cases hc : (Nat.ble 3 revCur.length && Nat.ble (bandDen + 1) esum) <;>
        simp [hc] at hl
      subst hl
      rw [hrev]
      exact unitsFastK_high_append base ext hbase hext
    · obtain ⟨j, hj1, _, hmem⟩ := mem_loopFlatMapUntil_elim _ ssum minB (25 - minB) l hl
      apply genHigh_unitsFastK fuel j (j :: revCur) (ssum + bsOf j) (esum + beOf j)
        (by omega) base hbase ⟨ext ++ [j], ?_, ?_⟩ l hmem
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hext x hx
        · simp only [List.mem_singleton] at hx; subst hx; omega
      · rw [List.reverse_cons, hrev, List.append_assoc]

private theorem genHigh_length : ∀ fuel minB revCur ssum esum,
    (genHigh fuel minB revCur ssum esum).length = countHigh fuel minB revCur.length ssum esum
  | 0, _, _, _, _ => rfl
  | fuel + 1, minB, revCur, ssum, esum => by
    simp only [genHigh, countHigh, List.length_append]
    congr 1
    · cases (Nat.ble 3 revCur.length && Nat.ble (bandDen + 1) esum) <;> rfl
    · exact loopFlatMapUntil_length _ _
        (fun j ns => by simpa [List.length_cons] using genHigh_length fuel j (j :: revCur) ns (esum + beOf j))
        ssum minB (25 - minB)

private theorem countP_genHigh_eq (fuel minB : Nat) (revCur : List Nat) (ssum esum : Nat)
    (h16 : 16 ≤ minB) (hrev : ∀ x ∈ revCur, x < 16) :
    (genHigh fuel minB revCur ssum esum).countP (fun l => decide (0 < unitsFastK l)) =
      match decide (0 < unitsRev revCur) with
      | true => countHigh fuel minB revCur.length ssum esum
      | false => 0 := by
  have hall : ∀ l ∈ genHigh fuel minB revCur ssum esum,
      decide (0 < unitsFastK l) = decide (0 < unitsRev revCur) := fun l hl => by
    rw [unitsRev_eq_unitsFastK revCur hrev]
    rw [genHigh_unitsFastK fuel minB revCur ssum esum h16 revCur.reverse
      (fun x hx => hrev x (List.mem_reverse.mp hx)) ⟨[], by simp, by simp⟩ l hl]
  cases hd : decide (0 < unitsRev revCur)
  · exact List.countP_eq_zero.mpr (fun l hl => by rw [hall l hl, hd]; decide)
  · rw [← genHigh_length]
    exact List.countP_eq_length.mpr (fun l hl => by rw [hall l hl, hd])

theorem countPosLow_eq : ∀ fuel minB revCur ssum esum,
    minB ≤ 16 →
    (∀ x ∈ revCur, x < 16) →
    countPosLow fuel minB revCur ssum esum (unitsRev revCur) =
      (genLow fuel minB revCur ssum esum).countP (fun l => decide (0 < unitsFastK l))
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, minB, revCur, ssum, esum, hmin, hrev => by
    simp only [countPosLow, genLow, List.countP_append]
    rw [countP_genHigh_eq (fuel + 1) 16 revCur ssum esum (by omega) hrev]
    congr 1
    symm
    exact loopFlatMapUntil_countP (fun l => decide (0 < unitsFastK l)) _ _
      (fun i ns hi => by
        have hrev' : ∀ x ∈ i :: revCur, x < 16 := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact hrev x hx
        exact (countPosLow_eq fuel i (i :: revCur) ns (esum + beOf i) (by omega) hrev').symm)
      ssum minB (16 - minB) (by omega)

/-! ### Completeness of `genAll` over all valid sorted patterns -/

theorem bsOf_ge_min : ∀ i, i < 25 → 1600000 ≤ bsOf i := by decide +kernel

private theorem bsOf_mono_aux : ∀ j, j < 25 → ∀ i, i ≤ j → bsOf i ≤ bsOf j := by decide +kernel

theorem bsOf_mono (i j : Nat) (hij : i ≤ j) (hj : j < 25) : bsOf i ≤ bsOf j :=
  bsOf_mono_aux j hj i hij

theorem length_lt_12_of_sumBs_lt (l : List Nat) (hlt : ∀ x ∈ l, x < 25) (hsum : sumBs l < bandDen) :
    l.length < 12 := by
  have hmul : ∀ m : List Nat, (∀ x ∈ m, x < 25) → 1600000 * m.length ≤ sumBs m := by
    intro m
    induction m with
    | nil => intro _; simp [sumBs]
    | cons a t ih =>
      intro h
      have ha := bsOf_ge_min a (h a (by simp))
      have ht := ih (fun x hx => h x (by simp [hx]))
      simp only [sumBs, List.map_cons, List.sum_cons, List.length_cons] at ht ⊢
      omega
  have := hmul l hlt
  unfold bandDen at hsum
  omega

private theorem mem_loopFlatMapUntil {α : Type} (f : Nat → Nat → List α) (ssum a : Nat)
    (ha_lt : a < 25) (hns : ssum + bsOf a < bandDen) (x : α) (hx : x ∈ f a (ssum + bsOf a)) :
    ∀ i n, i ≤ a → a < i + n → x ∈ loopFlatMapUntil f ssum i n
  | _, 0, _, hlt => by omega
  | i, n + 1, hle, hlt => by
    simp only [loopFlatMapUntil]
    have hbi : bsOf i ≤ bsOf a := bsOf_mono i a hle ha_lt
    have hble : Nat.ble (ssum + bsOf i + 1) bandDen = true := by
      rw [Nat.ble_eq]; omega
    rw [hble, List.mem_append]
    by_cases hia : i = a
    · subst hia; exact Or.inl hx
    · exact Or.inr (mem_loopFlatMapUntil f ssum a ha_lt hns x hx (i + 1) n (by omega) (by omega))

private theorem mem_genHigh : ∀ (rest : List Nat) (fuel minB : Nat) (revCur : List Nat) (ssum esum : Nat),
    rest.length < fuel →
    rest.Pairwise (· ≤ ·) →
    (∀ x ∈ rest, minB ≤ x ∧ x < 25) →
    3 ≤ revCur.length + rest.length →
    ssum + sumBs rest < bandDen →
    bandDen < esum + sumBe rest →
    revCur.reverse ++ rest ∈ genHigh fuel minB revCur ssum esum
  | [], fuel + 1, minB, revCur, ssum, esum, _, _, _, hlen, _, hesum => by
    simp only [List.append_nil, List.length_nil, Nat.add_zero, sumBe, List.map_nil, List.sum_nil] at hlen hesum ⊢
    unfold genHigh
    rw [List.mem_append]
    left
    have h1 : Nat.ble 3 revCur.length = true := by rw [Nat.ble_eq]; omega
    have h2 : Nat.ble (bandDen + 1) esum = true := by rw [Nat.ble_eq]; omega
    simp [h1, h2]
  | a :: rest, fuel + 1, minB, revCur, ssum, esum, hfuel, hpw, hbounds, hlen, hssum, hesum => by
    have ha := hbounds a (by simp)
    have hpw_cons := List.pairwise_cons.mp hpw
    have hssum' : ssum + bsOf a + sumBs rest < bandDen := by
      simp only [sumBs, List.map_cons, List.sum_cons] at hssum ⊢; omega
    have hesum' : bandDen < esum + beOf a + sumBe rest := by
      simp only [sumBe, List.map_cons, List.sum_cons] at hesum ⊢; omega
    have hns : ssum + bsOf a < bandDen := by omega
    unfold genHigh
    rw [List.mem_append]
    right
    have hrec := mem_genHigh rest fuel a (a :: revCur) (ssum + bsOf a) (esum + beOf a)
      (by simp at hfuel; omega)
      hpw_cons.2
      (fun x hx => ⟨hpw_cons.1 x hx, (hbounds x (by simp [hx])).2⟩)
      (by simp at hlen ⊢; omega) hssum' hesum'
    have hrec' : revCur.reverse ++ a :: rest ∈ genHigh fuel a (a :: revCur) (ssum + bsOf a) (esum + beOf a) := by
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hrec
    exact mem_loopFlatMapUntil _ ssum a ha.2 hns _ hrec' minB (25 - minB) ha.1 (by omega)

private theorem mem_genLow : ∀ (low high : List Nat) (fuel minB : Nat) (revCur : List Nat) (ssum esum : Nat),
    low.length + high.length < fuel →
    low.Pairwise (· ≤ ·) →
    high.Pairwise (· ≤ ·) →
    (∀ x ∈ low, minB ≤ x ∧ x < 16) →
    (∀ x ∈ high, 16 ≤ x ∧ x < 25) →
    3 ≤ revCur.length + low.length + high.length →
    ssum + sumBs low + sumBs high < bandDen →
    bandDen < esum + sumBe low + sumBe high →
    revCur.reverse ++ low ++ high ∈ genLow fuel minB revCur ssum esum
  | [], high, fuel + 1, minB, revCur, ssum, esum, hfuel, _, hpwH, _, hH, hlen, hssum, hesum => by
    simp only [List.append_nil, List.length_nil, Nat.add_zero, Nat.zero_add,
      sumBs, sumBe, List.map_nil, List.sum_nil] at hfuel hlen hssum hesum ⊢
    unfold genLow
    rw [List.mem_append]
    left
    exact mem_genHigh high (fuel + 1) 16 revCur ssum esum hfuel hpwH hH hlen hssum hesum
  | a :: low, high, fuel + 1, minB, revCur, ssum, esum, hfuel, hpwL, hpwH, hL, hH, hlen, hssum, hesum => by
    have ha := hL a (by simp)
    have hpw_cons := List.pairwise_cons.mp hpwL
    have hssum' : ssum + bsOf a + sumBs low + sumBs high < bandDen := by
      simp only [sumBs, List.map_cons, List.sum_cons] at hssum ⊢; omega
    have hesum' : bandDen < esum + beOf a + sumBe low + sumBe high := by
      simp only [sumBe, List.map_cons, List.sum_cons] at hesum ⊢; omega
    have hns : ssum + bsOf a < bandDen := by omega
    unfold genLow
    rw [List.mem_append]
    right
    have hrec := mem_genLow low high fuel a (a :: revCur) (ssum + bsOf a) (esum + beOf a)
      (by simp at hfuel; omega)
      hpw_cons.2 hpwH
      (fun x hx => ⟨hpw_cons.1 x hx, (hL x (by simp [hx])).2⟩)
      hH
      (by simp at hlen ⊢; omega) hssum' hesum'
    have hrec' : revCur.reverse ++ (a :: low) ++ high ∈ genLow fuel a (a :: revCur) (ssum + bsOf a) (esum + beOf a) := by
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hrec
    exact mem_loopFlatMapUntil _ ssum a (by omega) hns _ hrec' minB (16 - minB) ha.1 (by omega)

private theorem split_sorted_16 : ∀ l : List Nat, l.Pairwise (· ≤ ·) → (∀ x ∈ l, x < 25) →
    ∃ low high : List Nat, l = low ++ high ∧ low.Pairwise (· ≤ ·) ∧ high.Pairwise (· ≤ ·) ∧
      (∀ x ∈ low, x < 16) ∧ (∀ x ∈ high, 16 ≤ x ∧ x < 25)
  | [], _, _ => ⟨[], [], rfl, List.Pairwise.nil, List.Pairwise.nil, by simp, by simp⟩
  | a :: t, hpw, hlt => by
    have hc := List.pairwise_cons.mp hpw
    have ha := hlt a (by simp)
    by_cases h16 : a < 16
    · obtain ⟨low, high, heq, hpl, hph, hl, hh⟩ :=
        split_sorted_16 t hc.2 (fun x hx => hlt x (by simp [hx]))
      refine ⟨a :: low, high, by simp [heq], ?_, hph, ?_, hh⟩
      · exact List.pairwise_cons.mpr ⟨fun x hx => hc.1 x (by rw [heq]; exact List.mem_append_left _ hx), hpl⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h16
        · exact hl x hx
    · refine ⟨[], a :: t, rfl, List.Pairwise.nil, hpw, by simp, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨by omega, ha⟩
      · exact ⟨by have := hc.1 x hx; omega, hlt x (by simp [hx])⟩

/-- Every sorted valid pattern of length `≥ 3` over `0..24` belongs to `genAll`. -/
theorem mem_genAll (l : List Nat) (hpw : l.Pairwise (· ≤ ·)) (hlt : ∀ x ∈ l, x < 25)
    (hlen : 3 ≤ l.length) (hs : sumBs l < bandDen) (he : bandDen < sumBe l) :
    l ∈ genAll := by
  have hlt12 := length_lt_12_of_sumBs_lt l hlt hs
  obtain ⟨low, high, rfl, hpl, hph, hl, hh⟩ := split_sorted_16 l hpw hlt
  have hlen' : 3 ≤ ([] : List Nat).length + low.length + high.length := by
    simpa [List.length_append] using hlen
  have hfuel : low.length + high.length < 12 := by simpa [List.length_append] using hlt12
  have hs' : 0 + sumBs low + sumBs high < bandDen := by
    simp only [sumBs, List.map_append, List.sum_append] at hs ⊢; omega
  have he' : bandDen < 0 + sumBe low + sumBe high := by
    simp only [sumBe, List.map_append, List.sum_append] at he ⊢; omega
  have h := mem_genLow low high 12 0 [] 0 0 hfuel hpl hph
    (fun x hx => ⟨Nat.zero_le _, hl x hx⟩) hh hlen' hs' he'
  simpa [genAll] using h

end GoldbachBelowTwo.Upper170.RestUpperKernel
