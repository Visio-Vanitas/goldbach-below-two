import GoldbachBelowTwo.Upper170.RestUpperKernel.Core

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachBelowTwo.Upper170.RestUpperKernel

private theorem shard_0_1_1_1 :
    countPosLow 8 1 [1, 1, 1, 0] (7390960) (8520984) (-29433962) = 104 := by decide +kernel

private theorem shard_0_1_1_2 :
    countPosLow 8 2 [2, 1, 1, 0] (7657528) (8796744) (-21509432) = 144 := by decide +kernel

private theorem shard_0_1_1_tail :
    loopSumUntil (fun i ns => countPosLow 8 i (i :: [1, 1, 0]) ns (6324096 + beOf i) (0 + delta i [1, 1, 0])) (5460640) 3 13 = 470 := by decide +kernel

private theorem shard_0_1_1 :
    countPosLow 9 1 [1, 1, 0] (5460640) (6324096) (0) = 718 := by
  rw [countPosLow_step]
  have hw : decide (0 < (0 : Int)) = false := by decide
  rw [hw]; dsimp only
  rw [loopSumUntil_step _ (5460640) 1 14 (by decide)]
  rw [show (5460640) + bsOf 1 = 7390960 by decide, show (6324096) + beOf 1 = 8520984 by decide, show (0 : Int) + delta 1 [1, 1, 0] = (-29433962 : Int) by decide, shard_0_1_1_1]
  rw [loopSumUntil_step _ (5460640) 2 13 (by decide)]
  rw [show (5460640) + bsOf 2 = 7657528 by decide, show (6324096) + beOf 2 = 8796744 by decide, show (0 : Int) + delta 2 [1, 1, 0] = (-21509432 : Int) by decide, shard_0_1_1_2]
  rw [shard_0_1_1_tail]

private theorem shard_0_1_2_high : countHigh 9 16 3 (5727208) (6599856) = 13 := by decide +kernel

private theorem shard_0_1_2_2 :
    countPosLow 8 2 [2, 2, 1, 0] (7924096) (9072504) (-13962262) = 164 := by decide +kernel

private theorem shard_0_1_2_tail :
    loopSumUntil (fun i ns => countPosLow 8 i (i :: [2, 1, 0]) ns (6599856 + beOf i) (1 + delta i [2, 1, 0])) (5727208) 3 13 = 440 := by decide +kernel

private theorem shard_0_1_2 :
    countPosLow 9 2 [2, 1, 0] (5727208) (6599856) (1) = 617 := by
  rw [countPosLow_step]
  have hw : decide (0 < (1 : Int)) = true := by decide
  rw [hw]; dsimp only
  rw [show ([2, 1, 0] : List Nat).length = 3 from rfl, shard_0_1_2_high]
  rw [loopSumUntil_step _ (5727208) 2 13 (by decide)]
  rw [show (5727208) + bsOf 2 = 7924096 by decide, show (6599856) + beOf 2 = 9072504 by decide, show (1 : Int) + delta 2 [2, 1, 0] = (-13962262 : Int) by decide, shard_0_1_2_2]
  rw [shard_0_1_2_tail]

private theorem shard_0_1_3 :
    countPosLow 9 3 [3, 1, 0] (6002968) (6751524) (0) = 373 := by decide +kernel

private theorem shard_0_1_4 :
    countPosLow 9 4 [4, 1, 0] (6154636) (6916980) (-1) = 235 := by decide +kernel

private theorem shard_0_1_tail :
    loopSumUntil (fun i ns => countPosLow 9 i (i :: [1, 0]) ns (4127208 + beOf i) (0 + delta i [1, 0])) (3530320) 5 11 = 355 := by decide +kernel

theorem shard_0_1 :
    countPosLow 10 1 [1, 0] (3530320) (4127208) (0) = 2298 := by
  rw [countPosLow_step]
  have hw : decide (0 < (0 : Int)) = false := by decide
  rw [hw]; dsimp only
  rw [loopSumUntil_step _ (3530320) 1 14 (by decide)]
  rw [show (3530320) + bsOf 1 = 5460640 by decide, show (4127208) + beOf 1 = 6324096 by decide, show (0 : Int) + delta 1 [1, 0] = (0 : Int) by decide, shard_0_1_1]
  rw [loopSumUntil_step _ (3530320) 2 13 (by decide)]
  rw [show (3530320) + bsOf 2 = 5727208 by decide, show (4127208) + beOf 2 = 6599856 by decide, show (0 : Int) + delta 2 [1, 0] = (1 : Int) by decide, shard_0_1_2]
  rw [loopSumUntil_step _ (3530320) 3 12 (by decide)]
  rw [show (3530320) + bsOf 3 = 6002968 by decide, show (4127208) + beOf 3 = 6751524 by decide, show (0 : Int) + delta 3 [1, 0] = (0 : Int) by decide, shard_0_1_3]
  rw [loopSumUntil_step _ (3530320) 4 11 (by decide)]
  rw [show (3530320) + bsOf 4 = 6154636 by decide, show (4127208) + beOf 4 = 6916980 by decide, show (0 : Int) + delta 4 [1, 0] = (-1 : Int) by decide, shard_0_1_4]
  rw [shard_0_1_tail]

end GoldbachBelowTwo.Upper170.RestUpperKernel
