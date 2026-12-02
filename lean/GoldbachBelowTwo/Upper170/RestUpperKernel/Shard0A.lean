import GoldbachBelowTwo.Upper170.RestUpperKernel.Core

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachBelowTwo.Upper170.RestUpperKernel

private theorem shard_0_0_0_0_0 :
    countPosLow 7 0 [0, 0, 0, 0, 0] (8000000) (9651600) (-31698117) = 10 := by decide +kernel

private theorem shard_0_0_0_0_tail :
    loopSumUntil (fun i ns => countPosLow 7 i (i :: [0, 0, 0, 0]) ns (7721280 + beOf i) (-3 + delta i [0, 0, 0, 0])) (6400000) 1 15 = 45 := by decide +kernel

private theorem shard_0_0_0_0 :
    countPosLow 8 0 [0, 0, 0, 0] (6400000) (7721280) (-3) = 55 := by
  rw [countPosLow_step]
  have hw : decide (0 < (-3 : Int)) = false := by decide
  rw [hw]; dsimp only
  rw [loopSumUntil_step _ (6400000) 0 15 (by decide)]
  rw [show (6400000) + bsOf 0 = 8000000 by decide, show (7721280) + beOf 0 = 9651600 by decide, show (-3 : Int) + delta 0 [0, 0, 0, 0] = (-31698117 : Int) by decide, shard_0_0_0_0_0]
  rw [shard_0_0_0_0_tail]

private theorem shard_0_0_0_1 :
    countPosLow 8 1 [1, 0, 0, 0] (6730320) (7987848) (-15133021) = 43 := by decide +kernel

private theorem shard_0_0_0_2 :
    countPosLow 8 2 [2, 0, 0, 0] (6996888) (8263608) (-37358493) = 22 := by decide +kernel

private theorem shard_0_0_0_tail :
    loopSumUntil (fun i ns => countPosLow 8 i (i :: [0, 0, 0]) ns (5790960 + beOf i) (-2 + delta i [0, 0, 0])) (4800000) 3 13 = 532 := by decide +kernel

private theorem shard_0_0_0 :
    countPosLow 9 0 [0, 0, 0] (4800000) (5790960) (-2) = 652 := by
  rw [countPosLow_step]
  have hw : decide (0 < (-2 : Int)) = false := by decide
  rw [hw]; dsimp only
  rw [loopSumUntil_step _ (4800000) 0 15 (by decide)]
  rw [show (4800000) + bsOf 0 = 6400000 by decide, show (5790960) + beOf 0 = 7721280 by decide, show (-2 : Int) + delta 0 [0, 0, 0] = (-3 : Int) by decide, shard_0_0_0_0]
  rw [loopSumUntil_step _ (4800000) 1 14 (by decide)]
  rw [show (4800000) + bsOf 1 = 6730320 by decide, show (5790960) + beOf 1 = 7987848 by decide, show (-2 : Int) + delta 1 [0, 0, 0] = (-15133021 : Int) by decide, shard_0_0_0_1]
  rw [loopSumUntil_step _ (4800000) 2 13 (by decide)]
  rw [show (4800000) + bsOf 2 = 6996888 by decide, show (5790960) + beOf 2 = 8263608 by decide, show (-2 : Int) + delta 2 [0, 0, 0] = (-37358493 : Int) by decide, shard_0_0_0_2]
  rw [shard_0_0_0_tail]

private theorem shard_0_0_1_1 :
    countPosLow 8 1 [1, 1, 0, 0] (7060640) (8254416) (-37358492) = 38 := by decide +kernel

private theorem shard_0_0_1_2 :
    countPosLow 8 2 [2, 1, 0, 0] (7327208) (8530176) (-29433962) = 91 := by decide +kernel

private theorem shard_0_0_1_tail :
    loopSumUntil (fun i ns => countPosLow 8 i (i :: [1, 0, 0]) ns (6057528 + beOf i) (-1 + delta i [1, 0, 0])) (5130320) 3 13 = 511 := by decide +kernel

private theorem shard_0_0_1 :
    countPosLow 9 1 [1, 0, 0] (5130320) (6057528) (-1) = 640 := by
  rw [countPosLow_step]
  have hw : decide (0 < (-1 : Int)) = false := by decide
  rw [hw]; dsimp only
  rw [loopSumUntil_step _ (5130320) 1 14 (by decide)]
  rw [show (5130320) + bsOf 1 = 7060640 by decide, show (6057528) + beOf 1 = 8254416 by decide, show (-1 : Int) + delta 1 [1, 0, 0] = (-37358492 : Int) by decide, shard_0_0_1_1]
  rw [loopSumUntil_step _ (5130320) 2 13 (by decide)]
  rw [show (5130320) + bsOf 2 = 7327208 by decide, show (6057528) + beOf 2 = 8530176 by decide, show (-1 : Int) + delta 2 [1, 0, 0] = (-29433962 : Int) by decide, shard_0_0_1_2]
  rw [shard_0_0_1_tail]

private theorem shard_0_0_2_2 :
    countPosLow 8 2 [2, 2, 0, 0] (7593776) (8805936) (-21509435) = 143 := by decide +kernel

private theorem shard_0_0_2_tail :
    loopSumUntil (fun i ns => countPosLow 8 i (i :: [2, 0, 0]) ns (6333288 + beOf i) (-1 + delta i [2, 0, 0])) (5396888) 3 13 = 464 := by decide +kernel

private theorem shard_0_0_2 :
    countPosLow 9 2 [2, 0, 0] (5396888) (6333288) (-1) = 607 := by
  rw [countPosLow_step]
  have hw : decide (0 < (-1 : Int)) = false := by decide
  rw [hw]; dsimp only
  rw [loopSumUntil_step _ (5396888) 2 13 (by decide)]
  rw [show (5396888) + bsOf 2 = 7593776 by decide, show (6333288) + beOf 2 = 8805936 by decide, show (-1 : Int) + delta 2 [2, 0, 0] = (-21509435 : Int) by decide, shard_0_0_2_2]
  rw [shard_0_0_2_tail]

private theorem shard_0_0_3 :
    countPosLow 9 3 [3, 0, 0] (5672648) (6484956) (-1) = 412 := by decide +kernel

private theorem shard_0_0_4 :
    countPosLow 9 4 [4, 0, 0] (5824316) (6650412) (-3) = 270 := by decide +kernel

private theorem shard_0_0_tail :
    loopSumUntil (fun i ns => countPosLow 9 i (i :: [0, 0]) ns (3860640 + beOf i) (-1 + delta i [0, 0])) (3200000) 5 11 = 421 := by decide +kernel

theorem shard_0_0 :
    countPosLow 10 0 [0, 0] (3200000) (3860640) (-1) = 3002 := by
  rw [countPosLow_step]
  have hw : decide (0 < (-1 : Int)) = false := by decide
  rw [hw]; dsimp only
  rw [loopSumUntil_step _ (3200000) 0 15 (by decide)]
  rw [show (3200000) + bsOf 0 = 4800000 by decide, show (3860640) + beOf 0 = 5790960 by decide, show (-1 : Int) + delta 0 [0, 0] = (-2 : Int) by decide, shard_0_0_0]
  rw [loopSumUntil_step _ (3200000) 1 14 (by decide)]
  rw [show (3200000) + bsOf 1 = 5130320 by decide, show (3860640) + beOf 1 = 6057528 by decide, show (-1 : Int) + delta 1 [0, 0] = (-1 : Int) by decide, shard_0_0_1]
  rw [loopSumUntil_step _ (3200000) 2 13 (by decide)]
  rw [show (3200000) + bsOf 2 = 5396888 by decide, show (3860640) + beOf 2 = 6333288 by decide, show (-1 : Int) + delta 2 [0, 0] = (-1 : Int) by decide, shard_0_0_2]
  rw [loopSumUntil_step _ (3200000) 3 12 (by decide)]
  rw [show (3200000) + bsOf 3 = 5672648 by decide, show (3860640) + beOf 3 = 6484956 by decide, show (-1 : Int) + delta 3 [0, 0] = (-1 : Int) by decide, shard_0_0_3]
  rw [loopSumUntil_step _ (3200000) 4 11 (by decide)]
  rw [show (3200000) + bsOf 4 = 5824316 by decide, show (3860640) + beOf 4 = 6650412 by decide, show (-1 : Int) + delta 4 [0, 0] = (-3 : Int) by decide, shard_0_0_4]
  rw [shard_0_0_tail]

end GoldbachBelowTwo.Upper170.RestUpperKernel
