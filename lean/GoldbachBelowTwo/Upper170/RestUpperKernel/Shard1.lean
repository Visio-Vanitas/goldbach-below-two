import GoldbachBelowTwo.Upper170.RestUpperKernel.Core

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachBelowTwo.Upper170.RestUpperKernel

private theorem shard_1_high : countHigh 11 16 1 (1930320) (2196888) = 10 := by decide +kernel

private theorem shard_1_1_high : countHigh 10 16 2 (3860640) (4393776) = 15 := by decide +kernel

private theorem shard_1_1_1_high : countHigh 9 16 3 (5790960) (6590664) = 13 := by decide +kernel

private theorem shard_1_1_1_1 :
    countPosLow 8 1 [1, 1, 1, 1] (7721280) (8787552) (-21509430) = 148 := by decide +kernel

private theorem shard_1_1_1_2 :
    countPosLow 8 2 [2, 1, 1, 1] (7987848) (9063312) (-13584902) = 149 := by decide +kernel

private theorem shard_1_1_1_tail :
    loopSumUntil (fun i ns => countPosLow 8 i (i :: [1, 1, 1]) ns (6590664 + beOf i) (2 + delta i [1, 1, 1])) (5790960) 3 13 = 412 := by decide +kernel

private theorem shard_1_1_1 :
    countPosLow 9 1 [1, 1, 1] (5790960) (6590664) (2) = 722 := by
  rw [countPosLow_step]
  have hw : decide (0 < (2 : Int)) = true := by decide
  rw [hw]; dsimp only
  rw [show ([1, 1, 1] : List Nat).length = 3 from rfl, shard_1_1_1_high]
  rw [loopSumUntil_step _ (5790960) 1 14 (by decide)]
  rw [show (5790960) + bsOf 1 = 7721280 by decide, show (6590664) + beOf 1 = 8787552 by decide, show (2 : Int) + delta 1 [1, 1, 1] = (-21509430 : Int) by decide, shard_1_1_1_1]
  rw [loopSumUntil_step _ (5790960) 2 13 (by decide)]
  rw [show (5790960) + bsOf 2 = 7987848 by decide, show (6590664) + beOf 2 = 9063312 by decide, show (2 : Int) + delta 2 [1, 1, 1] = (-13584902 : Int) by decide, shard_1_1_1_2]
  rw [shard_1_1_1_tail]

private theorem shard_1_1_2 :
    countPosLow 9 2 [2, 1, 1] (6057528) (6866424) (2) = 547 := by decide +kernel

private theorem shard_1_1_3 :
    countPosLow 9 3 [3, 1, 1] (6333288) (7018092) (-2641510) = 331 := by decide +kernel

private theorem shard_1_1_4 :
    countPosLow 9 4 [4, 1, 1] (6484956) (7183548) (-377359) = 205 := by decide +kernel

private theorem shard_1_1_tail :
    loopSumUntil (fun i ns => countPosLow 9 i (i :: [1, 1]) ns (4393776 + beOf i) (1 + delta i [1, 1])) (3860640) 5 11 = 312 := by decide +kernel

private theorem shard_1_1 :
    countPosLow 10 1 [1, 1] (3860640) (4393776) (1) = 2132 := by
  rw [countPosLow_step]
  have hw : decide (0 < (1 : Int)) = true := by decide
  rw [hw]; dsimp only
  rw [show ([1, 1] : List Nat).length = 2 from rfl, shard_1_1_high]
  rw [loopSumUntil_step _ (3860640) 1 14 (by decide)]
  rw [show (3860640) + bsOf 1 = 5790960 by decide, show (4393776) + beOf 1 = 6590664 by decide, show (1 : Int) + delta 1 [1, 1] = (2 : Int) by decide, shard_1_1_1]
  rw [loopSumUntil_step _ (3860640) 2 13 (by decide)]
  rw [show (3860640) + bsOf 2 = 6057528 by decide, show (4393776) + beOf 2 = 6866424 by decide, show (1 : Int) + delta 2 [1, 1] = (2 : Int) by decide, shard_1_1_2]
  rw [loopSumUntil_step _ (3860640) 3 12 (by decide)]
  rw [show (3860640) + bsOf 3 = 6333288 by decide, show (4393776) + beOf 3 = 7018092 by decide, show (1 : Int) + delta 3 [1, 1] = (-2641510 : Int) by decide, shard_1_1_3]
  rw [loopSumUntil_step _ (3860640) 4 11 (by decide)]
  rw [show (3860640) + bsOf 4 = 6484956 by decide, show (4393776) + beOf 4 = 7183548 by decide, show (1 : Int) + delta 4 [1, 1] = (-377359 : Int) by decide, shard_1_1_4]
  rw [shard_1_1_tail]

private theorem shard_1_2_high : countHigh 10 16 2 (4127208) (4669536) = 17 := by decide +kernel

private theorem shard_1_2_2 :
    countPosLow 9 2 [2, 2, 1] (6324096) (7142184) (-377357) = 497 := by decide +kernel

private theorem shard_1_2_3 :
    countPosLow 9 3 [3, 2, 1] (6599856) (7293852) (-4150943) = 286 := by decide +kernel

private theorem shard_1_2_tail :
    loopSumUntil (fun i ns => countPosLow 9 i (i :: [2, 1]) ns (4669536 + beOf i) (1 + delta i [2, 1])) (4127208) 4 12 = 468 := by decide +kernel

private theorem shard_1_2 :
    countPosLow 10 2 [2, 1] (4127208) (4669536) (1) = 1268 := by
  rw [countPosLow_step]
  have hw : decide (0 < (1 : Int)) = true := by decide
  rw [hw]; dsimp only
  rw [show ([2, 1] : List Nat).length = 2 from rfl, shard_1_2_high]
  rw [loopSumUntil_step _ (4127208) 2 13 (by decide)]
  rw [show (4127208) + bsOf 2 = 6324096 by decide, show (4669536) + beOf 2 = 7142184 by decide, show (1 : Int) + delta 2 [2, 1] = (-377357 : Int) by decide, shard_1_2_2]
  rw [loopSumUntil_step _ (4127208) 3 12 (by decide)]
  rw [show (4127208) + bsOf 3 = 6599856 by decide, show (4669536) + beOf 3 = 7293852 by decide, show (1 : Int) + delta 3 [2, 1] = (-4150943 : Int) by decide, shard_1_2_3]
  rw [shard_1_2_tail]

private theorem shard_1_3_3 :
    countPosLow 9 3 [3, 3, 1] (6875616) (7445520) (-5283020) = 239 := by decide +kernel

private theorem shard_1_3_tail :
    loopSumUntil (fun i ns => countPosLow 9 i (i :: [3, 1]) ns (4821204 + beOf i) (0 + delta i [3, 1])) (4402968) 4 12 = 346 := by decide +kernel

private theorem shard_1_3 :
    countPosLow 10 3 [3, 1] (4402968) (4821204) (0) = 585 := by
  rw [countPosLow_step]
  have hw : decide (0 < (0 : Int)) = false := by decide
  rw [hw]; dsimp only
  rw [loopSumUntil_step _ (4402968) 3 12 (by decide)]
  rw [show (4402968) + bsOf 3 = 6875616 by decide, show (4821204) + beOf 3 = 7445520 by decide, show (0 : Int) + delta 3 [3, 1] = (-5283020 : Int) by decide, shard_1_3_3]
  rw [shard_1_3_tail]

private theorem shard_1_4 :
    countPosLow 10 4 [4, 1] (4554636) (4986660) (0) = 316 := by decide +kernel

private theorem shard_1_tail :
    loopSumUntil (fun i ns => countPosLow 10 i (i :: [1]) ns (2196888 + beOf i) (39622642 + delta i [1])) (1930320) 5 11 = 196 := by decide +kernel

theorem shard_1 :
    countPosLow 11 1 [1] (1930320) (2196888) (39622642) = 4507 := by
  rw [countPosLow_step]
  have hw : decide (0 < (39622642 : Int)) = true := by decide
  rw [hw]; dsimp only
  rw [show ([1] : List Nat).length = 1 from rfl, shard_1_high]
  rw [loopSumUntil_step _ (1930320) 1 14 (by decide)]
  rw [show (1930320) + bsOf 1 = 3860640 by decide, show (2196888) + beOf 1 = 4393776 by decide, show (39622642 : Int) + delta 1 [1] = (1 : Int) by decide, shard_1_1]
  rw [loopSumUntil_step _ (1930320) 2 13 (by decide)]
  rw [show (1930320) + bsOf 2 = 4127208 by decide, show (2196888) + beOf 2 = 4669536 by decide, show (39622642 : Int) + delta 2 [1] = (1 : Int) by decide, shard_1_2]
  rw [loopSumUntil_step _ (1930320) 3 12 (by decide)]
  rw [show (1930320) + bsOf 3 = 4402968 by decide, show (2196888) + beOf 3 = 4821204 by decide, show (39622642 : Int) + delta 3 [1] = (0 : Int) by decide, shard_1_3]
  rw [loopSumUntil_step _ (1930320) 4 11 (by decide)]
  rw [show (1930320) + bsOf 4 = 4554636 by decide, show (2196888) + beOf 4 = 4986660 by decide, show (39622642 : Int) + delta 4 [1] = (0 : Int) by decide, shard_1_4]
  rw [shard_1_tail]

end GoldbachBelowTwo.Upper170.RestUpperKernel
