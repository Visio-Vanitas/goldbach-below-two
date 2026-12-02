import GoldbachBelowTwo.Upper170.RestUpperKernel.Core

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachBelowTwo.Upper170.RestUpperKernel

theorem shard_root_high : countHigh 12 16 0 0 0 = 20 := by decide +kernel

private theorem shard_2_high : countHigh 11 16 1 (2196888) (2472648) = 9 := by decide +kernel

private theorem shard_2_2_2 :
    countPosLow 9 2 [2, 2, 2] (6590664) (7417944) (-1132076) = 438 := by decide +kernel

private theorem shard_2_2_3 :
    countPosLow 9 3 [3, 2, 2] (6866424) (7569612) (-4339623) = 258 := by decide +kernel

private theorem shard_2_2_tail :
    loopSumUntil (fun i ns => countPosLow 9 i (i :: [2, 2]) ns (4945296 + beOf i) (0 + delta i [2, 2])) (4393776) 4 12 = 397 := by decide +kernel

private theorem shard_2_2 :
    countPosLow 10 2 [2, 2] (4393776) (4945296) (0) = 1093 := by
  rw [countPosLow_step]
  have hw : decide (0 < (0 : Int)) = false := by decide
  rw [hw]; dsimp only
  rw [loopSumUntil_step _ (4393776) 2 13 (by decide)]
  rw [show (4393776) + bsOf 2 = 6590664 by decide, show (4945296) + beOf 2 = 7417944 by decide, show (0 : Int) + delta 2 [2, 2] = (-1132076 : Int) by decide, shard_2_2_2]
  rw [loopSumUntil_step _ (4393776) 3 12 (by decide)]
  rw [show (4393776) + bsOf 3 = 6866424 by decide, show (4945296) + beOf 3 = 7569612 by decide, show (0 : Int) + delta 3 [2, 2] = (-4339623 : Int) by decide, shard_2_2_3]
  rw [shard_2_2_tail]

private theorem shard_2_3_3 :
    countPosLow 9 3 [3, 3, 2] (7142184) (7721280) (-10188680) = 216 := by decide +kernel

private theorem shard_2_3_tail :
    loopSumUntil (fun i ns => countPosLow 9 i (i :: [3, 2]) ns (5096964 + beOf i) (0 + delta i [3, 2])) (4669536) 4 12 = 279 := by decide +kernel

private theorem shard_2_3 :
    countPosLow 10 3 [3, 2] (4669536) (5096964) (0) = 495 := by
  rw [countPosLow_step]
  have hw : decide (0 < (0 : Int)) = false := by decide
  rw [hw]; dsimp only
  rw [loopSumUntil_step _ (4669536) 3 12 (by decide)]
  rw [show (4669536) + bsOf 3 = 7142184 by decide, show (5096964) + beOf 3 = 7721280 by decide, show (0 : Int) + delta 3 [3, 2] = (-10188680 : Int) by decide, shard_2_3_3]
  rw [shard_2_3_tail]

private theorem shard_2_4 :
    countPosLow 10 4 [4, 2] (4821204) (5262420) (0) = 249 := by decide +kernel

private theorem shard_2_tail :
    loopSumUntil (fun i ns => countPosLow 10 i (i :: [2]) ns (2472648 + beOf i) (47547170 + delta i [2])) (2196888) 5 11 = 114 := by decide +kernel

theorem shard_2 :
    countPosLow 11 2 [2] (2196888) (2472648) (47547170) = 1960 := by
  rw [countPosLow_step]
  have hw : decide (0 < (47547170 : Int)) = true := by decide
  rw [hw]; dsimp only
  rw [show ([2] : List Nat).length = 1 from rfl, shard_2_high]
  rw [loopSumUntil_step _ (2196888) 2 13 (by decide)]
  rw [show (2196888) + bsOf 2 = 4393776 by decide, show (2472648) + beOf 2 = 4945296 by decide, show (47547170 : Int) + delta 2 [2] = (0 : Int) by decide, shard_2_2]
  rw [loopSumUntil_step _ (2196888) 3 12 (by decide)]
  rw [show (2196888) + bsOf 3 = 4669536 by decide, show (2472648) + beOf 3 = 5096964 by decide, show (47547170 : Int) + delta 3 [2] = (0 : Int) by decide, shard_2_3]
  rw [loopSumUntil_step _ (2196888) 4 11 (by decide)]
  rw [show (2196888) + bsOf 4 = 4821204 by decide, show (2472648) + beOf 4 = 5262420 by decide, show (47547170 : Int) + delta 4 [2] = (0 : Int) by decide, shard_2_4]
  rw [shard_2_tail]

private theorem shard_3_high : countHigh 11 16 1 (2472648) (2624316) = 9 := by decide +kernel

private theorem shard_3_3 :
    countPosLow 10 3 [3, 3] (4945296) (5248632) (0) = 374 := by decide +kernel

private theorem shard_3_4 :
    countPosLow 10 4 [4, 3] (5096964) (5414088) (0) = 166 := by decide +kernel

private theorem shard_3_tail :
    loopSumUntil (fun i ns => countPosLow 10 i (i :: [3]) ns (2624316 + beOf i) (58301887 + delta i [3])) (2472648) 5 11 = 70 := by decide +kernel

theorem shard_3 :
    countPosLow 11 3 [3] (2472648) (2624316) (58301887) = 619 := by
  rw [countPosLow_step]
  have hw : decide (0 < (58301887 : Int)) = true := by decide
  rw [hw]; dsimp only
  rw [show ([3] : List Nat).length = 1 from rfl, shard_3_high]
  rw [loopSumUntil_step _ (2472648) 3 12 (by decide)]
  rw [show (2472648) + bsOf 3 = 4945296 by decide, show (2624316) + beOf 3 = 5248632 by decide, show (58301887 : Int) + delta 3 [3] = (0 : Int) by decide, shard_3_3]
  rw [loopSumUntil_step _ (2472648) 4 11 (by decide)]
  rw [show (2472648) + bsOf 4 = 5096964 by decide, show (2624316) + beOf 4 = 5414088 by decide, show (58301887 : Int) + delta 4 [3] = (0 : Int) by decide, shard_3_4]
  rw [shard_3_tail]

theorem shard_root_tail :
    loopSumUntil (fun i ns => countPosLow 11 i (i :: []) ns (0 + beOf i) (180000000 + delta i [])) 0 4 12 = 394 := by decide +kernel

end GoldbachBelowTwo.Upper170.RestUpperKernel
