import GoldbachBelowTwo.Upper170.RestUpperKernel.Core

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachBelowTwo.Upper170.RestUpperKernel

theorem shard_0_high : countHigh 11 16 1 (1600000) (1930320) = 11 := by decide +kernel

private theorem shard_0_2_2 :
    countPosLow 9 2 [2, 2, 0] (5993776) (6875616) (0) = 571 := by decide +kernel

private theorem shard_0_2_3 :
    countPosLow 9 3 [3, 2, 0] (6269536) (7027284) (-1509434) = 348 := by decide +kernel

private theorem shard_0_2_4 :
    countPosLow 9 4 [4, 2, 0] (6421204) (7192740) (-566039) = 223 := by decide +kernel

private theorem shard_0_2_tail :
    loopSumUntil (fun i ns => countPosLow 9 i (i :: [2, 0]) ns (4402968 + beOf i) (0 + delta i [2, 0])) (3796888) 5 11 = 324 := by decide +kernel

theorem shard_0_2 :
    countPosLow 10 2 [2, 0] (3796888) (4402968) (0) = 1466 := by
  rw [countPosLow_step]
  have hw : decide (0 < (0 : Int)) = false := by decide
  rw [hw]; dsimp only
  rw [loopSumUntil_step _ (3796888) 2 13 (by decide)]
  rw [show (3796888) + bsOf 2 = 5993776 by decide, show (4402968) + beOf 2 = 6875616 by decide, show (0 : Int) + delta 2 [2, 0] = (0 : Int) by decide, shard_0_2_2]
  rw [loopSumUntil_step _ (3796888) 3 12 (by decide)]
  rw [show (3796888) + bsOf 3 = 6269536 by decide, show (4402968) + beOf 3 = 7027284 by decide, show (0 : Int) + delta 3 [2, 0] = (-1509434 : Int) by decide, shard_0_2_3]
  rw [loopSumUntil_step _ (3796888) 4 11 (by decide)]
  rw [show (3796888) + bsOf 4 = 6421204 by decide, show (4402968) + beOf 4 = 7192740 by decide, show (0 : Int) + delta 4 [2, 0] = (-566039 : Int) by decide, shard_0_2_4]
  rw [shard_0_2_tail]

private theorem shard_0_3_3 :
    countPosLow 9 3 [3, 3, 0] (6545296) (7178952) (-2641510) = 285 := by decide +kernel

private theorem shard_0_3_tail :
    loopSumUntil (fun i ns => countPosLow 9 i (i :: [3, 0]) ns (4554636 + beOf i) (0 + delta i [3, 0])) (4072648) 4 12 = 430 := by decide +kernel

theorem shard_0_3 :
    countPosLow 10 3 [3, 0] (4072648) (4554636) (0) = 715 := by
  rw [countPosLow_step]
  have hw : decide (0 < (0 : Int)) = false := by decide
  rw [hw]; dsimp only
  rw [loopSumUntil_step _ (4072648) 3 12 (by decide)]
  rw [show (4072648) + bsOf 3 = 6545296 by decide, show (4554636) + beOf 3 = 7178952 by decide, show (0 : Int) + delta 3 [3, 0] = (-2641510 : Int) by decide, shard_0_3_3]
  rw [shard_0_3_tail]

theorem shard_0_4 :
    countPosLow 10 4 [4, 0] (4224316) (4720092) (-1) = 407 := by decide +kernel

theorem shard_0_tail :
    loopSumUntil (fun i ns => countPosLow 10 i (i :: [0]) ns (1930320 + beOf i) (31698113 + delta i [0])) (1600000) 5 11 = 230 := by decide +kernel

end GoldbachBelowTwo.Upper170.RestUpperKernel
