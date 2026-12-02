import GoldbachBelowTwo.Upper170.RestUpperKernel.Core
import GoldbachBelowTwo.Upper170.RestUpperKernel.Shard0A
import GoldbachBelowTwo.Upper170.RestUpperKernel.Shard0B
import GoldbachBelowTwo.Upper170.RestUpperKernel.Shard0C
import GoldbachBelowTwo.Upper170.RestUpperKernel.Shard1
import GoldbachBelowTwo.Upper170.RestUpperKernel.Shard2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace GoldbachBelowTwo.Upper170.RestUpperKernel

private theorem shard_0 :
    countPosLow 11 0 [0] (1600000) (1930320) (31698113) = 8129 := by
  rw [countPosLow_step]
  have hw : decide (0 < (31698113 : Int)) = true := by decide
  rw [hw]; dsimp only
  rw [show ([0] : List Nat).length = 1 from rfl, shard_0_high]
  rw [loopSumUntil_step _ (1600000) 0 15 (by decide)]
  rw [show (1600000) + bsOf 0 = 3200000 by decide, show (1930320) + beOf 0 = 3860640 by decide, show (31698113 : Int) + delta 0 [0] = (-1 : Int) by decide, shard_0_0]
  rw [loopSumUntil_step _ (1600000) 1 14 (by decide)]
  rw [show (1600000) + bsOf 1 = 3530320 by decide, show (1930320) + beOf 1 = 4127208 by decide, show (31698113 : Int) + delta 1 [0] = (0 : Int) by decide, shard_0_1]
  rw [loopSumUntil_step _ (1600000) 2 13 (by decide)]
  rw [show (1600000) + bsOf 2 = 3796888 by decide, show (1930320) + beOf 2 = 4402968 by decide, show (31698113 : Int) + delta 2 [0] = (0 : Int) by decide, shard_0_2]
  rw [loopSumUntil_step _ (1600000) 3 12 (by decide)]
  rw [show (1600000) + bsOf 3 = 4072648 by decide, show (1930320) + beOf 3 = 4554636 by decide, show (31698113 : Int) + delta 3 [0] = (0 : Int) by decide, shard_0_3]
  rw [loopSumUntil_step _ (1600000) 4 11 (by decide)]
  rw [show (1600000) + bsOf 4 = 4224316 by decide, show (1930320) + beOf 4 = 4720092 by decide, show (31698113 : Int) + delta 4 [0] = (-1 : Int) by decide, shard_0_4]
  rw [shard_0_tail]

/-- Exact count of valid angular patterns with `unitsFastK l > 0`: **15,629**. -/
theorem genAll_countP_pos : genAll.countP (fun l => decide (0 < unitsFastK l)) = 15629 := by
  rw [genAll, ← countPosLow_eq 12 0 [] 0 0 (by omega) (by simp),
    show unitsRev [] = (180000000 : Int) from rfl]
  rw [countPosLow_step]
  have hw : decide (0 < (180000000 : Int)) = true := by decide
  rw [hw]; dsimp only
  rw [show ([] : List Nat).length = 0 from rfl, shard_root_high]
  rw [loopSumUntil_step _ 0 0 15 (by decide)]
  rw [show 0 + bsOf 0 = 1600000 by decide, show 0 + beOf 0 = 1930320 by decide, show (180000000 : Int) + delta 0 [] = (31698113 : Int) by decide, shard_0]
  rw [loopSumUntil_step _ 0 1 14 (by decide)]
  rw [show 0 + bsOf 1 = 1930320 by decide, show 0 + beOf 1 = 2196888 by decide, show (180000000 : Int) + delta 1 [] = (39622642 : Int) by decide, shard_1]
  rw [loopSumUntil_step _ 0 2 13 (by decide)]
  rw [show 0 + bsOf 2 = 2196888 by decide, show 0 + beOf 2 = 2472648 by decide, show (180000000 : Int) + delta 2 [] = (47547170 : Int) by decide, shard_2]
  rw [loopSumUntil_step _ 0 3 12 (by decide)]
  rw [show 0 + bsOf 3 = 2472648 by decide, show 0 + beOf 3 = 2624316 by decide, show (180000000 : Int) + delta 3 [] = (58301887 : Int) by decide, shard_3]
  rw [shard_root_tail]

end GoldbachBelowTwo.Upper170.RestUpperKernel
