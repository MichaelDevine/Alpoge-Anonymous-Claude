import Proofs.CoreArithmetic.RWittSubspaceNs580

set_option autoImplicit false
namespace PureShimura.LT.R
open CartanMatrix
set_option synthInstance.maxSize 1000
theorem core_arithmetic_eq_lem_5682 : WittSubspaceNs580 (A 5) 24 16 := idealDef_134 6 [1,3]
  [[5,4,3,2,1],[4,8,6,4,2],[3,6,9,6,3],[2,4,6,8,4],[1,2,3,4,5]] (by decide +kernel)
theorem core_arithmetic_eq_lem_8656 : WittSubspaceNs580 (D 5) 24 16 := idealDef_134 4 []
  [[4,4,4,2,2],[4,8,8,4,4],[4,8,12,6,6],[2,4,6,5,3],[2,4,6,3,5]] (by decide +kernel)
theorem core_arithmetic_eq_lem_470 : WittSubspaceNs580 (A 6) 24 16 ∧ WittSubspaceNs580 (A 6) 36 27 := ⟨idealDef_134 7 []
  [[6,5,4,3,2,1],[5,10,8,6,4,2],[4,8,12,9,6,3],[3,6,9,12,8,4],[2,4,6,8,10,5],[1,2,3,4,5,6]] (by decide +kernel), idealDef_134 7 []
  [[6,5,4,3,2,1],[5,10,8,6,4,2],[4,8,12,9,6,3],[3,6,9,12,8,4],[2,4,6,8,10,5],[1,2,3,4,5,6]] (by decide +kernel)⟩
theorem core_arithmetic_eq_lem_21754 : WittSubspaceNs580 (D 6) 24 16 ∧ WittSubspaceNs580 (D 6) 36 27 := ⟨idealDef_134 2 []
  [[2,2,2,2,1,1],[2,4,4,4,2,2],[2,4,6,6,3,3],[2,4,6,8,4,4],[1,2,3,4,3,2],[1,2,3,4,2,3]] (by decide +kernel), idealDef_134 2 [4,5]
  [[2,2,2,2,1,1],[2,4,4,4,2,2],[2,4,6,6,3,3],[2,4,6,8,4,4],[1,2,3,4,3,2],[1,2,3,4,2,3]] (by decide +kernel)⟩
theorem core_arithmetic_eq_lem_10458 : WittSubspaceNs580 E₆ 24 16 ∧ WittSubspaceNs580 E₆ 36 27 := ⟨idealDef_134 3 [0,5]
  [[4,3,5,6,4,2],[3,6,6,9,6,3],[5,6,10,12,8,4],[6,9,12,18,12,6],[4,6,8,12,10,5],[2,3,4,6,5,4]] (by decide +kernel), idealDef_134 3 []
  [[4,3,5,6,4,2],[3,6,6,9,6,3],[5,6,10,12,8,4],[6,9,12,18,12,6],[4,6,8,12,10,5],[2,3,4,6,5,4]] (by decide +kernel)⟩
theorem core_arithmetic_eq_lem_3790 : WittSubspaceNs580 (A 7) 36 27 := idealDef_134 8 [1,5]
  [[7,6,5,4,3,2,1],[6,12,10,8,6,4,2],[5,10,15,12,9,6,3],[4,8,12,16,12,8,4],[3,6,9,12,15,10,5],[2,4,6,8,10,12,6],[1,2,3,4,5,6,7]] (by decide +kernel)
theorem core_arithmetic_eq_lem_13378 : WittSubspaceNs580 (D 7) 36 27 := idealDef_134 4 []
  [[4,4,4,4,4,2,2],[4,8,8,8,8,4,4],[4,8,12,12,12,6,6],[4,8,12,16,16,8,8],[4,8,12,16,20,10,10],[2,4,6,8,10,7,5],[2,4,6,8,10,5,7]] (by decide +kernel)
theorem core_arithmetic_eq_lem_17430 : WittSubspaceNs580 E₇ 36 27 := idealDef_134 2 [6]
  [[4,4,6,8,6,4,2],[4,7,8,12,9,6,3],[6,8,12,16,12,8,4],[8,12,16,24,18,12,6],[6,9,12,18,15,10,5],[4,6,8,12,10,8,4],[2,3,4,6,5,4,3]] (by decide +kernel)

end PureShimura.LT.R
