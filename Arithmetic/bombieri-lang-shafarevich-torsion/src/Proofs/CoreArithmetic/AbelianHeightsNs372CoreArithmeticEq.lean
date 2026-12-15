import Proofs.CoreArithmetic.PointBoundsCoreArithmeticEqPart3
import Proofs.CoreArithmetic.AbelianHeightsNs372NormLe12

set_option autoImplicit false

namespace AbelianHeightsNs372
open Arithmetic2.PointBounds

theorem core_arithmetic_eq_lem_19256 : MatrixLinearQuotientsNs fun g => 2 ^ 2 ^ 2 ^ (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1 := by
  have three : ∀ x, AbcStatement.tower 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
  have h := abelian_heights_eq_lem_3092 Arithmetic2.AllDegreesForm.WittSubspaceNs612.core_arithmetic_eq_lem_16780 _ core_arithmetic_eq_lem_7970
  simp only [three] at h
  exact h

theorem core_arithmetic_eq_lem_17654 : IsMvpolyPolyFinrankExistsPred18 := core_arithmetic_eq_lem_21542 core_arithmetic_eq_lem_19256

theorem core_arithmetic_eq_lem_22898 : IsFinrankCardLePred2 := core_arithmetic_eq_lem_15160 core_arithmetic_eq_lem_19256

theorem core_arithmetic_eq_lem_10386 : FinrankCardStruct10 := core_arithmetic_eq_lem_980 core_arithmetic_eq_lem_19256

theorem core_arithmetic_eq_lem_2018 : IsFinrankLePred82 := core_arithmetic_eq_lem_25042 core_arithmetic_eq_lem_19256

end AbelianHeightsNs372
