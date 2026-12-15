import Statements.SharpMordellConjectureDefinitions
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticEqPart18
import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticEqPart14
import Proofs.CoreArithmetic.MilnorWoodCoreArithmeticEqPart3
import Proofs.CoreArithmetic.MilnorWoodCoreArithmeticEqPart12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace CoreArithmeticNs1210

theorem statement_type_bridge : _root_.SharpMordellConjecture.Statement ↔
    (((type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_5906) ∧
      (type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_5182)) ∧
    ((type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_2234) ∧
      (type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_8868) ∧
      (type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_8620)) ∧
    ((type_of% @_root_.Arithmetic2.SmoothCurve.matrix_exists_of_lin_indep_lem) ∧
      (type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_24170) ∧
      (type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_1324) ∧
      (type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_3922)) ∧
    ((type_of% @_root_.Arithmetic2.SmoothCurve.abs_lt_lem_76) ∧
      (type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_19708) ∧
      (type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_10586) ∧
      (type_of% @_root_.Arithmetic2.SmoothCurve.abs_prop_lem_66)) ∧
    ((type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_16794) ∧
      (type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_7278) ∧
      (type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_17632) ∧
      (type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_7750) ∧
      (type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_5808)) ∧
    ((type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_11656) ∧
      (type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_6238) ∧
      (type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_2116)) ∧
    ((type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_25522) ∧
      (type_of% @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_25230) ∧
      (type_of% @_root_.Arithmetic2.SmoothCurve.coreArithmeticDef_1770)) ∧
    ((type_of% @_root_.Arithmetic2.MilnorWood.core_arithmetic_eq_lem_2894) ∧
      (type_of% @_root_.Arithmetic2.MilnorWood.core_arithmetic_eq_lem_19662))) :=
  and_congr CoreArithmeticNs3610.core_arithmetic_iff_lem_384
    (and_congr CoreArithmeticNs3610.core_arithmetic_iff_lem_966
    (and_congr CoreArithmeticNs3610.core_arithmetic_iff_lem_88
    (and_congr CoreArithmeticNs3610.abs_iff_lem_110
    (and_congr CoreArithmeticNs3610.core_arithmetic_iff_lem_438
    (and_congr CoreArithmeticNs3610.core_arithmetic_iff_lem_792
    (and_congr CoreArithmeticNs3610.core_arithmetic_iff_lem_340
    CoreArithmeticNs3610.core_arithmetic_iff_lem_128))))))

theorem conjecture_proved_entry : SharpMordellConjecture.Statement :=
  statement_type_bridge.mpr ⟨⟨@_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_5906, @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_5182⟩,
    ⟨@_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_2234, @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_8868, @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_8620⟩,
    ⟨@_root_.Arithmetic2.SmoothCurve.matrix_exists_of_lin_indep_lem, @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_24170, @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_1324, @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_3922⟩,
    ⟨@_root_.Arithmetic2.SmoothCurve.abs_lt_lem_76, @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_19708, @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_10586, @_root_.Arithmetic2.SmoothCurve.abs_prop_lem_66⟩,
    ⟨@_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_16794, @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_7278, @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_17632, @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_7750, @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_5808⟩,
    ⟨@_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_11656, @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_6238, @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_2116⟩,
    ⟨@_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_25522, @_root_.Arithmetic2.SmoothCurve.core_arithmetic_eq_lem_25230, @_root_.Arithmetic2.SmoothCurve.coreArithmeticDef_1770⟩,
    ⟨@_root_.Arithmetic2.MilnorWood.core_arithmetic_eq_lem_2894, @_root_.Arithmetic2.MilnorWood.core_arithmetic_eq_lem_19662⟩⟩

end CoreArithmeticNs1210
