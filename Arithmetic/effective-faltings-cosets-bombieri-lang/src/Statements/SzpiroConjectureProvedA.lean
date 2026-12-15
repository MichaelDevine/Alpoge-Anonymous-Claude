import Statements.SzpiroConjecture
import Proofs.CoreArithmetic.CoreArithmeticNs2050CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs754CoreArithmetic236

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem CoreArithmeticNs1460.core_arithmetic_eq_lem_7644 : @SzpiroConjecture.AbcStatement.tower = @_root_.AbcStatement.tower := rfl

theorem CoreArithmeticNs1460.definitions_rfl_bridge :
    @SzpiroConjecture.Corollaries.DivAt = @_root_.Corollaries.DivAt ∧
    @SzpiroConjecture.Corollaries.IntegralAt = @_root_.Corollaries.IntegralAt ∧
    @SzpiroConjecture.Corollaries.IsModelAt = @_root_.Corollaries.IsModelAt ∧
    @SzpiroConjecture.Corollaries.minDiscOrd = @_root_.Corollaries.minDiscOrd ∧
    @SzpiroConjecture.Corollaries.condExp = @_root_.Corollaries.condExp ∧
    @SzpiroConjecture.Corollaries.logMinDisc = @_root_.Corollaries.logMinDisc ∧
    @SzpiroConjecture.Corollaries.logTameCond = @_root_.Corollaries.logTameCond ∧
    @SzpiroConjecture.Corollaries.szpiroIndex = @_root_.Corollaries.szpiroIndex ∧
    @SzpiroConjecture.Corollaries.szpiroFieldSharpConst = @_root_.Corollaries.szpiroFieldSharpConst :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CoreArithmeticNs1460.core_arithmetic_eq_lem_3288 : @SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant = @_root_.Arithmetic2.ExplicitConstantsForm.sharpConstant := by
  funext d n
  unfold SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant _root_.Arithmetic2.ExplicitConstantsForm.sharpConstant
  rw [CoreArithmeticNs1460.core_arithmetic_eq_lem_7644]

theorem CoreArithmeticNs1460.zmod_eq_lem_400 : @SzpiroConjecture.Corollaries.SzpiroFieldSharpWith = @_root_.Corollaries.SzpiroFieldSharpWith := rfl

theorem CoreArithmeticNs1460.val_eq_lem_290 : @SzpiroConjecture.Corollaries.szpiroFieldSharpConst = @_root_.Corollaries.szpiroFieldSharpConst := rfl

theorem CoreArithmeticNs1460.statement_type_bridge :
    SzpiroConjecture.OverField = (type_of% (@Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2050.core_arithmetic_prop_lem_1380).1) ∧
    SzpiroConjecture.ConstantComputable = (type_of% @Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs754.computable_eq_lem_350) := by
  unfold SzpiroConjecture.OverField SzpiroConjecture.ConstantComputable
  rw [CoreArithmeticNs1460.core_arithmetic_eq_lem_3288, CoreArithmeticNs1460.zmod_eq_lem_400, CoreArithmeticNs1460.val_eq_lem_290]
  exact ⟨rfl, rfl⟩

theorem CoreArithmeticNs1460.conjecture_proved_entry : SzpiroConjecture.OverField ∧ SzpiroConjecture.ConstantComputable :=
  ⟨CoreArithmeticNs1460.statement_type_bridge.1.mpr (@Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2050.core_arithmetic_prop_lem_1380).1,
    CoreArithmeticNs1460.statement_type_bridge.2.mpr @Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs754.computable_eq_lem_350⟩
