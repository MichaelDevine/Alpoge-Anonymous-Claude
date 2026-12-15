import Statements.ClassGroupsAndFields
import Proofs.CoreArithmetic.TowerConstantsCoreArithmeticEqPart3

set_option smartUnfolding false in
theorem CoreArithmeticNs990.definitions_rfl_bridge :
    @ClassGroupsAndFields.AbcStatement.tower = @_root_.AbcStatement.tower ∧
    @ClassGroupsAndFields.CountingFields.Subfields = @_root_.CountingFields.Subfields ∧
    @ClassGroupsAndFields.CountingFields.AtMost = @_root_.CountingFields.AtMost ∧
    @ClassGroupsAndFields.CountingFields.index = @_root_.CountingFields.index ∧
    @ClassGroupsAndFields.CountingFields.UnramifiedOutsideWith = @_root_.CountingFields.UnramifiedOutsideWith ∧
    @ClassGroupsAndFields.CountingFields.DiscriminantMultiplicityWith = @_root_.CountingFields.DiscriminantMultiplicityWith ∧
    @ClassGroupsAndFields.CountingFields.NearlyLinearWith = @_root_.CountingFields.NearlyLinearWith ∧
    @ClassGroupsAndFields.CountingFields.MalleUpperWith = @_root_.CountingFields.MalleUpperWith ∧
    @ClassGroupsAndFields.CountingFields.ClassGroupTorsionWith = @_root_.CountingFields.ClassGroupTorsionWith ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith = @_root_.Arithmetic2.Variants.ExplicitInequalities.Torsion2.UnramifiedOutsideWith ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.DiscriminantMultiplicityWith = @_root_.Arithmetic2.Variants.ExplicitInequalities.Torsion2.DiscriminantMultiplicityWith ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.NearlyLinearWith = @_root_.Arithmetic2.Variants.ExplicitInequalities.Torsion2.NearlyLinearWith ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith = @_root_.Arithmetic2.Variants.ExplicitInequalities.Torsion2.MalleUpperWith ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith = @_root_.Arithmetic2.Variants.ExplicitInequalities.Torsion2.ClassGroupTorsionWith ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant = @_root_.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials = @_root_.ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.AllCountsWith = @_root_.ExplicitBounds.CountingFieldsBounds.AllCountsWith ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst = @_root_.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option smartUnfolding false in
theorem CoreArithmeticNs990.statement_type_bridge :
    ClassGroupsAndFields.Statement = ((type_of% @ExplicitBounds.CountingFieldsBounds.TowerConstants.core_arithmetic_eq_lem_23748) ∧ (type_of% @ExplicitBounds.CountingFieldsBounds.TowerConstants.core_arithmetic_eq_lem_10144)) :=
  rfl

set_option smartUnfolding false in
theorem CoreArithmeticNs990.conjecture_proved_entry : ClassGroupsAndFields.Statement :=
  CoreArithmeticNs990.statement_type_bridge.mpr ⟨ExplicitBounds.CountingFieldsBounds.TowerConstants.core_arithmetic_eq_lem_23748, ExplicitBounds.CountingFieldsBounds.TowerConstants.core_arithmetic_eq_lem_10144⟩
