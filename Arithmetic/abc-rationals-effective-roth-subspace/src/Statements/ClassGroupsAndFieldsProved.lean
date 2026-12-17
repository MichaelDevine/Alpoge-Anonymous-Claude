import Statements.ClassGroupsAndFields
import Proofs.General.AuxLemmas1306

set_option smartUnfolding false in
theorem AuxNs1807.aux_eq_lem_11606 :
    @ClassGroupsAndFields.AbcStatement.tower = @_root_.aux_sym_4157.aux_sym_8097 ∧
    @ClassGroupsAndFields.CountingFields.Subfields = @_root_.AuxNs5023.SubfieldsInternal ∧
    @ClassGroupsAndFields.CountingFields.AtMost = @_root_.AuxNs5023.AtMostInternal ∧
    @ClassGroupsAndFields.CountingFields.index = @_root_.AuxNs5023.index ∧
    @ClassGroupsAndFields.CountingFields.UnramifiedOutsideWith = @_root_.AuxNs5023.finrankPrimeDef_4 ∧
    @ClassGroupsAndFields.CountingFields.DiscriminantMultiplicityWith = @_root_.AuxNs5023.finrankDef_57 ∧
    @ClassGroupsAndFields.CountingFields.NearlyLinearWith = @_root_.AuxNs5023.finrankDef_14 ∧
    @ClassGroupsAndFields.CountingFields.MalleUpperWith = @_root_.AuxNs5023.finrankDef_74 ∧
    @ClassGroupsAndFields.CountingFields.ClassGroupTorsionWith = @_root_.AuxNs5023.numberFieldFinrankCardDef ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.UnramifiedOutsideWith = @_root_.aux_sym_5167.AuxNs105.AuxNs3439.AuxNs219.finrankPrimeDef_4 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.DiscriminantMultiplicityWith = @_root_.aux_sym_5167.AuxNs105.AuxNs3439.AuxNs219.finrankDef_57 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.NearlyLinearWith = @_root_.aux_sym_5167.AuxNs105.AuxNs3439.AuxNs219.finrankDef_14 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.MalleUpperWith = @_root_.aux_sym_5167.AuxNs105.AuxNs3439.AuxNs219.finrankDef_74 ∧
    @ClassGroupsAndFields.Arithmetic.Variants.ExplicitInequalities.Torsion.ClassGroupTorsionWith = @_root_.aux_sym_5167.AuxNs105.AuxNs3439.AuxNs219.numberFieldFinrankCardDef ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.fiveExponentialsConstant = @_root_.aux_sym_4781.aux_sym_2335.AuxStruct14.fiveExponentialsConstantInternal ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.CountsFiveExponentials = @_root_.aux_sym_4781.aux_sym_2335.AuxStruct14.CountsFiveExponentials2 ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.AllCountsWith = @_root_.aux_sym_4781.aux_sym_2335.AllCountsWithInternal ∧
    @ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants.towerConst = @_root_.aux_sym_4781.aux_sym_2335.AuxStruct14.auxDef_5311 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option smartUnfolding false in
theorem AuxNs1807.aux_sym_1626 :
    ClassGroupsAndFields.Statement = ((type_of% @aux_sym_4781.aux_sym_2335.AuxStruct14.countsFiveExponentials) ∧ (type_of% @aux_sym_4781.aux_sym_2335.AuxStruct14.countsSixExponentialsInternal)) :=
  rfl

set_option smartUnfolding false in
theorem AuxNs1807.aux_sym_8590 : ClassGroupsAndFields.Statement :=
  AuxNs1807.aux_sym_1626.mpr ⟨aux_sym_4781.aux_sym_2335.AuxStruct14.countsFiveExponentials, aux_sym_4781.aux_sym_2335.AuxStruct14.countsSixExponentialsInternal⟩
