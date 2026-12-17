import Statements.SzpiroConjecture
import Proofs.General.AuxLemmas1146
import Proofs.Computability.Computable89

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

set_option smartUnfolding false in
theorem AuxNs2535.aux_eq_lem_4942 : @SzpiroConjecture.AbcStatement.tower = @_root_.aux_sym_4157.aux_sym_8097 := rfl

theorem AuxNs2535.aux_eq_lem_11606 :
    @SzpiroConjecture.Corollaries.DivAt = @_root_.AuxNs3019.DivAtInternal ∧
    @SzpiroConjecture.Corollaries.IntegralAt = @_root_.AuxNs3019.AuxNs5239 ∧
    @SzpiroConjecture.Corollaries.IsModelAt = @_root_.AuxNs3019.IsModelAtInternal ∧
    @SzpiroConjecture.Corollaries.minDiscOrd = @_root_.AuxNs3019.aux_sym_708 ∧
    @SzpiroConjecture.Corollaries.condExp = @_root_.AuxNs3019.aux_sym_164 ∧
    @SzpiroConjecture.Corollaries.logMinDisc = @_root_.AuxNs3019.logMinDisc_2 ∧
    @SzpiroConjecture.Corollaries.logTameCond = @_root_.AuxNs3019.logTameCond_2 ∧
    @SzpiroConjecture.Corollaries.szpiroIndex = @_root_.AuxNs3019.szpiroIndex_2 ∧
    @SzpiroConjecture.Corollaries.szpiroFieldSharpConst = @_root_.AuxNs3019.szpiroFieldSharpConst_2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem AuxNs2535.sharpConstant_eq : @SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant = @_root_.aux_sym_5167.AuxNs2861.sharpConstant_2 := by
  funext d n
  unfold SzpiroConjecture.Arithmetic.ExplicitConstantsForm.sharpConstant _root_.aux_sym_5167.AuxNs2861.sharpConstant_2
  rw [AuxNs2535.aux_eq_lem_4942]

theorem AuxNs2535.aux_lem_11449 : @SzpiroConjecture.Corollaries.SzpiroFieldSharpWith = @_root_.AuxNs3019.SzpiroFieldSharpWithInternal := rfl

theorem AuxNs2535.aux_eq_lem_10160 : @SzpiroConjecture.Corollaries.szpiroFieldSharpConst = @_root_.AuxNs3019.szpiroFieldSharpConst_2 := rfl

theorem AuxNs2535.aux_sym_1626 :
    SzpiroConjecture.OverField = (type_of% (@aux_sym_5167.AuxNs2305.SzpiroFieldBounds.szpiro_field_bounds).1) ∧
    SzpiroConjecture.ConstantComputable = (type_of% @aux_sym_5167.AuxNs2305.AuxNs1442.szpiroConstant_computable) := by
  unfold SzpiroConjecture.OverField SzpiroConjecture.ConstantComputable
  rw [AuxNs2535.sharpConstant_eq, AuxNs2535.aux_lem_11449, AuxNs2535.aux_eq_lem_10160]
  exact ⟨rfl, rfl⟩

theorem AuxNs2535.aux_sym_8590 : SzpiroConjecture.OverField ∧ SzpiroConjecture.ConstantComputable :=
  ⟨AuxNs2535.aux_sym_1626.1.mpr (@aux_sym_5167.AuxNs2305.SzpiroFieldBounds.szpiro_field_bounds).1,
    AuxNs2535.aux_sym_1626.2.mpr @aux_sym_5167.AuxNs2305.AuxNs1442.szpiroConstant_computable⟩
