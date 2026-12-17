import Statements.AbcInequalityFields
import Proofs.General.AuxLemmas1372
import Proofs.General.AuxLemmas1367
import Proofs.General.AuxLemmas1368
import Proofs.NumberField.NumberFieldMod48

set_option smartUnfolding false in
theorem FieldBoundsProof.aux_eq_lem_11606 :
    @AbcInequalityFields.AbcStatement.absoluteLogHeight = @_root_.aux_sym_4157.ht ∧
    @AbcInequalityFields.AbcStatement.logarithmicRadical = @_root_.aux_sym_4157.finrankIdealLogDef_6 ∧
    @AbcInequalityFields.AbcStatement.tower = @_root_.aux_sym_4157.aux_sym_8097 ∧
    @AbcInequalityFields.AbcStatement.SharpInequalityAt = @_root_.aux_sym_4157.SharpInequalityAtInternal ∧
    @AbcInequalityFields.AbcStatement.SharpInequalityAllDegrees = @_root_.aux_sym_4157.SharpInequalityAllDegreesInternal ∧
    @AbcInequalityFields.Arithmetic.FixedDegree.SharpInequalityFixedDegree = @_root_.aux_sym_5167.AuxNs1036.SharpInequalityFixedDegreeInternal ∧
    @AbcInequalityFields.Arithmetic.AllDegreesForm.BoundedDegree.InequalityFixedDegree = @_root_.aux_sym_5167.aux_sym_10058.aux_sym_388.InequalityFixedDegreeInternal :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem FieldBoundsProof.aux_sym_1626 :
    AbcInequalityFields.Statement = ((type_of% (aux_sym_5167.AuxNs108.sharpInequalityAllDegrees_of_relative aux_sym_5167.AuxNs108.aux_lem_10145)) ∧
      (type_of% aux_sym_5167.AuxNs1036.aux_lem_23177) ∧
      (type_of% aux_sym_5167.aux_sym_10058.aux_sym_388.aux_lem_24952)) :=
  rfl

theorem FieldBoundsProof.aux_sym_8590 : AbcInequalityFields.Statement :=
  ⟨(aux_sym_5167.AuxNs108.sharpInequalityAllDegrees_of_relative aux_sym_5167.AuxNs108.aux_lem_10145),
    aux_sym_5167.AuxNs1036.aux_lem_23177,
    aux_sym_5167.aux_sym_10058.aux_sym_388.aux_lem_24952⟩
