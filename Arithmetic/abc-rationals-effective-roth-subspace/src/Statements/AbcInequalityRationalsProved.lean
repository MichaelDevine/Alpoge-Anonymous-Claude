import Statements.AbcInequalityRationals
import Proofs.General.AuxLemmas1320

set_option smartUnfolding false in
theorem AuxNs1015.aux_eq_lem_11606 :
    @AbcInequalityRationals.AbcStatement.naturalRadical = @_root_.aux_sym_4157.aux_sym_9553 ∧
    @AbcInequalityRationals.AbcStatement.NaturalInequalityAt = @_root_.aux_sym_4157.NaturalInequalityAtInternal ∧
    @AbcInequalityRationals.AbcStatement.tower = @_root_.aux_sym_4157.aux_sym_8097 ∧
    @AbcInequalityRationals.AbcStatement.AbcInequality = @_root_.aux_sym_4157.AbcInequalityInternal :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem AuxNs1015.aux_sym_1626 :
    AbcInequalityRationals.Statement = (type_of% aux_sym_5167.aux_lem_13727) :=
  rfl

theorem AuxNs1015.aux_sym_8590 : AbcInequalityRationals.Statement :=
  aux_sym_5167.aux_lem_13727
