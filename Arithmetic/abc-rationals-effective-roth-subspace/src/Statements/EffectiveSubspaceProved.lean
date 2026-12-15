import Statements.EffectiveSubspace
import Proofs.WittSubspace.WittSubspaceNs696InfPlaceFinPart2

theorem CoreArithmeticNs2348.definitions_rfl_bridge :
    @EffectiveSubspace.Arithmetic.Roth.Subspace.infiniteNorm = @_root_.Arithmetic2.Roth.Subspace2.infiniteNorm ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.finiteNorm = @_root_.Arithmetic2.Roth.Subspace2.finiteNorm ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.relativeLogHeight = @_root_.Arithmetic2.Roth.Subspace2.relativeLogHeight ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.affineHeight = @_root_.Arithmetic2.Roth.Subspace2.affineHeight ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.formHeight = @_root_.Arithmetic2.Roth.Subspace2.formHeight ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.listHeight = @_root_.Arithmetic2.Roth.Subspace2.listHeight ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.leftHandSide = @_root_.Arithmetic2.Roth.Subspace2.lhs ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.Frames = @_root_.Arithmetic2.Roth.Subspace2.Frames2 ∧
    @EffectiveSubspace.Arithmetic.Roth.Subspace.singleBound = @_root_.Arithmetic2.Roth.Subspace2.singleBound :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CoreArithmeticNs2348.statement_type_bridge :
    EffectiveSubspace.Statement = (type_of% @ExplicitBounds.WittSubspaceNs696.witt_subspace_prop_of_inf_place_fin_place_lem_14) :=
  rfl

theorem CoreArithmeticNs2348.conjecture_proved_entry : EffectiveSubspace.Statement :=
  @ExplicitBounds.WittSubspaceNs696.witt_subspace_prop_of_inf_place_fin_place_lem_14
