import Statements.MordellPlaneCurves
import Proofs.PolynomialRings.CurveHeightsDiscrFinrankLe

theorem CoreArithmeticNs1680.definitions_rfl_bridge :
    @MordellPlaneCurves.AbcStatement.absoluteLogHeight = @_root_.AbcStatement.ht ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.AlgebraicNumbers = @_root_.Arithmetic2.PlaneModel.AlgebraicNumbers ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.Place = @_root_.Arithmetic2.PlaneModel.Place ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.Genus = @_root_.Arithmetic2.PlaneModel.Genus ∧
    @MordellPlaneCurves.Arithmetic.PlaneModel.HasLargeHeight = @_root_.Arithmetic2.PlaneModel.HasLargeHeight :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem CoreArithmeticNs1680.statement_type_bridge :
    MordellPlaneCurves.Statement = (type_of% @ExplicitBounds.CurveHeights.discr_finrank_le_of_mvpoly_poly_lem) :=
  rfl

theorem CoreArithmeticNs1680.conjecture_proved_entry : MordellPlaneCurves.Statement :=
  @ExplicitBounds.CurveHeights.discr_finrank_le_of_mvpoly_poly_lem
