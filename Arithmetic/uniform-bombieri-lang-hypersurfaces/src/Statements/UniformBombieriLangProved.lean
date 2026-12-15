import Statements.UniformBombieriLang
import Proofs.CoreArithmetic.NcardEq

theorem CoreArithmeticNs3392.definitions_rfl_bridge :
    @UniformBombieriLang.DynamicalSetting.Closed = @_root_.DynamicalSetting.Closed2 ∧
    @UniformBombieriLang.DynamicalSetting.Irred = @_root_.DynamicalSetting.Irred ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Lang = @_root_.UniformPoints2.PointBounds.Lang ∧
    @UniformBombieriLang.BirationalTypes.Regular = @_root_.GT.Regular2 ∧
    @UniformBombieriLang.BirationalTypes.GeneralType = @_root_.GT.GeneralType ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.CutOutInWeight = @_root_.UniformBounds.GeneralPosition.CutOutInWeight ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.Dominates = @_root_.UniformBounds.GeneralPosition.Dominates ∧
    @UniformBombieriLang.UniformBounds.GeneralPosition.points = @_root_.UniformBounds.GeneralPosition.points_2 ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Uniformly = @_root_.UniformPoints2.PointBounds.Uniformly ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Uniform = @_root_.UniformPoints2.PointBounds.Uniform2 ∧
    @UniformBombieriLang.UniformPoints.PointBounds.Count = @_root_.UniformPoints2.PointBounds.Count2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem CoreArithmeticNs3392.statement_type_bridge : UniformBombieriLang.Statement = ((type_of% @CoreArithmeticNs1782.ncard_eq_lem) ∧ (type_of% @CoreArithmeticNs1782.abelian_heights_eq_lem_20) ∧ (type_of% @CoreArithmeticNs1782.count_2)) :=
  rfl

theorem CoreArithmeticNs3392.conjecture_proved_entry : UniformBombieriLang.Statement :=
  CoreArithmeticNs3392.statement_type_bridge.mpr ⟨CoreArithmeticNs1782.ncard_eq_lem, CoreArithmeticNs1782.abelian_heights_eq_lem_20, CoreArithmeticNs1782.count_2⟩
