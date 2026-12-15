import Statements.SerreUniformityQuestion
import Proofs.CoreArithmetic.AbelianHeightsNs304CoreArithmetic1362

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem CoreArithmeticNs556.definitions_rfl_bridge :
    @SerreUniformityQuestion.GaloisImages.Points = @_root_.GaloisImages.PointBounds ∧
    @SerreUniformityQuestion.GaloisImages.arithmeticAction = @_root_.GaloisImages.arithmeticAction ∧
    @SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication = @_root_.GaloisImages.WithoutComplexMultiplication ∧
    @SerreUniformityQuestion.GaloisImages.ContainsSpecialLinear = @_root_.GaloisImages.ContainsSpecialLinear ∧
    @SerreUniformityQuestion.GaloisImages.Full = @_root_.GaloisImages.Full :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem CoreArithmeticNs556.statement_type_bridge (c : ℕ) (h : _root_.GaloisImages.Uniform2 c) : SerreUniformityQuestion.LargeImageAbove c =
    (type_of% fun F i j W k hW p hp => (@h F i j W k hW p hp).1) := rfl

theorem CoreArithmeticNs556.cut (c : ℕ) (h : _root_.GaloisImages.Uniform2 c) : SerreUniformityQuestion.LargeImageAbove c :=
  fun F i j W k hW p hp => (@h F i j W k hW p hp).1

theorem CoreArithmeticNs556.conjecture_proved_entry : SerreUniformityQuestion.LargeImageAbove (2 ^ 2 ^ 2 ^ 20) := CoreArithmeticNs556.cut _ AbelianHeightsNs304.ncard_eq_lem
