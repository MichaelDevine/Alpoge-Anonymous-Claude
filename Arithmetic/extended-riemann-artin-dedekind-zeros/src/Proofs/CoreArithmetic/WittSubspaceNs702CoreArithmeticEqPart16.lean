module

public import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmeticEqPart15
public import Proofs.CombinatoricsGraph.CoreArithmeticNs962PolynomialRingsLe
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370DefsTowerBound
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open ArtinDedekindLSeries.WittSubspaceNs408 PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

theorem core_arithmetic_eq_lem_2186 : IsPrimeZmodEqPred8 := by
  intro p _ _ m A _ _ Z IsConvexMeasureExistsPred82
  have names : MatrixLinearNs370.MatrixLinearNs1134 fun ω k =>
      polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k) : IsSubmoduleIffPred42 p m) ω :=
    MatrixLinearNs370.CoreArithmeticNs962.core_arithmetic_eq_lem_1048 (Function.Embedding.refl ℕ) (1 : MatrixLinearNs806 p m) (IsCoreArithmeticExistsPred320 A)
  obtain ⟨g, hg⟩ := MatrixLinearNs370.conj' names.1 IsConvexMeasureExistsPred82.1 (MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 names IsConvexMeasureExistsPred82)
  have ex : ∃ g : SchemesCurvesNs400, ∀ k, convex_measure_eq_lem_1760 g (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k) : IsSubmoduleIffPred42 p m)) = Z k :=
    ⟨g, fun k => funext fun ω => congrFun (congrFun hg ω) k⟩
  intro k
  unfold matrix_linear_prop_lem_30
  simp only [ex, ↓reduceDIte]
  exact ex.choose_spec k

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
