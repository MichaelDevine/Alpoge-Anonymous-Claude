module

public import Proofs.CoreArithmetic.WittSubspaceNs702ZmodEqPred34Part2
public import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmetic270Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open ArtinDedekindLSeries.WittSubspaceNs408 PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

theorem matrix_linear_prop_lem_504 (data : IsCoreArithmeticEqPred1486) (h_step_hyp_22206 : IsPrimeZmodEqPred8) (move : CoreArithmeticNs2214) (base : IsZmodEqPred34)
    (congr : WittSubspaceNs658) (zmod_eq_lem_226 : WittSubspaceNs166) (names : MatrixLinearNs296) (pull : IsMatrixSumZmodEqPred) (polynomial_rings_prop_lem_2038 : MatrixLinearNs1532)
    (h_step_hyp_31516 : WittSubspaceLatticeNs) (core_arithmetic_eq_lem_5888 : MatrixLinearNs894) (wittSubspaceDef_454 : CoreArithmeticNs1738) (second : MatrixLinearNs302) (h_step_hyp_40546 : MatrixLinearNs892)
    (polynomial_rings_prop_lem_952 : IsMatrixPrimeZmodEqPred) : IsPrimeExistsPred62 := by
  intro _ core_arithmetic_eq_lem_22754 lines p _ _ W _ D S U lam m hU hI ok
  have h_step_hyp_63414 : IsCoreArithmeticNeZeroPred24 := move core_arithmetic_eq_lem_22754
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨coreArithmeticDef_1760 R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base h_step_hyp_22206 p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a IsConvexMeasureExistsPred82 h_mem_hyp_862 hw
    exact pull h_step_hyp_22206 h_step_hyp_63414 names p W D S U lam m hU hI ok R Z L w a IsConvexMeasureExistsPred82 h_mem_hyp_862 hw
  · intro A σ _ _ _ Z w a g IsConvexMeasureExistsPred82 hw
    exact zmod_eq_lem_226 h_step_hyp_22206 h_step_hyp_63414 p W D S U lam m hU hI ok R Z w a g IsConvexMeasureExistsPred82 hw
  · intro A σ _ _ _ Z w w' a IsConvexMeasureExistsPred82 hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a IsConvexMeasureExistsPred82 hw hc
  · intro A _ _ Z l IsConvexMeasureExistsPred82
    have e0 : (1 : MatrixLinearNs806 p m).1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 := rfl
    have e1 : matrix_linear_eq_lem_120 (1 : MatrixLinearNs806 p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, convex_measure_eq_lem_1760 (matrix_linear_prop_lem_30 m Z) (polynomial_rings_iff_lem_218 (Function.Embedding.refl ℕ) ((1 : MatrixLinearNs806 p m).1 (convexMeasureDef_40 (IsCoreArithmeticExistsPred320 A k)))) = Z k :=
      h_step_hyp_22206 p m Z IsConvexMeasureExistsPred82
    exact ⟨_, polynomial_rings_prop_lem_2038 p W D S U lam m hU hI ok R Z _ 1 l IsConvexMeasureExistsPred82 e0 e1 spec,
      h_step_hyp_31516 h_step_hyp_22206 h_step_hyp_63414 p W D S U lam m hU hI ok R Z _ 1 l IsConvexMeasureExistsPred82 e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' IsConvexMeasureExistsPred82 hZ'
    exact core_arithmetic_eq_lem_5888 h_step_hyp_22206 h_step_hyp_63414 polynomial_rings_prop_lem_2038 h_step_hyp_31516 h_step_hyp_40546 polynomial_rings_prop_lem_952 p W D S U lam m hU hI ok R Z Z' IsConvexMeasureExistsPred82 hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact wittSubspaceDef_454 p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second h_step_hyp_22206 h_step_hyp_63414 polynomial_rings_prop_lem_2038 h_step_hyp_31516 h_step_hyp_40546 polynomial_rings_prop_lem_952 p W D S U lam m hU hI ok R ι i l c hc

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
