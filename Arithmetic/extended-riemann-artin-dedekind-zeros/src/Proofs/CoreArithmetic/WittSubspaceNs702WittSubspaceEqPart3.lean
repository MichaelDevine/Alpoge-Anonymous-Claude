module

public import Proofs.CoreArithmetic.WittSubspaceNs702CoreArithmeticEqPart15
public import Proofs.CoreArithmetic.WittSubspaceNs408WittSubspaceLe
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

namespace CoreArithmeticNs2214

theorem witt_subspace_eq_lem_1874 {Γ : Type} (a b : SchemesCurvesNs400) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 (a * b) Z = convex_measure_eq_lem_1760 a (convex_measure_eq_lem_1760 b Z) := by
  rfl

theorem core_arithmetic_eq_lem_12090 {Γ : Type} (a : SchemesCurvesNs400) (Z : towerBound → Γ) : convex_measure_eq_lem_1760 a⁻¹ (convex_measure_eq_lem_1760 a Z) = Z := by
  rw [← witt_subspace_eq_lem_1874, inv_mul_cancel]
  rfl

end CoreArithmeticNs2214

open CoreArithmeticNs2214 in
theorem core_arithmetic_eq_lem_14790 : CoreArithmeticNs2214 := by
  intro h_le_hyp_10214 p _ _ W _ D S U lam m hU hUI h_step_hyp_7150 R h h' g v j abs_sum_le_lem_246 hvu hj hg0 hgh h_eq_hyp_9790
  have key := h_le_hyp_10214 core_arithmetic_lt_lem_322 p W D S U lam m hU hUI h_step_hyp_7150 (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val abs_sum_le_lem_246 hvu hj hg0 hgh (fun l hl => by rw [witt_subspace_eq_lem_1874, h_eq_hyp_9790 l hl, core_arithmetic_eq_lem_12090])
  rw [← key, smul_smul, mul_inv_cancel_left]

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
