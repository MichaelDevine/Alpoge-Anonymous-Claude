module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart57

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

structure ConvexMeasureNs1798.Lift (O : ConvexMeasureNs1798 D η l G) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0)
    (q : ConvexMeasureNs1340 W (j + 1)) : Prop where
  convex_measure_ne_zero_lem_166 : ConvexMeasureNs1140 p γ
  convex_measure_eq_lem_1910 : ConvexMeasureStruct116 q
  le : Le q fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E
  prop_fld_1324 : ∀ L, MatrixLinearNs1134 L → tensorLiouvilleDef_126 (q L) (G.up (j + 1) L) = ϱ * (j * absDef_16 η)
  matrixLinearDef_1292 : O.matrixLinearDef_1292 (q (artinGaloisDef_1418 (convexMeasureDef_40 0))) = ϱ • O.G' (convexMeasureDef_40 0) ⊞₂ O.Z.F γ (Finsupp.single 0 1)
  sum_ne_zero_of_abs_lem : ∀ L, MatrixLinearNs1134 L → MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) L) (q L) (matrix_linear_le_lem_12 D η l j ϱ γ L)

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
