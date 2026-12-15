module

public import Proofs.ConvexMeasure.WittSubspaceNs122SuppNe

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

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

structure ConvexMeasureNs1798 (D : ConvexMeasureNs90 W) (η l : ℝ) (G : ConvexMeasureNs1340 W j) where
  T : TensorLiouvilleNs186 (convexMeasureDef_540 W j) (convexMeasureDef_100 G)
  Z : ConvexMeasureNs198 p T.N
  submodule_zmod_ne_zero_fld : ∀ d : ArtinGaloisStruct14 p, d ≠ 0 → Z.F 1 d = T.low (zmodZmodDef_114 G (Submodule.span (ZMod p) {d}))
  prop_fld_692 : ∀ φ, MatrixLinearNs2146 p φ → Z.H 1 φ = T.matrixLinearDef_1292.convexMeasureDef_370 (IsMatrixLinearExistsPred62 D η l G φ)

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

namespace ConvexMeasureNs1798

variable (O : ConvexMeasureNs1798 D η l G)

abbrev matrixLinearDef_1292 (u : W.M.F) : O.T.N.F := O.T.matrixLinearDef_1292.convexMeasureDef_370 u

abbrev G' (a : IsSubmoduleIffPred42 p j) : O.T.N.F := O.matrixLinearDef_1292 (G.up (j + 1) (artinGaloisDef_1418 a))

def matrixLinearDef_336 (g : MatrixLinearNs806 p j) (i : ℕ) : O.T.N.F := O.T.low fun d => convexMeasureDef_164 G g ((Finset.range d).erase i)

end ConvexMeasureNs1798

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
