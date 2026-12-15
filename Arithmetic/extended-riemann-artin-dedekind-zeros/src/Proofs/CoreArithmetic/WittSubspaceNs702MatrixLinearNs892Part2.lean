module

public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDensePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureCellPart2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
open ArtinDedekindLSeries.WittSubspaceNs408 PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

def MatrixLinearNs892 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) [W.IsDense] (D : ConvexMeasureNs90 W) (S : WittSubspaceNs1120 D)
  (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ), IsOpen U → U ⊆ matrix_linear_eq_lem_80 p → ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam →
    S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) l) =
        S.co (artinGaloisDef_1432 U) lam (m + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) ⊞₂ lam • MatrixLinearNs370.convexMeasureDef_424 W {IsCoreArithmeticIffPred60 p m ι l} ∧
      MatrixLinearNs370.ConvexMeasureConeNs26 {IsCoreArithmeticIffPred60 p m ι l} (S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) l))

def IsMatrixPrimeZmodEqPred : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n)
  (ξ : MatrixZmodStruct10 W n) {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n)) (l : A) (N : ConvexMeasureCellNs8 W.M) (h : SchemesCurvesNs400),
    MatrixLinearNs1134 (fun ω α => Z α ω) → (∀ a, h • ζ Z a = ζ (fun α => convex_measure_eq_lem_1760 h (Z α)) a) →
    (∀ {σ : Type} [Fintype σ] (w : Matrix σ A (WittSubspaceNs46 p)) a, IsFrame w →
      h • ξ Z w a = ξ (fun α => convex_measure_eq_lem_1760 h (Z α)) w a) →
    IsZmodPropPred24 ζ ξ Z l N → IsZmodPropPred24 ζ ξ (fun α => convex_measure_eq_lem_1760 h (Z α)) l (ConvexMeasureCellNs8.map (W.prop_fld_1460 h) N)

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702
