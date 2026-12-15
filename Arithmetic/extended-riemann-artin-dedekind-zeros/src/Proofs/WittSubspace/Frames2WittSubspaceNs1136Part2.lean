module

public import Proofs.WittSubspace.Frames2MatrixZmodStruct6Part3
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)

def WittSubspaceNs1136 : Prop := IsPrimePrimeNePred fun _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B],
  ConvexMeasureNs1152 ξ (1 : Matrix B B (WittSubspaceNs46 _)) ∧ ∀ g h : Matrix B B (WittSubspaceNs46 _), ConvexMeasureNs1152 ξ g → ConvexMeasureNs1152 ξ h → ConvexMeasureNs1152 ξ (g * h)

def WittSubspaceNs646 : Prop := IsPrimePrimeNePred fun {p} _ _ {_} {n} _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (g h : Matrix B B (WittSubspaceNs46 p)), (∀ a b, (p : WittSubspaceNs46 p) ^ n ∣ g a b - h a b) → ConvexMeasureNs1152 ξ g → ConvexMeasureNs1152 ξ h

def IsMatrixNePred : Prop := IsPrimePrimeNePred fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a b : B) (c : ℤ), a ≠ b → ConvexMeasureNs1152 ξ (Matrix.transvection a b (c : WittSubspaceNs46 p))

def WittSubspaceNs204 : Prop := IsPrimePrimeNePred fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a : B) (t : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ), ConvexMeasureNs1152 ξ (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : MatrixLinearNs370.AlgClosureLoc6 p))))

def MatrixLinearNs1096 : Prop := WittSubspaceNs544 → IsPrimePrimeNePred fun {p} _ _ _ _ _ ξ _ =>
  (∀ {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittSubspaceNs46 p)), g.det = 1 → ConvexMeasureNs1152 ξ g) → IsMatrixZmodExistsPred6 ξ

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
