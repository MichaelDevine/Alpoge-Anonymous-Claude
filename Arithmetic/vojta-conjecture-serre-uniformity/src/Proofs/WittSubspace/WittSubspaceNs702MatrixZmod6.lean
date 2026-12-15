import Proofs.WittSubspace.AllDegreesFormAbstractWittSubspace1002

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {n : ℕ}

def matrixZmodDef_6 (y : WittSubspaceNs46 p) : Matrix Unit Bool (WittSubspaceNs46 p) := Matrix.of fun _ b => if b then y else 1

def zmodZmodDef_158 (Z X : towerBound → ZMod (p ^ n)) (z : ZMod (p ^ n)) : Bool → towerBound → ZMod (p ^ n) :=
  fun b ω => if b then X ω else Z ω + z * X ω

def IsWittTeichmullerZmodEqPred2 (ξ : MatrixZmodStruct10 W n) (V : Bool → towerBound → ZMod (p ^ n)) (L : ZMod (p ^ n) → ConvexMeasureCellNs8 W.M) : Prop :=
  ∀ (z : ZMod (p ^ n)) (t : (AlgClosureLoc6 p)ˣ) (y : WittSubspaceNs46 p) (a : Unit × Fin n → ℝ≥0),
    IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 ((L z).tor p D (wittSubspaceDef_788 D t)) • ξ V (matrixZmodDef_6 y) a)
      (ξ V (matrixZmodDef_6 ((z.val : WittSubspaceNs46 p) + WittVector.teichmuller p ((t⁻¹ : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p) * (y - (z.val : WittSubspaceNs46 p)))) a)

def IsWittTeichmullerZmodEqPred (ξ : MatrixZmodStruct10 W n) (V : Bool → towerBound → ZMod (p ^ n)) (L : ZMod (p ^ n) → ConvexMeasureCellNs8 W.M) : Prop :=
  ∀ (w : ZMod (p ^ n)) (t : AlgClosureLoc6 p) (y : WittSubspaceNs46 p) (a : Unit × Fin n → ℝ≥0),
    IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 (wittZmodDef L D w (wittSubspaceDef_1002 D t)) • ξ V (matrixZmodDef_6 y) a)
      (ξ V (matrixZmodDef_6 (y + WittVector.teichmuller p t * (w.val : WittSubspaceNs46 p))) a)

def IsWittEventuallyPred {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) (U : Set ℝ) (lam : ℝ≥0) : Prop :=
  ∀ (o : ℕ) (ξ : MatrixZmodStruct10 W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (X : MatrixLinearNs850 o Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)))
    (φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ), IsWittSubspaceEqPred172 S U lam o ξ →
    (∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) → ∀ z : WittSubspaceNs46 p, ∃ c : ℝ, ∀ᶠ D in atTop,
      ∀ x : WittSubspaceNs46 p, (WittVector.frobenius)^[D + o] x = z →
        MatrixLinearExpansionNs (convexMeasureDef_274 (coeffZmodWittDef (fun y => (X.CombinatoricsGraphNs350 y).map hφ) D x) • ((X.CombinatoricsGraphNs350 0).map hφ).up)
          (ξ (zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) 0) (matrixZmodDef_6 z) (Pi.single ((), Fin.last o) 1))
          (c / (p : ℝ) ^ D)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
