import Proofs.WittSubspace.WittSubspaceNs702MatrixZmod6

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

def WittSubspaceNs862 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) (κ : ℝ)
    (Z X : towerBound → ZMod (p ^ n)) (L : ZMod (p ^ n) → ConvexMeasureCellNs8 W.M), MatrixSumZmodStruct8 ζ ξ κ → MatrixSumZmodStruct4 ζ ξ →
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 Z X 0 b ω) → (∀ z, IsZmodPropPred24 ζ ξ (zmodZmodDef_158 Z X z) false (L z)) →
    IsWittTeichmullerZmodEqPred2 ξ (zmodZmodDef_158 Z X 0) L

def WittSubspaceNs406 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n)
    (V : Bool → towerBound → ZMod (p ^ n)) (L : ZMod (p ^ n) → ConvexMeasureCellNs8 W.M), p ≠ 2 → MatrixSumZmodStruct4 ζ ξ →
    MatrixLinearNs1134 (fun ω b => V b ω) → IsWittTeichmullerZmodEqPred2 ξ V L → IsWittTeichmullerZmodEqPred ξ V L

def WittSubspaceNs996 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : primeZmodDef_40 p) (m : ℕ) (ζ : SchemesCurvesNs758 W (m + 1)) (ξ : MatrixZmodStruct10 W (m + 1))
    (V : Bool → towerBound → ZMod (p ^ (m + 1))) (L : ZMod (p ^ (m + 1)) → ConvexMeasureCellNs8 W.M), MatrixSumZmodStruct4 ζ ξ →
    MatrixLinearNs1134 (fun ω b => V b ω) → IsWittTeichmullerZmodEqPred ξ V L → ∀ (z y : WittSubspaceNs46 p) (a : Unit × Fin (m + 1) → ℝ≥0),
      ∃ c : ℝ, ∀ᶠ D in atTop, ∀ x : WittSubspaceNs46 p, (WittVector.frobenius)^[D + m] x = z →
        MatrixLinearExpansionNs (convexMeasureDef_274 (coeffZmodWittDef L D x) • ξ V (matrixZmodDef_6 y) a) (ξ V (matrixZmodDef_6 (y + z)) a) (c / (p : ℝ) ^ D)

def IsWittSubspaceEqPred78 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : MatrixZmodStruct10 W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (X : MatrixLinearNs850 o Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)))
    (φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ), IsWittSubspaceEqPred172 S U lam o ξ →
    (∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) →
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) 0 b ω) ∧
    ∀ z, IsZmodPropPred24 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (o + 1)) ξ (zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) z) false
      ((X.CombinatoricsGraphNs350 z).map hφ)

def IsWittSubspaceEqPred106 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam o =>
  ∀ (ξ : MatrixZmodStruct10 W (o + 1)) (ι : ℕ ↪ ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (X : MatrixLinearNs850 o Ω (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)))
    (φ : Ω.toCoreArithmeticNs170.Hom W.M.toCoreArithmeticNs170) (hφ : ConvexMeasureNs826.ConvexMeasureNs748 φ), IsWittSubspaceEqPred172 S U lam o ξ →
    (∀ N, MatrixLinearNs1468 N → ConvexMeasureNs826.matrix_linear_prop_lem_2170 φ (hφ Unit) (X.ζ N) = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι N) →
    ((X.CombinatoricsGraphNs350 0).map hφ).up =
      ξ (zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) 0) (matrixZmodDef_6 0) (Pi.single ((), Fin.last o) 1)

def IsWittSubspaceExistsPred254 : Prop := IsPrimePropPred6 fun {p} _ _ _ _ S U lam m =>
  (∀ o, ∃ val_fld_48, IsWittSubspaceEqPred172 S U lam o val_fld_48) → (IsMatrixZmodLtPred S U lam m fun _ => True) → IsWittEventuallyPred S U lam →
    ∀ ξ, IsWittSubspaceEqPred172 S U lam m ξ → WittZmodStruct (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) ξ (primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U))

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
