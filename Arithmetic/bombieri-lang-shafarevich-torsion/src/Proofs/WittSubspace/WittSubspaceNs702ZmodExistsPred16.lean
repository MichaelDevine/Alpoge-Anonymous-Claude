import Proofs.WittSubspace.WittSubspaceNs702WittSubspaceRule

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

def IsZmodExistsPred16 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : MatrixZmodStruct10 W (m + 1)) (val_fld_48 : MatrixZmodStruct10 W (o + 1)) (ι : ℕ ↪ ℕ)
    (IsArtinGaloisEqPred2082 : towerBound → ZMod (p ^ (m + 1))), IsWittSubspaceEqPred172 S U lam m ξ → IsWittSubspaceEqPred172 S U lam o val_fld_48 →
    (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) →
    (∃ I : Finset CombinatoricsGraphNs16, IsCoreArithmeticIffPred60 p m ι 1 ∉ I ∧ DependsOn IsArtinGaloisEqPred2082 (I : Set CombinatoricsGraphNs16)) →
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω) →
    (∃ N : ConvexMeasureCellNs8 W.M, IsZmodPropPred24 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) ξ (zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0) true N ∧
      N.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) ∧ N.deriv_norm_integral_le_lem_2 = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) 1)) ∧
    ∃ N' : ConvexMeasureCellNs8 W.M, IsZmodPropPred24 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (o + 1)) val_fld_48
        (fun b ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω)) false N' ∧
      N'.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) ∧ N'.deriv_norm_integral_le_lem_2 = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p o) 0)

def CoreArithmeticNs1504 : Prop := IsMatrixPrimeZmodEqPred → MatrixLinearNs892 → IsZmodExistsPred16

def IsZmodExistsPred8 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : MatrixZmodStruct10 W (m + 1)) (val_fld_48 : MatrixZmodStruct10 W (o + 1)) (ι : ℕ ↪ ℕ)
    (IsArtinGaloisEqPred2082 : towerBound → ZMod (p ^ (m + 1))) (c : ℕ) (t : AlgClosureLoc6 p), IsWittSubspaceEqPred172 S U lam m ξ → IsWittSubspaceEqPred172 S U lam o val_fld_48 →
    (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) →
    (∃ I : Finset CombinatoricsGraphNs16, IsCoreArithmeticIffPred60 p m ι 1 ∉ I ∧ DependsOn IsArtinGaloisEqPred2082 (I : Set CombinatoricsGraphNs16)) →
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω) →
    val_fld_48 (fun b ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω))
             (matrixZmodDef_6 ((p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0) (matrixZmodDef_6 ((p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def IsWittSubspaceEqPred1100 : Prop := CoreArithmeticNs2248 → WittSubspaceRuleNs2 → IsZmodExistsPred16 → IsZmodLePred6 → IsZmodExistsPred8

def WittSubspaceNs1150 : Prop := IsZmodExistsPred8 → IsPrimePropPred6 fun S U lam m => IsMatrixZmodLtPred S U lam m MatrixStruct46

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
