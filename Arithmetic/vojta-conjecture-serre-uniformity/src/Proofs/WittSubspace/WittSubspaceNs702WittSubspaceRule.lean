import Proofs.WittSubspace.WittSubspaceNs702MatrixZmod6
import Proofs.CoreArithmetic.WittSubspaceNs702MatrixLinearNs892

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

def WittSubspaceRuleNs2 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : MatrixZmodStruct10 W (m + 1)) (val_fld_48 : MatrixZmodStruct10 W (o + 1)), IsWittSubspaceEqPred172 S U lam m ξ →
    IsWittSubspaceEqPred172 S U lam o val_fld_48 → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ (m + 1)))
      (w : Matrix Unit A (WittSubspaceNs46 p)), MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w →
      (∀ k, ∃ r : ℤ, (p : WittSubspaceNs46 p) ^ (o + 1) ∣ w () k - r) →
      val_fld_48 (fun α ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
        ξ Z w (Pi.single ((), ⟨o, ho⟩) 1)

def IsZmodExistsPred6 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ξ : MatrixZmodStruct10 W (m + 1)) (val_fld_48 : MatrixZmodStruct10 W (o + 1)) (ι : ℕ ↪ ℕ)
    (IsArtinGaloisEqPred2082 : towerBound → ZMod (p ^ (m + 1))), IsWittSubspaceEqPred172 S U lam m ξ → IsWittSubspaceEqPred172 S U lam o val_fld_48 →
    (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) →
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω) →
    (∃ N : ConvexMeasureCellNs8 W.M, IsZmodPropPred24 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (m + 1)) ξ (zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0) true N ∧
      N.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) ∧ N.deriv_norm_integral_le_lem_2 = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) 1)) ∧
    ∃ N' : ConvexMeasureCellNs8 W.M, IsZmodPropPred24 (S.polynomial_rings_mem_lem_2 (artinGaloisDef_1432 U) (o + 1)) val_fld_48
        (fun b ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω)) false N' ∧
      N'.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) ∧ N'.deriv_norm_integral_le_lem_2 = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p o) 0)

def IsWittSubspaceEqPred16 : Prop := IsMatrixPrimeZmodEqPred → MatrixLinearNs892 → IsZmodExistsPred6

def IsZmodLePred6 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (t : (AlgClosureLoc6 p)ˣ) (IsArtinGaloisEqPred2082 : towerBound → ZMod (p ^ (m + 1))) (N N' : ConvexMeasureCellNs8 W.M), c ≤ o →
    (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) →
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω) →
    N.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) → N.deriv_norm_integral_le_lem_2 = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) 1) →
    N'.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) → N'.deriv_norm_integral_le_lem_2 = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p o) 0) →
    ∃ C : ℝ, ∀ᶠ D in atTop,
      MatrixLinearExpansionNs (convexMeasureDef_274 (N'.tor p D (wittSubspaceDef_788 D t⁻¹)) •
          S.G (artinGaloisDef_1432 U) (o + 1) (o + 1) (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω + (p : ZMod (p ^ (m + 1))) ^ c *
            polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) ω)))
        (convexMeasureDef_274 (N.tor p D (wittSubspaceDef_788 D t)) •
          S.G (artinGaloisDef_1432 U) (o + 1) (o + 1) (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω + (p : ZMod (p ^ (m + 1))) ^ c *
            polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) ω)))
        (C / (p : ℝ) ^ D)

def IsZmodLtPred6 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ) (ho : o < m + 1) (ξ : MatrixZmodStruct10 W (m + 1)) (val_fld_48 : MatrixZmodStruct10 W (o + 1)) (ι : ℕ ↪ ℕ)
    (IsArtinGaloisEqPred2082 : towerBound → ZMod (p ^ (m + 1))) (c : ℕ) (t : AlgClosureLoc6 p), IsWittSubspaceEqPred172 S U lam m ξ → IsWittSubspaceEqPred172 S U lam o val_fld_48 →
    (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) →
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω) →
    val_fld_48 (fun b ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω))
             (matrixZmodDef_6 ((p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t)) (Pi.single ((), Fin.last o) 1) =
      ξ (zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0) (matrixZmodDef_6 ((p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t))
        (Pi.single ((), ⟨o, ho⟩) 1)

def WittSubspaceNs650 : Prop := CoreArithmeticNs2248 → WittSubspaceRuleNs2 → IsZmodExistsPred6 → IsZmodLePred6 → IsZmodLtPred6

def IsWittSubspaceEqPred1174 : Prop := IsZmodLtPred6 → IsPrimePropPred6 fun S U lam m => IsMatrixZmodLtPred S U lam m MatrixStruct46

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
