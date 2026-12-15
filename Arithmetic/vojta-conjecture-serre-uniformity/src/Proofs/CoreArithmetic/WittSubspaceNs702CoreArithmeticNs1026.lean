import Proofs.WittSubspace.WittSubspaceNs702WittSubspaceRule

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

def CoreArithmeticNs1026 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (N N' : ConvexMeasureCellNs8 W.M),
    N.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) → N.deriv_norm_integral_le_lem_2 = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) 1) →
    N'.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) → N'.deriv_norm_integral_le_lem_2 = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p o) 0) →
    FilteredRingGrading.ConvexMeasureNs1104 (fun b : Bool => if b then N.up else N'.up) (fun b => if b then N.deriv_norm_integral_le_lem_2 else N'.deriv_norm_integral_le_lem_2)

def IsZmodLePred8 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (IsArtinGaloisEqPred2082 : towerBound → ZMod (p ^ (m + 1))) (N N' : ConvexMeasureCellNs8 W.M), c ≤ o →
    (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) →
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω) →
    N.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) → N.deriv_norm_integral_le_lem_2 = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p m) 1) →
    N'.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) → N'.deriv_norm_integral_le_lem_2 = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p o) 0) →
    FilteredRingGrading.WittSubspacePointsNs4 (N'.up ⊞₂ N.up) (N'.deriv_norm_integral_le_lem_2 ⊞₂ N.deriv_norm_integral_le_lem_2)
      (S.G (artinGaloisDef_1432 U) (o + 1) (o + 1) (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω + (p : ZMod (p ^ (m + 1))) ^ c *
        polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) ω)))

def MatrixLinearNs1038 : Prop := IsPrimePropPred6 fun {p} _ _ {W} _ S U lam m =>
  ∀ (o : ℕ), o < m + 1 → ∀ (ι : ℕ ↪ ℕ) (c : ℕ) (IsArtinGaloisEqPred2082 : towerBound → ZMod (p ^ (m + 1))) (N' : ConvexMeasureCellNs8 W.M), c ≤ o →
    (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) →
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 IsArtinGaloisEqPred2082 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 b ω) →
    N'.up = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (coreArithmeticDef_62 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) → N'.deriv_norm_integral_le_lem_2 = S.IsMatrixLinearExistsPred624 (artinGaloisDef_1432 U) lam ι (hyp (1 : MatrixLinearNs806 p o) 0) →
    ∃ c' : ℝ, ∀ᶠ D in atTop, N'.WittSubspaceNs26 p D c'
      (S.G (artinGaloisDef_1432 U) (o + 1) (o + 1) (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsArtinGaloisEqPred2082 ω + (p : ZMod (p ^ (m + 1))) ^ c *
        polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) ω)))

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
