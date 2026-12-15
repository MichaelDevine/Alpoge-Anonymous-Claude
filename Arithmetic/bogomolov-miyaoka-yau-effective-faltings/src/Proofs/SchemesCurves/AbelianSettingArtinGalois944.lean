import Proofs.CoreArithmetic.CoreArithmeticUnitPart9
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsStruct432
import Proofs.SchemesCurves.AbelianSettingAlgebraic2Part2

open ExplicitBounds ExplicitBounds.LinearRecurrenceNatNs ExplicitBounds.TorusFourierNs22
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
    Height Module
  Matrix IsDedekindDomain CoreArithmeticNs2522 CoreArithmeticNs120 CoreArithmeticNs1526

def CoreArithmeticNs1384.artinGaloisDef_944 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b n : ℕ) : ℕ :=
  (b + 1) * CoreArithmeticNs120.abelianHeightsDef_6 b n (abelianHeightsDef_378 b n (artinGaloisDef_182 e C b))

namespace AbelianSetting

open CoreArithmeticNs1384 (artinGaloisDef_944)

def IsComputableEqPred : Prop := CMFieldProperties ∧ ∀ e C, (WittSubspaceNs424.PolynomialRingsNs780 e C → PolynomialRingsNs100 (coreArithmeticDef_1784 e C) ∧
  Torsion2 (torsionBound e C) ∧ Count2 (artinGaloisDef_944 e C) ∧ IsMatrixIffPred (fun T => coreArithmeticDef_1092 T e C) Exists ∧
    IsMatrixIffPred (fun T δ => coreArithmeticDef_612 T δ e C) ExistsUnique) ∧ (IsMatrixIffPred (fun T => coreArithmeticDef_1092 T e C) fun _ =>
      True) ∧
    (Computable e → Computable₂ C →
      Computable (coreArithmeticDef_1784 e C) ∧ Computable₂ (torsionBound e C) ∧
        Computable₂ (artinGaloisDef_944 e C))

end AbelianSetting
