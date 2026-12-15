import Proofs.PolynomialRings.AbelianSettingMvpolyPolyStruct364
import Proofs.ArtinGalois.LogCotangentMvpolyPolyEq
import Proofs.SchemesCurves.AbelianSettingSchemesCurvesNs398

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj Corollaries.LogCotangent MvPolynomial

def SchemesCurvesNs708 : Prop :=
  ∀ (K : Ground) (A : AbelianVariety K) (r : ℕ) (c : A.WittSubspaceNs1084 (r + 1)),
    (∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m → ∃ Z : Set A.X.left, IsClosed Z ∧
      ∀ P y, c.SchemesCurvesNs798 P y → (Set.range P.left ⊆ Z ↔ aeval y q = 0)) ∧
    ∀ Y Z : Set A.X.left, IsClosed Y → IsClosed Z →
      (∀ P : A.CoreArithmeticNs62 (algebraMap K Algebraic2), Set.range P.left ⊆ Y → Set.range P.left ⊆ Z) → Y ⊆ Z

def MatrixLinearNs2172 : Prop := SchemesCurvesNs398 → WittSubspaceNs72 → SchemesCurvesNs708 → MvpolyPolyStruct232 →
  Corollaries.LogCotangent.MvpolyPolyStruct364 → AbelianSetting.MvpolyPolyStruct364

def WittSubspaceNs620 : Prop := SchemesCurvesNs398 → SchemesCurvesNs668 → WittSubspaceNs72 → SchemesCurvesNs708 → MvpolyPolyStruct232 →
  Corollaries.LogCotangent.MvpolyPolyStruct240 → AbelianSetting.MvpolyPolyStruct240

end AbelianSetting
