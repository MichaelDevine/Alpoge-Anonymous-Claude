import Proofs.AbelianHeights.AbelianSettingClosedIff
import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs1094

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Corollaries.LogCotangent MvPolynomial

def SchemesCurvesNs398 : Prop :=
  ∀ (K : Ground) (A : AbelianVariety K) (r : ℕ) (c : A.WittSubspaceNs1084 (r + 1)),
    ∃ (n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (T : PolynomialRingsNs1094 ρ)
      (e : Additive (A.CoreArithmeticNs62 (algebraMap K Algebraic2)) ≃+ T.ArtinGaloisNs1088 Algebraic2), Homogeneous2 ρ ∧ (∀ j, T.IsChart j) ∧
      ∀ P y, T.ConvexMeasureNs74 (e (.ofMul P)) y ↔ c.SchemesCurvesNs798 P y

def SchemesCurvesNs668 : Prop :=
  ∀ (K : Ground) (A : AbelianVariety K) (r : ℕ) (c : A.WittSubspaceNs1084 (r + 1)) (X : Set A.X.left), IsClosed X →
    ∃ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K), Homogeneous2 σ ∧
      ∀ P y, c.SchemesCurvesNs798 P y → (Set.range P.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0)

def IsSchemesCurvesExistsPred54 : Prop := ∀ (K : Ground) [NumberField K] (A : AbelianVariety K), ∃ m, Nonempty (A.WittSubspaceNs1084 m)

def SchemesCurvesNs746 : Prop :=
  IsSchemesCurvesExistsPred54 → SchemesCurvesNs398 → SchemesCurvesNs668 → WittSubspaceNs72 → IsAbelianHeightsEqPred956 → IsClosedIffPred

def SchemesCurvesNs818 : Prop := SchemesCurvesNs398 → SchemesCurvesNs668 → WittSubspaceNs72 → coreArithmeticDef_1748 → IsClosedExistsPred

end AbelianSetting
