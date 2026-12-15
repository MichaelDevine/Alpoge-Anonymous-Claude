import Proofs.SchemesCurves.AbelianSettingSchemesCurvesNs232
import Proofs.SchemesCurves.AbelianSettingSchemesCurvesNs398
import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs1118

namespace AbelianSetting.SchemesCurvesNs232

open CategoryTheory AlgebraicGeometry MonObj NumberField Corollaries.LogCotangent MvPolynomial

def IsMvpolyPolyExistsPred204 : Prop :=
  ∀ (K : Ground) [NumberField K] (G : SchemesCurvesNs232 K), ∃ (r n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)
    (T : PolynomialRingsNs1094 ρ) (X : PolynomialRingsNs1118 T G.t) (ψ : ∀ (R : Type) [CommRing R] [Algebra K R],
      X.ArtinGaloisNs1088 R ≃+ Additive (Over.mk (specMap (algebraMap K R)) ⟶ G.X)), Homogeneous2 ρ ∧ (∀ j, T.IsChart j) ∧
      ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : X.ArtinGaloisNs1088 R),
        (ψ S (X.map f P)).toMul.left = specMap (f : R →+* S) ≫ (ψ R P).toMul.left

def SchemesCurvesNs930 : Prop := IsSchemesCurvesExistsPred54 → IsMvpolyPolyExistsPred204

def SchemesCurvesNs192 : Prop :=
  ∀ (K : Ground) (G : SchemesCurvesNs232 K) (r : ℕ) (κ : Type) (ρ : κ → MvPolynomial (Fin (r + 1)) K)
    (T : PolynomialRingsNs1094 ρ) (ψ : ∀ (R : Type) [CommRing R] [Algebra K R],
      T.ArtinGaloisNs1088 R ≃+ Additive (Over.mk (specMap (algebraMap K R)) ⟶ G.X)),
    (∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T.ArtinGaloisNs1088 R),
      (ψ S (T.map f P)).toMul.left = specMap (f : R →+* S) ≫ (ψ R P).toMul.left) →
    (∃ c : G.WittSubspaceNs1084 (r + 1), (∀ o, c.IsChart o ↔ T.IsChart o) ∧
      ∀ P y, T.ConvexMeasureNs74 P y ↔ c.SchemesCurvesNs798 (ψ Algebraic2 P).toMul y) ∧
    ∀ X : Set G.X.left, IsClosed X → ∃ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K), Homogeneous2 σ ∧
      ∀ P y, T.ConvexMeasureNs74 P y → (Set.range (ψ Algebraic2 P).toMul.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0)

def IsSchemesCurvesEqPred66 : Prop := IsMvpolyPolyExistsPred204 → MvpolyPolyStruct394 → MvpolyPolyStruct130 → SchemesCurvesNs192 → IsMvpolyPolyClosedIffPred

def SchemesCurvesNs818 : Prop := IsMvpolyPolyClosedIffPred → coreArithmeticDef_1748 → IsClosedExistsPred

def SchemesCurvesNs746 : Prop := IsMvpolyPolyClosedIffPred → Corollaries.LogCotangent.IsClosedIffPred → IsClosedIffPred

end AbelianSetting.SchemesCurvesNs232
