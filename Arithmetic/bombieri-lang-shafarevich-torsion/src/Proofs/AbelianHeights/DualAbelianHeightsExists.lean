import Proofs.ArtinGalois.DualArtinGaloisExistsPart2
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesEqPart4
import Proofs.ArtinGalois.PolynomialRingsNs410ArtinGaloisEq
import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open AlgebraicGeometry NumberField Neron ArtinGaloisNs790 SchemesCurvesNs36 PolynomialRingsNs410 MvPolynomial

def IsAbelianHeightsExistsPred154 {K : Type} [Field K] (A : AbelianVariety K) : Prop := ∃ 𝒩 : SchemesCurvesNs618 A (𝓞 K), IsProper 𝒩.hom

def SchemesCurvesNs220 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (a : K →+* L)
  (A : AbelianVariety K), IsAbelianHeightsExistsPred154 A → ∃ (A' : AbelianVariety L) (ψ : A.SchemesCurvesStruct8 →+* A'.SchemesCurvesStruct8),
    IsCompositum a (algebraMap K _) (algebraMap L _) ψ ∧ IsAbelianHeightsExistsPred154 A'

def SchemesCurvesNs530 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K], (∃ A : AbelianVariety K, A.dim = 0 ∧ IsAbelianHeightsExistsPred154 A) ∧
  ∀ A B : AbelianVariety K, IsAbelianHeightsExistsPred154 A → IsAbelianHeightsExistsPred154 B →
    ∃ C : AbelianVariety K, C.dim = A.dim + B.dim ∧ IsAbelianHeightsExistsPred154 C

def WittSubspacePointsNs : Prop := ∀ (W : WeierstrassCurve.Projective AlgebraicNumbers) [W.IsElliptic] (x : W.Point → Fin 3 → AlgebraicNumbers),
  (∀ P, P.point = ⟦x P⟧) →
    CoreArithmeticNs134 (RingHom.id AlgebraicNumbers) (fun (a : W.Point × W.Point) (j : Fin 2) => x (![a.1, a.2] j)) fun a => x (a.1 - a.2)

def PolynomialRingsNs1008 : Prop := ∀ (W : WeierstrassCurve.Projective AlgebraicNumbers) [W.IsElliptic], Prime W.polynomial ∧
  (∀ p : MvPolynomial (Fin 3) AlgebraicNumbers, (∀ y, W.Equation y → eval y p = 0) → W.polynomial ∣ p) ∧
  (∀ y, y ≠ 0 → W.Equation y → W.Nonsingular y) ∧ Nat.card {P : W.Point // 2 • P = 0} = 4

def MvpolyPolyStruct304 {K : AlgClosureLoc10} (A : SchemesCurvesNs602 K) (c : SchemesCurvesNs6 A.X (Fin 3)) (f : MvPolynomial (Fin 3) K) : Prop :=
  ∀ (R : Type) [CommRing R] (e : K →+* R) (y : Fin 3 → R), (∃ j, IsUnit (y j)) →
    ((∃ P : ArtinGaloisNs1088 A e, c.ArtinGaloisNs1958 P.artinGaloisDef_16 y) ↔ eval₂ e y f = 0)

def ArtinGaloisNs2618 : Prop := WittSubspacePointsNs → PolynomialRingsNs1008 → ∀ (K : AlgClosureLoc10) [NumberField K] (W : WeierstrassCurve.Projective K)
  [W.IsElliptic], ∃ (A : SchemesCurvesNs602 K) (c : SchemesCurvesNs6 A.X (Fin 3)), SchemesCurvesNs36.dim A = 1 ∧ MvpolyPolyStruct304 A c W.polynomial

def AbelianHeightsNs118 : Prop := ∀ (O B : Type) [CommRing O] [CommRing B] [Algebra O B] (W : WeierstrassCurve.Projective O)
  (k : Fin 3) (φ : MvPolynomial (Fin 3) O →ₐ[O] B), IsUnit W.Δ → Function.Surjective φ →
    RingHom.ker φ = Ideal.span {W.polynomial, X k - 1} → Algebra.Smooth O B

def CombinatoricsGraphNs114 : Prop := AbelianHeightsNs118 → ∀ (K : AlgClosureLoc10) [NumberField K] (W : WeierstrassCurve.Projective (𝓞 K)) (A : SchemesCurvesNs602 K)
  (c : SchemesCurvesNs6 A.X (Fin 3)), IsUnit W.Δ → MvpolyPolyStruct304 A c (map (algebraMap (𝓞 K) K) W.polynomial) →
    IsAbelianHeightsExistsPred154 (⟨A.X, A.grp, A.proper, A.integral⟩ : AbelianVariety K)

def ArtinGaloisNs1692 : Prop := SchemesCurvesNs220 → SchemesCurvesNs530 → WittSubspacePointsNs → PolynomialRingsNs1008 → ArtinGaloisNs2618 → AbelianHeightsNs118 →
  CombinatoricsGraphNs114 → IsArtinGaloisExistsPred536

end Arithmetic2.AbelianHeights.Dual
