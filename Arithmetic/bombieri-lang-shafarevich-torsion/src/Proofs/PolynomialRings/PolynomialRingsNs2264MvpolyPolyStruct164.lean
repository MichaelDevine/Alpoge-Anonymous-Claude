import Proofs.WittSubspace.PointBoundsMvpolyPolyInf
import Proofs.PolynomialRings.WittSubspaceNs66MvpolyPoly368
import Proofs.PolynomialRings.PolynomialRingsNs2264PolynomialRingsNs1424

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
open MvPolynomial NumberField AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.WittSubspaceNs66.PolynomialRingsNs1376
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.RelativeForm (ArtinGaloisNs1958 height_2)
open Fintype (card)

def MvpolyPolyStruct164 (G : ℕ → ℕ) : Prop := ∀ (F γ : Type) [Field F] [NumberField F] [Fintype γ] (s g : ℕ)
  (W f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (c : γ → F) (H : ℝ) (K : Type) [Field K] [Algebra F K]
  (T : Fin s → K) (Θ : K) (t : Fin s → F) (ϑ : F), card γ ≤ g → W.Monic → PolynomialRingsNs1488 g W → PolynomialRingsNs1488 g f →
  1 ≤ H → (∀ k, ht (c k) ≤ H) → AlgebraicIndependent F T → mvpolyPolyDef_1352 (algebraMap F K ∘ c) T Θ W = 0 →
  ArtinGaloisNs3096.IsMvpolyPolyPropPred4 (algebraMap F K ∘ c) T Θ W → mvpolyPolyDef_1352 (algebraMap F K ∘ c) T Θ f ≠ 0 →
  mvpolyPolyDef_1352 c t ϑ W = 0 → IsMvpolyPolyExistsPred246 (G g) (G g * H) t ∨ mvpolyPolyDef_1352 c t ϑ f ≠ 0

def IsPolynomialRingsEqPred46 : Prop := PolynomialRingsNs1424 → ∀ a G, WittSubspaceNs1180 a G → PolynomialRingsNs1234 G → IsSumLePred28 G → MvpolyPolyStruct164 G^[3]
end Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
