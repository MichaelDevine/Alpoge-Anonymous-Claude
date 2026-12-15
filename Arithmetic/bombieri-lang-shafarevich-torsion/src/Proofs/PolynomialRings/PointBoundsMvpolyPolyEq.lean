import Proofs.PolynomialRings.PolynomialRingsNs2264MvpolyPolyPred16
import Proofs.PolynomialRings.PolynomialRingsNs2264PolynomialRingsStruct142

namespace Arithmetic2.PointBounds
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66

def IsMvpolyPolyEqPred70 : Prop := MatrixLinearNs768.PolynomialRingsNs14.IsMvpolyPolyExistsPred24 → ∀ a G G', CoreArithmeticNs24 a G G' → IsSumLePred28 G →
  PolynomialRingsNs1758 a G → AbelianHeightsNs20 a G → PolynomialRingsNs1234 G → IsMvpolyPolyCoeffExistsPred44 a G → MvpolyPolyStruct408 a G'

end Arithmetic2.PointBounds

noncomputable section
namespace Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
open MvPolynomial NumberField AbcStatement Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.WittSubspaceNs66.PolynomialRingsNs1376
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)
open Arithmetic2.RelativeForm (ArtinGaloisNs1958 height_2)
open Fintype (card)

def PolynomialRingsNs1652 (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F K γ : Type) [Field F] [NumberField F] [Fintype γ] [Field K]
  [Algebra F K] (s g : ℕ) (c : γ → F) (T : Fin s → K) (Θ : K) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (H : ℝ),
  s ≤ a → card γ ≤ g → W.Monic → PolynomialRingsNs1488 g W → 1 ≤ H → (∀ k, ht (c k) ≤ H) → AlgebraicIndependent F T →
  mvpolyPolyDef_1352 (algebraMap F K ∘ c) T Θ W = 0 → ArtinGaloisNs3096.IsMvpolyPolyPropPred4 (algebraMap F K ∘ c) T Θ W →
    ∃ (δ : Type) (_ : Fintype δ) (d : δ → F) (W₁ : Polynomial (MvPolynomial ((γ ⊕ δ) ⊕ Fin s) ℤ)),
      W₁.Monic ∧ card δ ≤ G g ∧ PolynomialRingsNs1488 (G g) W₁ ∧ (∀ k, ht (d k) ≤ G^[3] g * H) ∧
      mvpolyPolyDef_1352 (algebraMap F K ∘ Sum.elim c d) T Θ W₁ = 0 ∧
      ArtinGaloisNs3096.IsMvpolyPolyPropPred4 (algebraMap F K ∘ Sum.elim c d) T Θ W₁ ∧ IsMvpolyPolyPropPred16 (Sum.elim c d) T Θ W₁

def IsPolynomialRingsEqPred1308 : Prop := ∀ a G, WittSubspaceNs1180 a G → IsSumLePred28 G → IsMvpolyPolyCoeffExistsPred44 a G → PolynomialRingsNs1652 a G

def IsPolynomialRingsEqPred512 : Prop := PolynomialRingsNs1424 → PolynomialRingsNs1634 → (∀ G, IsSumLePred28 G → PolynomialRingsNs2076 G) →
  IsMvpolyPolyEqZeroPred42 → PolynomialRingsStruct142 → PolynomialRingsNs374 → IsPolynomialRingsEqPred1308 → IsPolynomialRingsEqPred46 → IsPolynomialRingsEqPred1052 →
  Arithmetic2.PointBounds.IsMvpolyPolyEqPred70

end Arithmetic2.Variants.PointBounds.PolynomialRingsNs2264
