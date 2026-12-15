import Proofs.AbelianHeights.EffectiveFormMvpolyPolyPrime
import Proofs.ArtinGalois.EffectiveFormDerivCoeffAbs

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces.EffectiveForm

def PolynomialRingsNs34 : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : MvPolynomial (Fin n) L)
  (g : GL (Fin n) L), 3 ≤ d → F.IsHomogeneous d → ArtinGaloisNs3078 O F → ArtinGaloisNs3078 O (subst g.val F) →
    ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O

structure MatrixLinearStruct112 : Prop where
  PolynomialRingsNs1990 : IsMvpolyPolyEqPred100 → PolynomialRingsNs34
  MatrixLinearNs1474 : IsComputableEqPred14 → IsMvpolyPolyEqPred100 → PolynomialRingsNs34 → LogHeightFinrankExpStruct → IsMvpolyPolyPrimeSpectrumExistsPred → IsMvpolyPolyPrimeSpectrumExistsPred2
  AbelianHeightsNs94 : IsMvpolyPolyEqPred100 → PrimeSpectrumIdealValStruct2 → IsMvpolyPolyCoeffLePred22 → WittSubspaceLawsNs8 → WittSubspaceNs344 → PolynomialRingsStruct232

end SmoothHypersurfaces.EffectiveForm
