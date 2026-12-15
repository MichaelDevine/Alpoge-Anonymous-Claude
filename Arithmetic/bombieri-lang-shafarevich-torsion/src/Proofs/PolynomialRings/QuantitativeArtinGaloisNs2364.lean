import Proofs.AbelianHeights.SmoothHypersurfacesSmoothForm

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces.Quantitative

def ArtinGaloisNs2364 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CharZero A]
  [Algebra.FiniteType ℤ A], ∃ T : Finset (MvPolynomial (Fin n) A), ∀ F : MvPolynomial (Fin n) A, F.IsHomogeneous d →
    IsSmoothForm F → ∃ F₀ ∈ T, ∃ g : GL (Fin n) A, F = subst g.val F₀

end SmoothHypersurfaces.Quantitative
