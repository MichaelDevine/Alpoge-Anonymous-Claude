import Proofs.ArtinGalois.PolynomialRingsNsArtinGaloisStruct462

namespace ArtinGaloisNs3042
open PolynomialRingsNs

def Full : Prop := ∀ (N d : ℕ) (f : PolynomialRingsNs582 N d), 2 ≤ d → ∀ x : Fin (N + 1) → ArtinGaloisStruct462, x ≠ 0 →
  ∀ W : Set (MvPolynomial (Fin (N + 1)) ArtinGaloisStruct462), IsMvpolyPolyMvpolyExistsPred10 W → IsAbsExistsPred122 (f.IsMvpolyPolyAbsEqZeroPred8 x W)

end ArtinGaloisNs3042
