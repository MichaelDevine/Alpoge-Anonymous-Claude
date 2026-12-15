import Proofs.PolynomialRings.SmoothHypersurfacesSuppAbsLe
import Proofs.CoreArithmetic.ArtinGaloisNs94PolynomialRingsMem

open scoped ComplexOrder

namespace SmoothHypersurfaces

theorem matrix_det_eq_lem_170 : IsLinIndepMatrixDetLePred := fun _ _ _ _ x => ⟨(Complex.nonneg_iff.1 (Matrix.posSemidef_gram ℂ x).det_nonneg).1,
  fun h => (Complex.pos_iff.1 (Matrix.posDef_gram_iff_linearIndependent.2 h).det_pos).1,
  fun g => (congrArg Complex.re (ArtinGaloisNs94.polynomial_rings_mem_lem_2 x g)).trans (Complex.re_ofReal_mul _ _), fun _ h => (Complex.re_le_norm _).trans (ArtinGaloisNs94.bound x h)⟩

end SmoothHypersurfaces
