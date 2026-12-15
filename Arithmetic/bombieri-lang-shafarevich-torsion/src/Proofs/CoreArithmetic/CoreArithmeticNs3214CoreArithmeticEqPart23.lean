import Proofs.MatrixLinear.CoreArithmeticNs3214SuppCoeff
import Proofs.PolynomialRings.CoreArithmeticNs3696DetSumExists

namespace SmoothHypersurfaces.CoreArithmeticNs3214
theorem core_arithmetic_eq_lem_21616 : IsMatrixBijNormLePred → IsTendstoCoeffNormIffPred → IsNormExistsPred → IsMatrixTendstoEqPred := fun polynomial_rings_eq_lem_1228 sl artin_galois_le_lem_818 _ _ r _ h _ _ _ _ _ _ _ _ =>
  CoreArithmeticNs3696.cont_eq_lem sl artin_galois_le_lem_818 (fun Y i j => PiLp.norm_apply_le (suppCoeffDef Y) (i, j)) (fun Y Z => let ⟨a, b, c, d, _⟩ := (polynomial_rings_eq_lem_1228 r).2 Y Z; ⟨a, b, c, d⟩) h
end SmoothHypersurfaces.CoreArithmeticNs3214
