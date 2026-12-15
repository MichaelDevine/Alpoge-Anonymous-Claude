import Proofs.MatrixLinear.PointBoundsFinrankStruct68

namespace Arithmetic2.CoreArithmeticNs3662.PointBounds

theorem polynomial_rings_eq_lem_56 (h1 : IsMatrixLinearEqPred1654) (h2 : IsMatrixLinearEqPred1166) (h3 : IsMatrixLinearEqPred468) (h4 : IsPolynomialRingsEqPred1158) (h5 : IsMatrixLinearEqPred1892) (core_arithmetic_eq_lem_23628 : IsConvexMeasureEqPred90)
    (h7 : IsMatrixLinearEqPred892) (h_dvd_hyp_98 : IsMatrixLinearEqPred1148) (h_eq_hyp_32 : IsMatrixLinearEqPred1424) (k : ArtinGaloisNs206) (b : ConvexMeasureNs48) :
    FinrankStruct68 ∧ IsFinrankExistsPred168 ∧ IsFinrankExistsPred14 ∧ IsArtinGaloisIffPred38 :=
  have v := h3 k
  have f := h4 k v
  ⟨h1 k, h7 k b (h1 k) (h2 k) v f (h5 k f), h_dvd_hyp_98 k f (core_arithmetic_eq_lem_23628 k v f), h_eq_hyp_32 k v f⟩

end Arithmetic2.CoreArithmeticNs3662.PointBounds
