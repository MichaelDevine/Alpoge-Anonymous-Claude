import Proofs.MatrixLinear.HeightDiffDerivSum

namespace Arithmetic2.CoreArithmeticNs3662.Height

open MatrixLinearNs86

theorem polynomial_rings_eq_lem_56 (t1 : IsMatrixLinearEqPred1800) (t2 : IsMatrixLinearEqPred1264) (matrix_linear_le_lem_2088 : IsMatrixLinearEqPred278) (matrix_linear_lt_lem_352 : IsMatrixLinearEqPred448) (h1 : IsMatrixLinearEqPred1334) (h2 : IsMatrixLinearEqPred34)
    (h3 : IsMatrixLinearEqPred942) (h4 : IsPolynomialRingsEqPred492) (h5 : IsMatrixLinearEqPred1414) (core_arithmetic_eq_lem_23628 : IsMatrixLinearEqPred1406) (h7 : IsMatrixLinearEqPred1876) (h_dvd_hyp_98 : MatrixLinearNs1966)
    (h_eq_hyp_32 : IsMatrixLinearEqPred484) (h_step_hyp_48100 : IsArtinGaloisEqPred1182) (h_step_hyp_13094 : IsMatrixLinearEqPred616) (h12 : IsWittSubspaceEqPred1214) (h13 : IsMatrixLinearEqPred1182) (h_step_hyp_27294 : IsMatrixLinearEqPred1970)
    (h_norm_lt_hyp_10 : IsMatrixLinearEqPred1450) (h_norm_lt_hyp_22 : PolynomialRingsNs1430) (c : LinearRecurrenceNs64) (a : DegStruct10) (m : CoreArithmeticNs3288) (f : WittSubspaceWeightsNs4)
    (b : IsLinIndepSubmoduleExistsPred6) (s : IsMatrixLinearExistsPred14) (u : IsMatrixLinearEqPred1982) : Positivity :=
  have co := t1 c
  have ex := core_arithmetic_eq_lem_23628 c a s b co (h1 c m f co (t2 c) (matrix_linear_le_lem_2088 c co (t2 c))) (h3 c m f co (matrix_linear_lt_lem_352 c a m f) (h2 c m)) (h4 a)
  have fl := h_step_hyp_48100 c a b (h5 a) ex (h_dvd_hyp_98 c a b co (h4 a))
  have supp_coeff_eq_lem_2 := h_step_hyp_13094 c a b (h5 a)
  have up := h12 u fl supp_coeff_eq_lem_2
  have sg := h_step_hyp_27294 (h_eq_hyp_32 c b u (h5 a) (h7 c a b co (h4 a))) up (h13 c a b u)
  h_norm_lt_hyp_22 a u up sg (h_norm_lt_hyp_10 a b (h5 a) fl supp_coeff_eq_lem_2 (h13 c a b u) sg)

end Arithmetic2.CoreArithmeticNs3662.Height
