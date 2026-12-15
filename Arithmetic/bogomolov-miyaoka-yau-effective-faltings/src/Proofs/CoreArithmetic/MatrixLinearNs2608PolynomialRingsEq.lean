import Proofs.MatrixLinear.CoreArithmeticNs3662CoreArithmeticNs3992

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608

theorem polynomial_rings_eq_lem_56 (h1 : IsMatrixLinearEqPred378) (h2 : IsMatrixLinearEqPred584) (h3 : IsMatrixLinearEqPred756) (h4 : IsMatrixLinearEqPred446) (h5 : IsMatrixLinearEqPred1418) (core_arithmetic_eq_lem_23628 : IsArtinGaloisEqPred478)
    (h7 : IsMatrixLinearEqPred922) (h_dvd_hyp_98 : IsMatrixLinearEqPred1782) (h_eq_hyp_32 : IsMatrixLinearEqPred1082) (h_step_hyp_48100 : IsMatrixLinearEqPred1590) (h_step_hyp_13094 : IsMatrixLinearEqPred222) (h12 : IsMatrixLinearEqPred88)
    (h13 : AbelianHeightsNs386) (h_step_hyp_27294 : IsMatrixLinearEqPred1798) (h_norm_lt_hyp_10 : IsMatrixLinearEqPred346) (h_norm_lt_hyp_22 : IsMatrixLinearEqPred144) (h_le_hyp_4630 : IsMatrixLinearEqPred68) (h_step_hyp_41014 : IsArtinGaloisEqPred652)
    (h_eq_hyp_1574 : IsMatrixLinearEqPred1902) (h_le_hyp_11598 : IsMatrixLinearEqPred46) (h21 : IsMatrixLinearEqPred554) (G : Ground) (K : CoreArithmeticNs2030) :
    IsContMatrixAbsExistsPred2 ∧ (IsMatrixLinearExistsPred186 → IsLinIndepSubmoduleExistsPred6) :=
  have ev := h1 G.polynomial_rings_mem_of_has_deriv_deriv_lem
  have convexMeasureDef_662 := h2 G.polynomial_rings_mem_of_has_deriv_deriv_lem K.skel ev
  have rr := h3 G.polynomial_rings_mem_of_has_deriv_deriv_lem K.skel convexMeasureDef_662
  have re := h4 G K
  have matrixLinearDef_1292 := h7 G K
  have cn := h_dvd_hyp_98 G K matrixLinearDef_1292
  have polynomial_rings_eq_lem_4466 := h_step_hyp_48100 G K re cn (h_eq_hyp_32 G K matrixLinearDef_1292) rr
  have mv := h12 G.polynomial_rings_mem_of_has_deriv_deriv_lem
  ⟨⟨polynomial_rings_eq_lem_4466.1, rr, polynomial_rings_eq_lem_4466.2, h_step_hyp_13094 G K matrixLinearDef_1292 cn, ev, convexMeasureDef_662, re, core_arithmetic_eq_lem_23628 G K convexMeasureDef_662 re (h5 G K), matrixLinearDef_1292, cn, mv⟩, fun N =>
    have nu := h_le_hyp_4630 G K N cn
    have hb := h_eq_hyp_1574 G mv (h13 G.val_fld_1726) nu h_step_hyp_41014
    h21 G mv (h13 G.val_fld_1726) (h_norm_lt_hyp_22 G K N cn (h_step_hyp_27294 G.polynomial_rings_mem_of_has_deriv_deriv_lem) (h_norm_lt_hyp_10 G K.gaussSum)) nu h_step_hyp_41014 hb (h_le_hyp_11598 G mv nu hb)⟩

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs2608
