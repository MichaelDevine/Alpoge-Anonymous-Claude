import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

theorem polynomial_rings_eq_lem_56 (h1 : PolynomialRingsBoundsNs4) (h2 : IsArtinGaloisEqPred422) (h3 : IsArtinGaloisEqPred2170) (h4 : IsCoreArithmeticEqPred48) (h5 : IsPolynomialRingsEqPred1366) (core_arithmetic_eq_lem_23628 : CoreArithmeticNs1992)
    (h7 : IsArtinGaloisEqPred1680) (h_dvd_hyp_98 : IsArtinGaloisEqPred1696) (h_eq_hyp_32 : IsArtinGaloisEqPred1250) (h_step_hyp_48100 : IsArtinGaloisEqPred1076) (h_step_hyp_13094 : IsArtinGaloisEqPred736) (h12 : IsArtinGaloisEqPred1102)
    (h13 : IsArtinGaloisEqPred1818) (h_step_hyp_27294 : IsArtinGaloisEqPred2114) (h_norm_lt_hyp_10 : IsArtinGaloisEqPred260) (h_norm_lt_hyp_22 : IsArtinGaloisEqPred1414) (h_le_hyp_4630 : IsArtinGaloisEqPred1478) (h_step_hyp_41014 : IsArtinGaloisEqPred356)
    (h_eq_hyp_1574 : IsArtinGaloisEqPred584) (h_le_hyp_11598 : IsArtinGaloisEqPred372) (h21 : IsArtinGaloisEqPred1908) (h_step_hyp_13280 : IsArtinGaloisEqPred1756) (h23 : IsArtinGaloisEqPred268) (h_le_hyp_12202 : IsMatrixLinearEqPred1930)
    (h_le_hyp_6742 : IsArtinGaloisEqPred832) (h_step_hyp_31432 : IsArtinGaloisEqPred1316) (h_eq_hyp_3496 : IsArtinGaloisEqPred434) (h_eq_hyp_7938 : IsArtinGaloisEqPred1396) (h_step_hyp_53966 : IsArtinGaloisEqPred1780) (h_le_hyp_10858 : IsArtinGaloisEqPred1006)
    (h31 : PolynomialRingsNs2064) (h32 : IsArtinGaloisEqPred1966) (h_step_hyp_36580 : IsArtinGaloisEqPred560) (complex_analytic_lt_lem_12 : IsArtinGaloisEqPred512) (h_step_hyp_20874 : IsArtinGaloisEqPred1430) (h_eq_hyp_8478 : IsArtinGaloisEqPred2080)
    (h_dvd_hyp_30 : IsArtinGaloisEqPred318) (G : Ground) (K : CoreArithmeticNs2030) (W : IsContMatrixAbsExistsPred2) :
    CoreArithmeticNs3288 ∧ IsMatrixLinearExistsPred354 ∧ (IsMvpolyPolyAbsNeZeroPred → IsMatrixLinearExistsPred186 → IsMatrixLinearExistsPred14) :=
  have polynomial_rings_eq_lem_2330 := h1 G K W
  have ac := h5 G K (h2 G K) (h4 G K polynomial_rings_eq_lem_2330 (h3 G K W))
  have polynomial_rings_eq_lem := h7 G K polynomial_rings_eq_lem_2330
  have ins := h_norm_lt_hyp_22 (h_dvd_hyp_98 G K (core_arithmetic_eq_lem_23628 G.polynomial_rings_mem_of_has_deriv_deriv_lem) polynomial_rings_eq_lem) h12 complex_analytic_lt_lem_12 (h13 G K polynomial_rings_eq_lem (h_step_hyp_13094 G K (h_step_hyp_48100 G K))) (h_step_hyp_27294 G K (h_eq_hyp_32 G K polynomial_rings_eq_lem))
    (h_norm_lt_hyp_10 G K)
  have re := h_le_hyp_4630 K.skel
  have st := h_step_hyp_41014 G K
  have ta := h_eq_hyp_1574 G K W
  have IsConvexMeasureLePred102 := h_le_hyp_12202 G K (h_step_hyp_13280 G K ta (h21 G K W st (h_le_hyp_11598 G K ta))) (h23 K.skel) (h_eq_hyp_8478 G K st (h_step_hyp_20874 G K))
  have ha := h_le_hyp_6742 G K
  have IsMatrixSumEqPred2 := h_step_hyp_31432 G K ac polynomial_rings_eq_lem ha
  have core_arithmetic_eq_lem_15176 := h_eq_hyp_3496 ins ha IsMatrixSumEqPred2
  ⟨⟨K.skel, K.gaussSum, K.vertex, K.coord, K.factor, K.split, K.inside, K.middle, K.val_fld_226, K.degree, K.fill,
    K.move, ac, K.val_fld_974, W.combinatorics_graph_eq_lem_462, W.chains⟩, h_step_hyp_36580 G K W (h32 G K polynomial_rings_eq_lem ins re IsConvexMeasureLePred102),
    fun c n => h31 K n re core_arithmetic_eq_lem_15176 (h_step_hyp_53966 K c IsConvexMeasureLePred102 IsMatrixSumEqPred2) (h_le_hyp_10858 K c re IsConvexMeasureLePred102 IsMatrixSumEqPred2 core_arithmetic_eq_lem_15176 (h_eq_hyp_7938 K.skel) (h_dvd_hyp_30 K.skel))⟩

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
