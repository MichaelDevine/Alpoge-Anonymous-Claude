import Proofs.WittSubspace.WittSubspaceNs82MvpolyPolyFinrank
import Proofs.PolynomialRings.WittSubspaceNs70PolyPolynomialRingsPoly
import Proofs.CombinatoricsGraph.FNormLe1184
import Proofs.WittSubspace.FFinrankLe244
import Proofs.PolynomialRings.FPolynomialRingsNe
import Proofs.WittSubspace.FIdealNormIdeal
import Proofs.ArtinGalois.FNormLe208

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open MvPolynomial NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.F

theorem polynomial_rings_prop_lem_526 (h_step_hyp_32830 : MvpolyPolyCoeffStruct30) (core_arithmetic_eq_lem_21646 : PolynomialRingsNs1880) (hB : WittSubspaceNs706) (hN : MvpolyPolyFinrankStruct40)
    (hL : MvpolyPolyFinrankStruct20) (hA : MvpolyPolyFinrankStruct46) : IsFinrankLePred54 wittSubspaceDef_410 := by
  intro F _ _ d q r K' hd hq hr G hG hsq B hB0 h_step_hyp_40776 a b hb hab h_eq_hyp_6070
  subst hd
  obtain ⟨R, hR⟩ := h_step_hyp_32830 F q r G B a b hq hr hG hsq hB0 h_step_hyp_40776 hb hab
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, h_step_hyp_48100⟩ := hB F q r G B a b R hq hr hB0 hR h_eq_hyp_6070
  obtain ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := hN F q r G B a b R hq hr hB0 hR h_eq_hyp_6070
  refine ⟨AbcStatement.ht ((a : F) / b), R.sum_eq_lem_32 G, R.val_fld_2662, R.abelianHeightsDef_632, R.val_fld_4300, R.mvpolyPolyDef_34 G,
    logNorm (R.value_2 G) / finrank ℚ F, R.IsCardAbsSumLePred2 G K', le_rfl, ?_⟩
  have hle : (0 : ℝ) ≤ wittSubspaceDef_410 (finrank ℚ F) q r * (discrLogAbsDef_6 F + B) := by
    have : (1 : ℝ) ≤ discrLogAbsDef_6 F := discr_abs_le_lem_18 F
    positivity
  exact {
    rel := core_arithmetic_eq_lem_21646 F q r K' G B a b R hR
    IsMvpolyPolySuppLePred16 := hR.IsMvpolyPolySuppLePred16
    coeff := h1
    matrix_linear_eq_lem_10600 := ⟨R.sumDef_122, R.poly_fld_4, R.poly_fld, rfl, hR.matrix_linear_eq_lem_10600⟩
    ne := ⟨hR.val_fld_1806.1, hR.val_fld_1806.2.1, hR.val_fld_1806.2.2.1, h7, core_arithmetic_eq_lem_23628⟩
    const := ⟨h2, h3, h4, h5⟩
    small := ⟨hle, h_eq_hyp_6070⟩
    point := ⟨h_dvd_hyp_98, h_eq_hyp_32⟩
    norm_a := h_step_hyp_48100
    mean := ⟨n1, polynomial_rings_not_lem_24⟩
    beta := convexMeasureDef_106
    core := polynomial_rings_le_lem_1608
    lead := hL F q r K' G B a b R hq hr hB0 hR h_eq_hyp_6070
    all := hA F q r K' G B a b R hq hr hB0 hR h_eq_hyp_6070 }

theorem core_arithmetic_prop_lem_2368 (h_step_hyp_11990 : InfPlaceIdealNormIdealStruct8) (hPL : InfPlaceFinrankLogStruct8) (hSC : CombinatoricsGraphNs912)
    (hSA : PolynomialRingsNs1438) (val_fld_6544 : MvpolyPolyStruct60) (h_eq_hyp_8192 : MvpolyPolyLogStruct8) (h_step_hyp_53560 : MvpolyPolyDerivStruct46) (hTS : AbelianHeightsNs418)
    (h_step_hyp_32920 : MvpolyPolyStruct32) (h_step_hyp_43338 : FinrankLogAbsStruct2) (h_step_hyp_31214 : PolynomialRingsNs380) (h_step_hyp_47076 : PolynomialRingsNs354)
    (h_step_hyp_29500 : WittSubspaceNs734) (hRE : PolynomialRingsNs1954) (core_arithmetic_eq_lem_21646 : PolynomialRingsNs1880) (hB : WittSubspaceNs706) (hN : PolynomialRingsNs324)
    (hL : WittSubspaceNs906) (hA : PolynomialRingsNs1656) : IsFinrankLePred54 wittSubspaceDef_410 :=
  polynomial_rings_prop_lem_526
    (hRE (h_step_hyp_29500 h_step_hyp_11990 hPL hSC hSA h_eq_hyp_8192 combinatorics_graph_eq_lem_1352) h_step_hyp_53560 hSA val_fld_6544 hTS h_step_hyp_32920 h_step_hyp_43338 h_step_hyp_31214 (ArtinGaloisNs1546 core_arithmetic_eq_lem_14082 finrank_le_lem_244 combinatorics_graph_eq_lem_1352) artin_galois_eq_lem_1140)
    core_arithmetic_eq_lem_21646 hB (hN h_step_hyp_47076 combinatorics_graph_eq_lem_1352) (hL combinatorics_graph_eq_lem_1352) (hA h_step_hyp_47076 combinatorics_graph_eq_lem_1352)

end Arithmetic2.WittSubspaceNs82
