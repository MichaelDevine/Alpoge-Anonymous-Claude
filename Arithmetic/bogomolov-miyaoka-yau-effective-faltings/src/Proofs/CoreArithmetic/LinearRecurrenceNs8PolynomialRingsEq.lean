import Proofs.ArtinGalois.LinearRecurrenceNs8MatrixPred2

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

open CoreArithmeticNs3662

theorem polynomial_rings_eq_lem_56 (h1 : IsArtinGaloisEqPred684) (h2 : IsArtinGaloisEqPred240) (h3 : IsArtinGaloisEqPred274) (h4 : IsPolynomialRingsEqPred952) (h5 : IsArtinGaloisEqPred1930) (core_arithmetic_eq_lem_23628 : IsArtinGaloisEqPred1152)
    (h7 : IsArtinGaloisEqPred914) (h_dvd_hyp_98 : IsArtinGaloisEqPred1118) (h_eq_hyp_32 : IsArtinGaloisEqPred1502) (h_step_hyp_48100 : IsArtinGaloisEqPred1390) (h_step_hyp_13094 : IsArtinGaloisEqPred2218) (h12 : IsArtinGaloisEqPred2224)
    (h13 : IsPolynomialRingsEqPred1532) (h_step_hyp_27294 : IsCoreArithmeticEqPred2288) (h_norm_lt_hyp_10 : IsArtinGaloisEqPred292) (h_norm_lt_hyp_22 : IsArtinGaloisEqPred2128) (h_le_hyp_4630 : IsArtinGaloisEqPred154) (h_step_hyp_41014 : IsArtinGaloisEqPred1024)
    (h_eq_hyp_1574 : IsWittSubspaceEqPred344) (h_le_hyp_11598 : IsArtinGaloisEqPred850) (h21 : IsCoreArithmeticEqPred906) (h_step_hyp_13280 : IsArtinGaloisEqPred964) (h23 : PolynomialRingsNs836) :
    DegStruct10 → ArtinGaloisNs3152.ArtinGaloisStruct454 → Val.CoreArithmeticNs134 → WittSubspaceNs2.WittSubspaceNs188 → ArtinGaloisNs214.Dual → CoreArithmeticNs134 := fun a e v p d =>
  have norm_exists_of_finrank_submodule_lem : ConvexMeasureNs1754 := h1
  have h_step_hyp_24952 : IsFinrankCoeffValExistsPred := h2 norm_exists_of_finrank_submodule_lem
  have h_step_hyp_43636 : IsSumIffPred10 := h3 norm_exists_of_finrank_submodule_lem
  have h_eq_hyp_4174 : Span := h4 norm_exists_of_finrank_submodule_lem
  have h_step_hyp_38914 : ArtinGaloisStruct668 := h5
  have h_step_hyp_8050 : ArtinGaloisStruct424 := core_arithmetic_eq_lem_23628
  have h_step_hyp_11060 : ArtinGaloisStruct62 := h7 h_step_hyp_8050
  have h_step_hyp_986 : LogStruct36 := h_dvd_hyp_98 h_step_hyp_8050 h_step_hyp_11060
  have h_step_hyp_31740 : MatrixStruct60 := h_eq_hyp_32 h_step_hyp_38914 h_step_hyp_11060
  have h_step_hyp_26614 : ArtinGaloisStruct236 := h_step_hyp_48100 e v.matrix_linear_eq_lem_10600 v.poly
  have h_step_hyp_45470 : ArtinGaloisStruct342 := h_step_hyp_13094
  have h_step_hyp_11330 : Integral := h12 h_step_hyp_26614 h_step_hyp_45470
  have bound' : ConvexMeasureNs48 := h13
  have compare' : CoreArithmeticNs152 := h_step_hyp_27294 h_step_hyp_8050 h_step_hyp_11330 bound'
  have h_step_hyp_44562 : Algebraic2 := h_norm_lt_hyp_10
  have h_step_hyp_41386 : Heights := h_norm_lt_hyp_22 p h_step_hyp_8050 compare'
  have h_step_hyp_25298 : IsArtinGaloisEventuallyPred18 := h_le_hyp_4630 p h_step_hyp_44562 h_step_hyp_41386
  have h_step_hyp_37206 : IsMatrixLinearExistsPred210 := h_step_hyp_41014 a h_step_hyp_8050
  have sections' : IsWeightedHomogPrimeTotDegExistsPred := h_eq_hyp_1574 a d h_step_hyp_8050 h_step_hyp_37206
  have h_step_hyp_23236 : IsFinrankLogSuppEventuallyPred := h_le_hyp_11598 p
  have fin_place_log_height_disjoint_finite_lem : HeightTransfer := h21 a h_step_hyp_41386 h_step_hyp_37206 sections' h_step_hyp_23236
  have h_step_hyp_22754 : IsPolyFinrankLogExistsPred := h_step_hyp_13280 p
  have h_step_hyp_8824 : IsMvpolyPolyLogHeightExistsPred := h23 p h_step_hyp_8050 h_step_hyp_25298 h_step_hyp_22754
  ⟨norm_exists_of_finrank_submodule_lem, h_step_hyp_24952, h_step_hyp_43636, h_eq_hyp_4174, h_step_hyp_38914, h_step_hyp_11060, h_step_hyp_986, h_step_hyp_31740, h_step_hyp_25298, h_step_hyp_37206, h_step_hyp_23236, fin_place_log_height_disjoint_finite_lem, h_step_hyp_8824⟩

end Arithmetic2.Parshin.LinearRecurrenceNs8
