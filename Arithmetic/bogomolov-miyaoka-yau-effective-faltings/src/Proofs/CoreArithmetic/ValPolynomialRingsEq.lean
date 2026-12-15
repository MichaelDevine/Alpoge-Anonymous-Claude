import Proofs.ArtinGalois.ValMatrixLinearLe

namespace Arithmetic2.Parshin.Val

open CoreArithmeticNs3662

theorem polynomial_rings_eq_lem_56 (h1 : IsArtinGaloisEqPred1060) (h2 : IsArtinGaloisEqPred164) (h3 : IsArtinGaloisEqPred1802) (h4 : IsArtinGaloisEqPred1582) (h5 : IsArtinGaloisEqPred1342) (core_arithmetic_eq_lem_23628 : IsArtinGaloisEqPred2252)
    (h7 : IsArtinGaloisEqPred1150) (h_dvd_hyp_98 : IsMatrixLinearEqPred1848) (h_eq_hyp_32 : IsArtinGaloisEqPred792) (h_step_hyp_48100 : IsArtinGaloisEqPred388) (h_step_hyp_13094 : IsArtinGaloisEqPred1186)
    (h12 : IsWittSubspaceEqPred480) (h13 : IsArtinGaloisEqPred1276) (h_step_hyp_27294 : IsArtinGaloisEqPred1568) (h_norm_lt_hyp_10 : IsCoreArithmeticEqPred642) (h_norm_lt_hyp_22 : IsArtinGaloisEqPred2166)
    (h_le_hyp_4630 : IsArtinGaloisEqPred2064) (h_step_hyp_41014 : IsArtinGaloisEqPred1424) (h_eq_hyp_1574 : IsArtinGaloisEqPred1226) (h_le_hyp_11598 : IsArtinGaloisEqPred2048) (h21 : IsAbelianHeightsEqPred540)
    (h_step_hyp_13280 : IsArtinGaloisEqPred540) (h23 : IsMvpolyPolyFinrankExistsPred) (h_le_hyp_12202 : IsArtinGaloisEqPred124) (h_le_hyp_6742 : IsArtinGaloisEqPred2208) (h_step_hyp_31432 : IsArtinGaloisEqPred1074) (h_eq_hyp_3496 : IsArtinGaloisEqPred876)
    (h_eq_hyp_7938 : IsArtinGaloisEqPred1634) (h_step_hyp_53966 : IsArtinGaloisEqPred1576) (h_le_hyp_10858 : IsArtinGaloisEqPred2010) (h31 : IsArtinGaloisEqPred2112) :
    LinearRecurrenceNs64 → MatrixLinearStruct8 → ArtinGaloisNs3152.ArtinGaloisStruct454 → ArtinGaloisNs3152.ArtinGaloisStruct266 → CoreArithmeticNs134 := fun c p e d =>
  have val_fld_5240 : ArtinGaloisStruct194 := h1
  have val_fld_2976 : ArtinGaloisStruct524 := h2
  have h_step_hyp_32596 : ArtinGaloisStruct530 := h3 e val_fld_2976
  have val_fld_5538 : ArtinGaloisStruct390 := h4 e
  have matrix_linear_ne_of_mvpoly_poly_lem : FinrankSumStruct := h5
  have core_arithmetic_eq_lem_452 : FinrankStruct152 := core_arithmetic_eq_lem_23628 matrix_linear_ne_of_mvpoly_poly_lem
  have coeffNatDegSumDef_16 : NatDegStruct32 := h7 c
  have coreArithmeticDef_992 : WittSubspaceNs1140 := h_dvd_hyp_98 c d
  have val_fld_5476 : IsSumEqPred48 := h_eq_hyp_32 c coreArithmeticDef_992 coeffNatDegSumDef_16
  have primeDef_30 : IsNatDegLePred22 := h_step_hyp_48100 c coreArithmeticDef_992 coeffNatDegSumDef_16
  have val_fld_4132 : IsSumEqZeroPred16 := h_step_hyp_13094 c coreArithmeticDef_992
  have traceForm : MatrixLinearNs50 := h12 c coreArithmeticDef_992 coeffNatDegSumDef_16 val_fld_5476 val_fld_4132
  have h_step_hyp_23292 : IsSumEqZeroPred10 := h13 c coreArithmeticDef_992
  have val_fld_3316 : ArtinGaloisStruct60 := h_step_hyp_27294 c p coreArithmeticDef_992 traceForm h_step_hyp_23292
  have IsMvpolyPolySuppLePred16 : WittSubspaceNs908 := h_norm_lt_hyp_10 coreArithmeticDef_992 primeDef_30
  have val_fld_988 : IsArtinGaloisExistsPred532 := h_norm_lt_hyp_22 val_fld_2976 h_step_hyp_32596 val_fld_5538 coreArithmeticDef_992 primeDef_30
  have below : Below := h_le_hyp_4630 val_fld_2976 core_arithmetic_eq_lem_452 coreArithmeticDef_992 primeDef_30
  have val_fld_4332 : InjNatDegValStruct := h_step_hyp_41014 val_fld_2976
  have val_fld_5906 : IsArtinGaloisIffPred28 := h_eq_hyp_1574 val_fld_2976 core_arithmetic_eq_lem_452 coreArithmeticDef_992 primeDef_30 val_fld_4332
  have convex_measure_mem_of_compact_abs_lem : DerivNatDegStruct := h_le_hyp_11598 val_fld_2976
  have val_fld_32 : AbelianHeightsNs284 := h21 val_fld_2976
  have artin_galois_eq_of_prime_val_lem : NatDegStruct8 := h_step_hyp_13280 convex_measure_mem_of_compact_abs_lem val_fld_32
  have core_arithmetic_prop_of_prime_lem_8 : ArtinGaloisNs2378 := h23 c e val_fld_2976 coreArithmeticDef_992 artin_galois_eq_of_prime_val_lem
  have h_step_hyp_13358 : SumProdStruct20 := h_le_hyp_12202 val_fld_2976
  have h_step_hyp_55650 : IsSumLePred12 := h_le_hyp_6742 val_fld_2976 coreArithmeticDef_992 val_fld_4132 traceForm h_step_hyp_13358
  have parent : InjSumStruct2 := h_step_hyp_31432
  have edge : WittSubspaceNs68 := h_eq_hyp_3496 parent
  have val_fld_1668 : IsSumExistsPred66 := h_eq_hyp_7938 val_fld_4132 traceForm IsMvpolyPolySuppLePred16 h_step_hyp_55650 parent
  have val_fld_940 : IsAbsLePred132 := h_step_hyp_53966 val_fld_4132 traceForm h_step_hyp_55650 edge
  have h_step_hyp_4752 : MatrixDetExpStruct := h_le_hyp_10858
  have val_fld_3736 : ArtinGaloisStruct490 := h31 h_step_hyp_4752
  ⟨val_fld_5240, val_fld_2976, h_step_hyp_32596, matrix_linear_ne_of_mvpoly_poly_lem, val_fld_5538, core_arithmetic_eq_lem_452, coeffNatDegSumDef_16, val_fld_5476, coreArithmeticDef_992, primeDef_30, val_fld_4132, traceForm, val_fld_3316,
    IsMvpolyPolySuppLePred16, val_fld_988, below, val_fld_5906, core_arithmetic_prop_of_prime_lem_8, val_fld_1668, val_fld_940, h_step_hyp_4752, val_fld_3736⟩

end Arithmetic2.Parshin.Val
