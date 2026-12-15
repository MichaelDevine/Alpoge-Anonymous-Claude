import Proofs.ArtinGalois.InterCoreArithmeticNs150

namespace Arithmetic2.Parshin.Inter

theorem polynomial_rings_eq_lem_56
    (artin_galois_eq_lem_9228 : IsAnalyticDerivSumEqPred) (artin_galois_eq_lem_8682 : IsArtinGaloisEqPred1318) (artin_galois_eq_lem_2036 : IsArtinGaloisEqPred186) (artin_galois_eq_lem_10016 : IsArtinGaloisEqPred1036) (artin_galois_eq_lem_1902 : IsCoreArithmeticEqPred956)
    (artin_galois_eq_lem_6270 : IsArtinGaloisEqPred822) (artin_galois_eq_lem_5670 : IsArtinGaloisEqPred376) (artin_galois_eq_lem_6606 : IsArtinGaloisEqPred504) (artin_galois_eq_lem_8184 : IsArtinGaloisEqPred566) (mvpoly_poly_eq_lem_882 : IsArtinGaloisEqPred716)
    (artin_galois_eq_lem_10250 : IsIdealEqPred8) (artin_galois_eq_lem_5966 : IsArtinGaloisEqPred840) (supp_eq_zero_lem_18 : IsArtinGaloisEqPred1876) (artin_galois_eq_lem_478 : IsArtinGaloisEqPred76) (artin_galois_eq_lem_10262 : IsArtinGaloisEqPred2142)
    (core_arithmetic_eq_lem_21932 : IsArtinGaloisEqPred1482) (artin_galois_eq_lem_8686 : IsArtinGaloisEqPred1388) (artin_galois_eq_lem_2726 : IsArtinGaloisEqPred354) (artin_galois_eq_lem_7162 : IsArtinGaloisEqPred1622) (artin_galois_eq_lem_1784 : IsArtinGaloisEqPred2148)
    (artin_galois_eq_lem_1412 : IsArtinGaloisEqPred712) (artin_galois_eq_lem_9152 : IsArtinGaloisEqPred100) (artin_galois_eq_lem_980 : IsArtinGaloisEqPred102) (artin_galois_eq_lem_10394 : IsArtinGaloisEqPred370) :
    ArtinGaloisNs206 → MatrixLinearStruct228 → IsArtinGaloisExistsPred288 := by
  intro k l
  have matrix_linear_le_lem_2438 : ConvexMeasureNs1988 := artin_galois_eq_lem_9228 k
  have h_step_hyp_22838 : IsArtinGaloisLePred178 := artin_galois_eq_lem_8682 k l matrix_linear_le_lem_2438
  have h_step_hyp_1766 : IsArtinGaloisExistsPred168 := artin_galois_eq_lem_2036 k l h_step_hyp_22838
  have h_step_hyp_35188 : IsArtinGaloisExistsPred478 := artin_galois_eq_lem_10016 k l matrix_linear_le_lem_2438 h_step_hyp_22838 h_step_hyp_1766
  have val_fld_4194 : ArtinGaloisNs34 := artin_galois_eq_lem_1902 k l h_step_hyp_22838 h_step_hyp_1766 h_step_hyp_35188
  have h_step_hyp_32740 : LinearRecurrenceSymbolsNs := artin_galois_eq_lem_6270 k
  have h_step_hyp_16878 : ArtinGaloisNs1706 := artin_galois_eq_lem_5670 k l h_step_hyp_32740
  have h_step_hyp_4198 : ArtinGaloisNs2584 := artin_galois_eq_lem_6606 k l matrix_linear_le_lem_2438 h_step_hyp_22838 h_step_hyp_1766 h_step_hyp_16878
  have h_abs_le_hyp_180 : Quantitative := artin_galois_eq_lem_8184 k matrix_linear_le_lem_2438 val_fld_4194 h_step_hyp_4198
  have h_eq_hyp_9284 : WittSubspaceNs224 := mvpoly_poly_eq_lem_882
  have h_eq_hyp_4142 : General := artin_galois_eq_lem_10250 k l matrix_linear_le_lem_2438 h_step_hyp_22838
  have h_step_hyp_15110 : CombinatoricsGraphNs10 := artin_galois_eq_lem_5966 k matrix_linear_le_lem_2438 h_eq_hyp_9284 h_eq_hyp_4142
  have h_step_hyp_32934 : Indep := supp_eq_zero_lem_18 k matrix_linear_le_lem_2438 h_step_hyp_35188 val_fld_4194 h_abs_le_hyp_180 h_eq_hyp_9284 h_eq_hyp_4142
  have h_step_hyp_2228 : IsSumLePred50 := artin_galois_eq_lem_478 k matrix_linear_le_lem_2438 h_step_hyp_35188 val_fld_4194
  have h_step_hyp_8212 : CoreArithmeticNs56 := artin_galois_eq_lem_10262 k matrix_linear_le_lem_2438 h_step_hyp_35188 val_fld_4194 h_eq_hyp_4142 h_step_hyp_15110 h_step_hyp_32934 h_step_hyp_2228
  have h_step_hyp_26030 : ArtinGaloisStruct468 := core_arithmetic_eq_lem_21932
  have h_step_hyp_31278 : CoreArithmeticNs144 := artin_galois_eq_lem_8686 k matrix_linear_le_lem_2438 h_step_hyp_26030
  have h_step_hyp_2216 : CoreArithmeticNs202 := artin_galois_eq_lem_2726 k
  have h_step_hyp_37656 : WittSubspaceNs2 := artin_galois_eq_lem_7162 matrix_linear_le_lem_2438 h_eq_hyp_9284 h_eq_hyp_4142 h_step_hyp_32934 h_step_hyp_31278 h_step_hyp_2216
  have h_step_hyp_18188 : IsSuppProdExistsPred := artin_galois_eq_lem_1784
  have h_step_hyp_52466 : IsArtinGaloisEqPred1378 := artin_galois_eq_lem_1412 h_eq_hyp_9284 h_eq_hyp_4142 h_step_hyp_32934 h_step_hyp_2216
  have h_step_hyp_1682 : IsFinrankNeZeroPred14 := artin_galois_eq_lem_9152 k l matrix_linear_le_lem_2438 h_eq_hyp_9284 h_eq_hyp_4142
  have h_step_hyp_55472 : IsArtinGaloisNeZeroPred10 := artin_galois_eq_lem_980 k l matrix_linear_le_lem_2438 h_abs_le_hyp_180 h_eq_hyp_9284 h_eq_hyp_4142 h_step_hyp_26030 h_step_hyp_31278 h_step_hyp_2216 h_step_hyp_18188 h_step_hyp_52466 h_step_hyp_1682
  have h_step_hyp_44120 : CoreArithmeticNs3040 := artin_galois_eq_lem_10394 k matrix_linear_le_lem_2438 val_fld_4194 h_eq_hyp_9284 h_eq_hyp_4142 h_step_hyp_8212 h_step_hyp_2216 h_step_hyp_52466 h_step_hyp_1682 h_step_hyp_55472
  intro L Ω K _ _ _ _ _ t x ht hx
  choose r hr using h_step_hyp_37656 L Ω K t x ht hx
  refine ⟨Finsupp.linearCombination ℚ fun T' => Finsupp.linearCombination ℚ (r T'), h_step_hyp_44120 L Ω K t x ht hx _ ?_⟩
  intro T' T
  simpa using hr T' T

end Arithmetic2.Parshin.Inter
