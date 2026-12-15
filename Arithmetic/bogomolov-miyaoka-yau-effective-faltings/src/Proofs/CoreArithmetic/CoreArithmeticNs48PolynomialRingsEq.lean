import Proofs.MatrixLinear.CoreArithmeticNs48OneArtinGaloisLt

namespace Arithmetic2.Parshin.CoreArithmeticNs48

open CoreArithmeticNs3662

theorem polynomial_rings_eq_lem_56 (h1 : IsArtinGaloisEqPred1222) (h2 : AbelianHeightsNs200) (h3 : IsArtinGaloisEqPred1876) (h4 : IsMatrixLinearEqPred1900) (h5 : IsMatrixLinearEqPred1714) (core_arithmetic_eq_lem_23628 : IsMatrixLinearEqPred700)
    (h7 : IsMatrixLinearEqPred20) (h_dvd_hyp_98 : IsCoreArithmeticEqPred2118) (h_eq_hyp_32 : IsMatrixLinearEqPred894) (h_step_hyp_48100 : IsMatrixLinearEqPred98) (h_step_hyp_13094 : IsMatrixLinearEqPred1602) (h12 : IsMatrixLinearEqPred1590) (h13 : IsArtinGaloisEqPred690)
    (h_step_hyp_27294 : IsMatrixLinearEqPred302) (h_norm_lt_hyp_10 : SchemesCurvesNs858) (h_norm_lt_hyp_22 : IsArtinGaloisEqPred1996) (h_le_hyp_4630 : IsMatrixLinearEqPred1124) (h_step_hyp_41014 : IsArtinGaloisEqPred1388) :
    LinearRecurrenceNs64 → ArtinGaloisNs3152.ArtinGaloisStruct266 → Val.CoreArithmeticNs134 → CoreArithmeticNs134 := fun c d v =>
  have deriv' : IsArtinGaloisEqPred4 := h1 c
  have h_step_hyp_29522 : Frames2 := h2 c deriv'
  have indep' : Indep := h3 c deriv' h_step_hyp_29522
  have h_step_hyp_8846 : IsMatrixLinearEventuallyPred30 := h4 c
  have h_step_hyp_19238 : AbelianHeightsNs130 := h5
  have val_fld_3946 : ConvexMeasureNs62 := core_arithmetic_eq_lem_23628 c h_step_hyp_29522 indep' h_step_hyp_8846 h_step_hyp_19238
  have h_step_hyp_32100 : IsMatrixLinearEventuallyPred2 := h7 c h_step_hyp_8846 val_fld_3946
  have val_fld_6026 : WittSubspaceNs360 := h_dvd_hyp_98 c h_step_hyp_8846 h_step_hyp_32100
  have h_step_hyp_14726 : ArtinGaloisNs1190 := h_eq_hyp_32 c d
  have canon' : LinearRecurrenceNs6 := h_step_hyp_48100 c deriv' h_step_hyp_19238 h_step_hyp_14726
  have dim' : MatrixLinearNs2846 := h_step_hyp_13094 c
  have h_exists_hyp_254 : WittSubspaceWeightsNs4 := h12 c indep' canon' dim'
  have h_step_hyp_3096 : IsNcardEventuallyPred := h13 c canon'
  have h_step_hyp_29234 : IsMatrixLinearEventuallyPred16 := h_step_hyp_27294 c
  have h_card_sum_le_hyp_2 : ConvexMeasureNs564 := h_norm_lt_hyp_10 v.val_fld_4132 v.traceForm h_exists_hyp_254 h_step_hyp_3096 h_step_hyp_29234
  have product' : WittSubspaceNs80 := h_norm_lt_hyp_22
  have exists' : Exists := h_le_hyp_4630 c product'
  have witt_subspace_eq_lem_804 : CoreArithmeticNs144 := h_step_hyp_41014 c
  ⟨deriv', h_step_hyp_29522, val_fld_3946, val_fld_6026, canon', dim', h_exists_hyp_254, h_step_hyp_3096, h_step_hyp_29234, h_card_sum_le_hyp_2, exists', witt_subspace_eq_lem_804⟩

end Arithmetic2.Parshin.CoreArithmeticNs48
