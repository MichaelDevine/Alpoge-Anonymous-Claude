module
public import Proofs.LinearRecurrence.ArtinGaloisNs2296SeparableCoeffNat

@[expose] public section

namespace Corollaries.ArtinGaloisNs2296

theorem core_arithmetic_prop_lem_1230 (h_step_hyp_22856 : IsPolyDerivSeparableExistsPred2)
    (hroots : IsPolyDerivPrimeLePred) (hmid : IsPolyDerivPrimeExistsPred2) (h_step_hyp_9594 : IsAbsLePred12)
    (hbounds : IsCoeffNatDegAbsNeZeroPred) (hsep : IsSeparableCoeffAbsLePred)
    (h_eq_hyp_6426 : IsLinearRecurrenceEqPred120) (h_step_hyp_1382 : IsLinearRecurrenceEqPred106)
    (h_step_hyp_6094 : IsPrimeAbsProdLePred) (htail : IsLinearRecurrenceEqPred)
    (htop : IsLinearRecurrenceEqPred40) : IsLinearRecurrenceEqPred74 :=
  htop (h_step_hyp_1382 h_step_hyp_22856 hroots) h_step_hyp_6094 (htail h_step_hyp_22856 hmid h_step_hyp_9594 (h_eq_hyp_6426 hbounds hsep))

theorem core_arithmetic_prop_lem_1180 (h_step_hyp_22856 : IsPolyDerivSeparableExistsPred2)
    (hroots : IsPolyDerivPrimeLePred) (polynomial_rings_le_of_mvpoly_poly_lem_152 : IsLinearRecurrenceEqPred92) :
    IsPrimeSeparableCoeffExistsPred2 :=
  polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_22856 hroots

theorem core_arithmetic_prop_lem_3236 (h_step_hyp_61588 : IsLinearRecurrenceEqPred74)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : IsPrimeSeparableCoeffExistsPred2) (val_fld_2332 : IsLinearRecurrenceEqPred94) :
    IsLinearRecurrenceEqPred30 :=
  val_fld_2332 h_step_hyp_61588 polynomial_rings_le_of_mvpoly_poly_lem_152

theorem core_arithmetic_prop_lem_2906 (h_step_hyp_61588 : IsLinearRecurrenceEqPred74)
    (zmodDef_48 : IsPolyEqPred2) (hsq : IsLinearRecurrenceEqPred76) :
    IsLinearRecurrenceEqPred12 :=
  hsq h_step_hyp_61588 zmodDef_48

theorem core_arithmetic_prop_lem_3944 (hsq : IsLinearRecurrenceEqPred12)
    (matrix_linear_le_lem_796 : IsLinearRecurrenceEqPred166) : IsLinearRecurrenceEqPred176 :=
  matrix_linear_le_lem_796 hsq

end Corollaries.ArtinGaloisNs2296
