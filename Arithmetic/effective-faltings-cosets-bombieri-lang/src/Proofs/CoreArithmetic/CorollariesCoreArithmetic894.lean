module
public import Proofs.PolynomialRings.CorollariesMvpolyPolyMvpolyPart2

@[expose] public section

namespace Corollaries

theorem core_arithmetic_prop_lem_894 (mvpoly_poly_tot_deg_le_lem_206 : IsMvpolyPolyTendstoEqPred)
    (h_step_hyp_60122 : IsMvpolyPolyPrimeMemPred2) (hper : IsCardAbsIffPred6) (h_step_hyp_6094 : IsLinearRecurrenceEqPred86)
    (h_step_hyp_22856 : PolyDerivSeparableStruct2) (hroots : IsPolyDerivPrimeLePred) (hmid : IsPolynomialRingsEqPred294)
    (h_step_hyp_9594 : IsAbsLePred12) (h_eq_hyp_6426 : IsLinearRecurrenceEqPred58) (htail : IsLinearRecurrenceEqPred114)
    (h_step_hyp_17144 : IsLinearRecurrenceLePred14) (htop : IsLinearRecurrenceEqPred64) :
    IsLinearRecurrenceEqPred186 := fun h_integral_hyp_2 =>
  htop (h_step_hyp_6094 mvpoly_poly_tot_deg_le_lem_206 h_step_hyp_60122 hper) h_step_hyp_17144 (htail h_step_hyp_22856 (hmid hroots) h_step_hyp_9594 (h_eq_hyp_6426 h_integral_hyp_2))

theorem core_arithmetic_prop_lem_2948 (h_step_hyp_22856 : PolyDerivSeparableStruct2)
    (hroots : IsPolyDerivPrimeLePred) (hpos : IsLinearRecurrenceEqPred178) :
    IsPrimeSeparableIffPred4 :=
  hpos h_step_hyp_22856 hroots

theorem core_arithmetic_prop_lem_1398 (h_step_hyp_61588 : IsLinearRecurrenceEqPred186)
    (hpos : IsPrimeSeparableIffPred4) (hinf : IsLinearRecurrenceEqPred202) :
    IsLinearRecurrenceEqPred52 := fun h_integral_hyp_2 =>
  hinf (h_step_hyp_61588 h_integral_hyp_2) hpos

theorem core_arithmetic_prop_lem_3676 (h_step_hyp_61588 : IsLinearRecurrenceEqPred186)
    (zmodDef_48 : IsPolyEqPred2) (hsq : IsLinearRecurrenceEqPred220) :
    IsPolynomialRingsEqPred1162 := fun h_integral_hyp_2 =>
  hsq (h_step_hyp_61588 h_integral_hyp_2) zmodDef_48

theorem core_arithmetic_prop_lem_2754 (mvpoly_poly_tot_deg_le_lem_206 : IsMvpolyPolyTendstoEqPred)
    (h_step_hyp_60122 : IsMvpolyPolyPrimeMemPred2) (hper : IsCardAbsIffPred6) (h_step_hyp_6094 : IsLinearRecurrenceEqPred86)
    (h_step_hyp_22856 : PolyDerivSeparableStruct2) (hroots : IsPolyDerivPrimeLePred) (hmid : IsPolynomialRingsEqPred294)
    (h_step_hyp_9594 : IsAbsLePred12) (h_step_hyp_61362 : IsMvpolyPolyPrimeExistsPred38) (helim : IsMvpolyPolySumExistsPred6)
    (h_step_hyp_51256 : IsPolynomialRingsEqPred1026) (core_arithmetic_exists_lem_630 : IsPolynomialRingsEqPred480)
    (h_step_hyp_44588 : IsPolynomialRingsEqPred790) (h_le_hyp_15274 : PolyPrimeSpectrumIdealStruct2)
    (h_step_hyp_28640 : IsPrimeSpectrumIdealPrimeExistsPred) (h_step_hyp_11554 : IsPolynomialRingsEqPred1126) (h_le_hyp_3772 : CoeffNatDegAbsStruct)
    (h_step_hyp_6262 : IsDiscrCoeffNatDegExistsPred2) (h_step_hyp_61588 : IsPolynomialRingsEqPred356)
    (h_step_hyp_40000 : IsPolynomialRingsEqPred1318) (h_step_hyp_15878 : IsMvpolyPolyExistsPred134)
    (hsep : IsPolynomialRingsEqPred468) (h_step_hyp_5374 : IsPolynomialRingsEqPred862)
    (htail : IsPolynomialRingsEqPred138) (htop : IsPolynomialRingsEqPred396) :
    IsLinearRecurrenceEqPred238 := fun h_step_hyp_45128 =>
  htop (h_step_hyp_6094 mvpoly_poly_tot_deg_le_lem_206 h_step_hyp_60122 hper)
    (htail (h_step_hyp_5374 (h_step_hyp_44588 (core_arithmetic_exists_lem_630 helim (h_step_hyp_51256 h_step_hyp_61362)))
      (h_step_hyp_40000 (hmid hroots) h_step_hyp_9594
        (h_step_hyp_61588 h_le_hyp_15274 h_step_hyp_28640 (h_step_hyp_11554 h_step_hyp_45128) h_le_hyp_3772 h_step_hyp_6262))
      h_step_hyp_15878 (hsep h_step_hyp_22856)))

end Corollaries
