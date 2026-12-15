module
public import Proofs.ArtinGalois.ArtinGaloisNs2296MvpolyPolyAbs

@[expose] public section

namespace Corollaries.ArtinGaloisNs2296

theorem core_arithmetic_prop_lem_2306 (mvpoly_poly_tot_deg_le_lem_206 : IsMvpolyPolyEqPred18) (h_step_hyp_50754 : IsMvpolyPolyNeZeroPred46)
    (h_step_hyp_18170 : IsArtinGaloisEqPred1214) (helim : IsArtinGaloisEqPred848)
    (h_step_hyp_61362 : IsMvpolyPolyPrimeNeZeroPred12) (hprimes : IsArtinGaloisEqPred1628)
    (hbase : IsArtinGaloisEqPred766) (core_arithmetic_exists_lem_630 : IsArtinGaloisEqPred774) :
    IsArtinGaloisEqPred246 := by
  intro n
  induction n with
  | zero => exact hbase
  | succ n ih => exact core_arithmetic_exists_lem_630 (helim mvpoly_poly_tot_deg_le_lem_206 h_step_hyp_50754 (h_step_hyp_18170 mvpoly_poly_tot_deg_le_lem_206)) (hprimes h_step_hyp_61362) n ih

theorem core_arithmetic_prop_lem_2598 (h_le_hyp_12408 : IsArtinGaloisEqPred246) (mvpoly_poly_tot_deg_le_lem_206 : IsMvpolyPolyEqPred18)
    (h_step_hyp_50754 : IsMvpolyPolyNeZeroPred46) (h_step_hyp_20806 : IsArtinGaloisEqPred178) (witt_subspace_prop_of_mvpoly_poly_lem_138 : IsCoeffNatDegAbsNeZeroPred4)
    (hdisc : IsDiscrCoeffNatDegNeZeroPred2) (h_step_hyp_61588 : IsArtinGaloisEqPred310)
    (h_step_hyp_40000 : IsArtinGaloisEqPred704) (hmid : IsPolyDerivPrimeExistsPred2) (h_step_hyp_9594 : IsAbsLePred12)
    (h_le_hyp_15274 : PolyPrimeSpectrumIdealStruct2) (h_step_hyp_28640 : IsPrimeSpectrumIdealPrimeExistsPred) (h_step_hyp_15878 : IsArtinGaloisEqPred1864)
    (hsep : IsArtinGaloisEqPred1886) (hbase : IsArtinGaloisEqPred520) (core_arithmetic_exists_lem_630 : IsArtinGaloisEqPred176) :
    IsArtinGaloisEqPred262 := by
  intro C hC n
  induction n with
  | zero => exact hbase C
  | succ n ih =>
    exact core_arithmetic_exists_lem_630 C h_le_hyp_12408
      (h_step_hyp_40000 C hmid h_step_hyp_9594 (h_step_hyp_61588 C h_le_hyp_15274 h_step_hyp_28640 (h_step_hyp_20806 C hC) witt_subspace_prop_of_mvpoly_poly_lem_138 hdisc))
      (h_step_hyp_15878 h_step_hyp_50754) (hsep mvpoly_poly_tot_deg_le_lem_206) n ih

theorem core_arithmetic_prop_lem_582 (mvpoly_poly_tot_deg_le_lem_206 : IsMvpolyPolyEqPred18) (h_step_hyp_50754 : IsMvpolyPolyNeZeroPred46)
    (h_step_hyp_18170 : IsArtinGaloisEqPred1214) (helim : IsArtinGaloisEqPred848)
    (h_step_hyp_61362 : IsMvpolyPolyPrimeNeZeroPred12) (hprimes : IsArtinGaloisEqPred1628)
    (hbase : IsArtinGaloisEqPred766) (core_arithmetic_exists_lem_630 : IsArtinGaloisEqPred774)
    (h_step_hyp_20806 : IsArtinGaloisEqPred178) (witt_subspace_prop_of_mvpoly_poly_lem_138 : IsCoeffNatDegAbsNeZeroPred4)
    (hdisc : IsDiscrCoeffNatDegNeZeroPred2) (h_step_hyp_61588 : IsArtinGaloisEqPred310)
    (h_step_hyp_40000 : IsArtinGaloisEqPred704) (hmid : IsPolyDerivPrimeExistsPred2) (h_step_hyp_9594 : IsAbsLePred12)
    (h_le_hyp_15274 : PolyPrimeSpectrumIdealStruct2) (h_step_hyp_28640 : IsPrimeSpectrumIdealPrimeExistsPred) (h_step_hyp_15878 : IsArtinGaloisEqPred1864)
    (hsep : IsArtinGaloisEqPred1886) (h_step_hyp_53466 : IsArtinGaloisEqPred520)
    (h_step_hyp_5374 : IsArtinGaloisEqPred176) (h_eq_hyp_8974 : IsMvpolyPolyLePred42)
    (hres : IsMvpolyPolyPrimeMemPred2) (hper : IsCardAbsIffPred6) (htop : IsArtinGaloisEqPred720) :
    IsArtinGaloisEqPred244 :=
  htop hres hper h_eq_hyp_8974
    (core_arithmetic_prop_lem_2598
      (core_arithmetic_prop_lem_2306 mvpoly_poly_tot_deg_le_lem_206 h_step_hyp_50754 h_step_hyp_18170 helim h_step_hyp_61362 hprimes hbase core_arithmetic_exists_lem_630)
      mvpoly_poly_tot_deg_le_lem_206 h_step_hyp_50754 h_step_hyp_20806 witt_subspace_prop_of_mvpoly_poly_lem_138 hdisc h_step_hyp_61588 h_step_hyp_40000 hmid h_step_hyp_9594 h_le_hyp_15274 h_step_hyp_28640 h_step_hyp_15878 hsep
      h_step_hyp_53466 h_step_hyp_5374)

end Corollaries.ArtinGaloisNs2296
