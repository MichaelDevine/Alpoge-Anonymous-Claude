module
public import Proofs.WittSubspace.GeneratedCotangentCoreArithmeticLe
public import Proofs.ArtinGalois.GeneratedCotangentHelpersPolynomialRingsLe
public import Proofs.ArtinGalois.GeneratedCotangentHelpersMvpolyPolyIdeal
public import Proofs.LinearRecurrence.GeneratedCotangentComputable100

@[expose] public section

namespace Corollaries.GeneratedCotangent

theorem core_arithmetic_prop_lem_1868 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 4 G G')
    (hL : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134) (h_eq_hyp_9156 : Arithmetic2.V.EffectiveForm.Field.ArtinGaloisMainNs4)
    (h_lt_hyp_2162 : Arithmetic2.V.EffectiveForm.Field.PolynomialRingsNs2248) (h_step_hyp_44922 : Arithmetic2.V.EffectiveForm.Field.PolynomialRingsStruct82)
    (h_step_hyp_48220 : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G Arithmetic2.V.EffectiveForm.Field.IsMvpolyPolyExistsPred206)
    (h_le_hyp_8554 : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G Arithmetic2.V.EffectiveForm.Field.IsPolynomialRingsExistsPred480)
    (hF : Arithmetic2.V.EffectiveForm.IsMvpolyPolyInfPlaceNeZeroPred4 G (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G)) :
    IsMvpolyPolyLePred24 G' (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G') :=
  witt_subspace_eq_lem_3028 G G' matrix_eq_zero_lem_168 hL h_eq_hyp_9156 h_lt_hyp_2162 h_step_hyp_44922 h_step_hyp_48220 h_le_hyp_8554 hF

theorem core_arithmetic_prop_lem_504 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 4 G G')
    (hL : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134) (h_lt_hyp_2162 : Arithmetic2.V.EffectiveForm.Field.PolynomialRingsNs2248)
    (hF : Arithmetic2.V.EffectiveForm.IsMvpolyPolyInfPlaceNeZeroPred4 G (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G)) :
    IsMvpolyPolyLogHeightEqZeroPred (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G') :=
  artin_galois_eq_lem_3190 G G' matrix_eq_zero_lem_168 hL h_lt_hyp_2162 hF

theorem core_arithmetic_prop_lem_3594 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 4 G G')
    (hL : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134) (h_eq_hyp_9156 : Arithmetic2.V.EffectiveForm.Field.ArtinGaloisMainNs4)
    (h_lt_hyp_2162 : Arithmetic2.V.EffectiveForm.Field.PolynomialRingsNs2248) (h_step_hyp_44922 : Arithmetic2.V.EffectiveForm.Field.PolynomialRingsStruct82)
    (h_step_hyp_48220 : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G Arithmetic2.V.EffectiveForm.Field.IsMvpolyPolyExistsPred206)
    (h_le_hyp_8554 : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G Arithmetic2.V.EffectiveForm.Field.IsPolynomialRingsExistsPred480)
    (hF : Arithmetic2.V.EffectiveForm.IsMvpolyPolyInfPlaceNeZeroPred4 G (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G)) : MvpolyPolyFinrankStruct28 :=
  artin_galois_prop_lem_958 _ _ (core_arithmetic_prop_lem_1868 matrix_eq_zero_lem_168 hL h_eq_hyp_9156 h_lt_hyp_2162 h_step_hyp_44922 h_step_hyp_48220 h_le_hyp_8554 hF)

theorem core_arithmetic_prop_lem_2936 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 4 G G')
    (hL : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3494 G Arithmetic2.V.EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134) (h_lt_hyp_2162 : Arithmetic2.V.EffectiveForm.Field.PolynomialRingsNs2248)
    (hF : Arithmetic2.V.EffectiveForm.IsMvpolyPolyInfPlaceNeZeroPred4 G (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G)) : MvpolyPolyFinrankStruct36 :=
  artin_galois_eq_lem_2430 _ (core_arithmetic_prop_lem_504 matrix_eq_zero_lem_168 hL h_lt_hyp_2162 hF)

end Corollaries.GeneratedCotangent
