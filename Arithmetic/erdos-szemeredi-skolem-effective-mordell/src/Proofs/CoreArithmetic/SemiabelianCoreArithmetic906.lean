import Proofs.SchemesCurves.SemiabelianSpec

namespace Arithmetic2.AbelianHeights.Semiabelian

theorem core_arithmetic_prop_lem_906 (matrix_eq_zero_lem_220 : SchemesCurvesNs250) (core_arithmetic_prop_lem_2490 : ArtinGaloisRingNs) (inj : InjStruct2) (con : CombinatoricsGraphNs38)
    (loc : IdealStruct4) (IsAbelianHeightsLePred24 : WittSubspaceNs54) (tensorLiouvilleDef_76 : IsArtinGaloisEqPred432) (h_step_hyp_45248 : SubmodulePrimeStruct) (abs_sum_le_of_matrix_det_lem : IsArtinGaloisEqPred2028)
    (core_arithmetic_eq_lem_482 : IsArtinGaloisEqPred410) (tan : Tangent2) (convex_measure_eq_lem_2560 : TensorLiouvilleLocalNs) (cur : IsSchemesCurvesEqPred74) (matrix_linear_eq_lem_3946 : IsSchemesCurvesEqPred278) (schemes_curves_eq_of_prime_lem_6 : Lift)
    (schemes_curves_eq_lem_4022 : SchemesCurvesNs798) (gen : IsSchemesCurvesEqPred220) (lan : AbelianHeightsNs368) (red : ArtinGaloisNs2312) (matrix_linear_prop_lem_1268 : IsSchemesCurvesEqPred114)
    (bas : CombinatoricsGraphNs176) (tor : IsSchemesCurvesEqPred144) (val_fld_5344 : SchemesCurvesStruct242) (fib : IsSchemesCurvesEqPred206) (law : IsSchemesCurvesEqPred160)
    (contDetSumDef : IsAbsSchemeEqPred) (top : IsSchemesCurvesEqPred12) (h_step_hyp_30700 : IsSchemesCurvesEqPred182) : ArtinGaloisStruct4 ∧ SchemesCurvesNs366 :=
  have p := matrix_linear_eq_lem_3946 matrix_eq_zero_lem_220 tan (cur convex_measure_eq_lem_2560)
  ⟨top bas p (fib p (matrix_linear_prop_lem_1268 (abs_sum_le_of_matrix_det_lem IsAbelianHeightsLePred24 (tensorLiouvilleDef_76 con loc) h_step_hyp_45248) (core_arithmetic_eq_lem_482 con loc) (cur convex_measure_eq_lem_2560) schemes_curves_eq_lem_4022 (lan core_arithmetic_prop_lem_2490 schemes_curves_eq_of_prime_lem_6 (gen matrix_eq_zero_lem_220 inj)) (red schemes_curves_eq_of_prime_lem_6))
    (tor bas) val_fld_5344) (law bas) contDetSumDef, h_step_hyp_30700 bas⟩

end Arithmetic2.AbelianHeights.Semiabelian
