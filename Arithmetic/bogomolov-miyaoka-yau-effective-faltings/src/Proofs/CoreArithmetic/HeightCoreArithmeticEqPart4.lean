import Proofs.MatrixLinear.HeightGen

namespace Arithmetic2.CoreArithmeticNs3662.Height

open MatrixLinearNs86
open scoped Classical NNReal

theorem core_arithmetic_eq_lem_21190 : IsMatrixLinearEqPred942 := by
  intro cl artin_galois_le_lem_818 polynomial_rings_eq_lem_4466 co _ us L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB x
  obtain ⟨y, hy, sumDef_200, h_step_hyp_62362⟩ := us L S hB (M.sp x)
  obtain ⟨s, hs, h1, rfl⟩ := artin_galois_le_lem_818.combinatorics_graph_eq_lem_462 L Ω F t ht hg X b S M hM hB 3 (by omega) y hy
  obtain ⟨g1, g2, coreArithmeticDef_2204⟩ := MatrixLinearNs1030.gen cl polynomial_rings_eq_lem_4466 co ht hg hM x (by omega) hs h1
  obtain ⟨v1, -, matrix_linear_le_lem_2040⟩ := (polynomial_rings_eq_lem_4466 L Ω F t ht hg X b S M hM).2.2.1 (M.sp x)
  obtain ⟨h2, h3⟩ := hM.value _ _ g1
  have abelianHeightsDef_526 : M.norm_le_lem_972 X (-1) (M.gen X (M.sp x)) (M.sp x).1 ≠ 0 := (hM.toCoreArithmeticNs1792.core_arithmetic_iff_lem_1046 v1.le).1 v1
  have s0 := ((artin_galois_le_lem_818.skel L S).2.2.1 (M.sp x)).1
  have := MatrixLinearExpansionNs.schemes_curves_eq_of_matrix_lem (h3 x (M.core_arithmetic_iff_lem_880 x)) ((Place.core_arithmetic_iff_lem_16 _ cl
    (g2 ▸ mul_ne_zero sumDef_200 (zpow_ne_zero _ abelianHeightsDef_526)) h2).2 (by
      rw [Place.sum_prod_ne_zero_lem_10 _ cl.val_eq_lem_308 abelianHeightsDef_526 s0] at matrix_linear_le_lem_2040
      rw [cl.val_eq_lem_308 _ _ _ _ _ sumDef_200 (pow_ne_zero _ s0), Place.artin_galois_eq_lem_18 _ cl.val_eq_lem_308 s0] at h_step_hyp_62362
      rw [g2, cl.val_eq_lem_308 _ _ _ _ _ sumDef_200 (zpow_ne_zero _ abelianHeightsDef_526), Place.artin_galois_eq_zero_lem_668 _ cl.val_eq_lem_308 abelianHeightsDef_526]
      push_cast at h_step_hyp_62362
      omega))
  rw [(co Ω F X x _ (x.matrix_linear_exists_lem_1188 cl.val_fld_3306)).2.2.2.2.2.2.1 _ (g1.1 x (M.core_arithmetic_iff_lem_880 x)),
    (coreArithmeticDef_2204 0 (by simpa using (artin_galois_iff_lem_136 cl).1 hs x)).2, map_mul, map_zpow₀, zpow_ofNat] at this
  exact ⟨s, hs, h1, this⟩

end Arithmetic2.CoreArithmeticNs3662.Height
