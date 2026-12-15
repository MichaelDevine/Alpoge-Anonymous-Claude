import Proofs.ArtinGalois.PolynomialRingsNs58AbsLe336

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open MatrixLinearNs2372 Matrix MvPolynomial ArtinGaloisNs298 ArtinGaloisNs298.PolynomialRingsNs58
open CoreArithmeticNs1418 (ContainsSpecialLinear E absDef_436 Le abs_le_lem_1444 matrix_linear_le_lem_1746 core_arithmetic_le_lem_5820 core_arithmetic_le_lem_4468 core_arithmetic_le_lem_5026 matrix_linear_prop_of_surj_lem_4)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem polynomial_rings_eq_lem_892 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) (matrixDef_896 : IsDiffOnDiffMatrixLePred) (go : IsWittSubspaceEqPred1046) (sp : InjStruct50) (z : IsWittSubspaceEqPred242) : IsMvpolyPolyAbsExistsPred16 := by
  intro g r M hM hd Γ h1 hN V coreArithmeticDef_800
  classical
  have H : MatrixLinearNs44 := ⟨G.f.val_fld_4024, G.f.val_fld_3636, l.val_fld_388, l.val_fld_346, l.val_fld_1226, l.val_fld_5166⟩
  have lv := polynomial_rings_lt_lem_186 hM hd
  have core_arithmetic_le_lem_4034 : ConvexMeasureSitesNs 6 g M := lv.mono (by norm_num) le_rfl
  have tac_step_4 := (go g M core_arithmetic_le_lem_4034).good
  have coreArithmeticDef_2492 := b.val_fld_5832 g r M _ _ tac_step_4
  obtain ⟨⟨h_step_hyp_59978, md'⟩, -⟩ := b.val_fld_2890 g r M _ _ tac_step_4
  obtain ⟨D, e, d1, d2⟩ := core_arithmetic_prop_of_matrix_norm_lem l.val_fld_3830 coreArithmeticDef_2492 md'
  obtain ⟨mvpoly_poly_eq_lem_1066, supp_coeff_eq_lem_16⟩ := matrix_linear_prop_lem_1132 G.f l.val_fld_388 l.val_fld_346 l.val_fld_1226 l.val_fld_5166 l.val_fld_3830 l.val_fld_1450 l.val_fld_5060 k.val_fld_4834 b.hB1 b.val_fld_5832 b.val_fld_2890 b.val_fld_6416 matrixDef_896 tac_step_4 hM
    dvd_rfl D (sp g M core_arithmetic_le_lem_4034 r ⊥ D) h1 hN
  obtain ⟨⟨𝒮, s1, s2⟩, supp_coeff_eq_lem_16⟩ := supp_coeff_eq_lem_16 V coreArithmeticDef_800
  obtain ⟨e1, e2⟩ := artin_galois_eq_lem_7150 mvpoly_poly_eq_lem_1066 D.PolynomialRingsNs272
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨⟨{P | (∃ k, P.IsHomogeneous k) ∧ (fun T => eval (ArtinGaloisNs298.IsMvpolyPolyMvpolyLePred2 M T) P) ∈ 𝒮}, fun P h => h.1, s2.trans (Set.ext fun T =>
    and_congr_right fun _ => ⟨fun h P x => h _ x.2, fun h f x => ?_⟩)⟩, ?_⟩
  · obtain ⟨j, P, p1, -, rfl⟩ := s1 x
    simpa only [abelian_heights_eq_lem_1064] using h P ⟨⟨j, p1⟩, by simpa only [abelian_heights_eq_lem_1064] using x⟩
  rintro δ Dg AbelianHeightsNs252 h0 ⟨K, _, 𝒢, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, coreArithmeticDef_2818⟩
  obtain ⟨ω, ⟨n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := artin_galois_prop_of_mvpoly_poly_lem_428 z lv D e d1 d2 h0 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    (Z := up (absDef_574 g r) (co M) (matrix_linear_eq_of_mvpoly_poly_lem_4 (M : ℚ)⁻¹) V) (Set.ext fun T => and_congr_right fun t => by
      rw [coreArithmeticDef_2818]
      refine ⟨fun ⟨p, hp, sum_eq_lem_1098⟩ P x => ?_, fun h => ⟨matrix_linear_eq_of_mvpoly_poly_lem_4 (M : ℚ) T, ⟨(H.polynomial_rings_mem_lem_494 _ t).1, ?_⟩, ?_⟩⟩
      · obtain ⟨j, -, y⟩ := (linear_recurrence_eq_lem_500 P x).1
        exact artin_galois_eq_zero_of_mvpoly_poly_lem_62 y sum_eq_lem_1098 (abelian_heights_eq_lem_1064 M p ▸ hp.2 P x)
      · rwa [abelian_heights_eq_lem_1064, polynomial_rings_eq_lem_7350 (inv_mul_cancel₀ n)]
      · rw [polynomial_rings_eq_lem_7350 (inv_mul_cancel₀ n)]; exact combinatorics_graph_eq_lem_5790 _)
  rw [e2] at abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128
  have sub : {W | OptimalSubvarieties.Optimal (absDef_574 g r) (IsMatrixAbsSumExistsPred4 Γ) (IsMatrixLinearExistsPred438 Γ) V W} ⊆ (fun W' => IsAbsExistsPred14 (IsMatrixLinearExistsPred106 Γ)
      {p ∈ absDef_574 g r | matrix_linear_eq_of_mvpoly_poly_lem_4 (M : ℚ)⁻¹ p ∈ W'}) '' _ := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := supp_coeff_eq_lem_16 W o; ⟨W', x, y.symm⟩
  refine ⟨(abelianHeightsDef_260.image _).subset sub, le_trans (by
    exact_mod_cast ((Set.ncard_le_ncard sub (abelianHeightsDef_260.image _)).trans (Set.ncard_image_le abelianHeightsDef_260)).trans complexAnalyticDef_38) n1, fun W o => ?_⟩
  obtain ⟨⟨W', x1, -, core_arithmetic_le_lem_5916⟩, core_arithmetic_le_lem_306⟩ := supp_coeff_eq_lem_16 W o
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨j, P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := mvpoly_poly_exists_lem_300 (x := fun T => co M T ∘ c) (abelianHeightsDef_260.subset (Set.sep_subset _ fun W' =>
      F.dim (absDef_574 g r) (F.polynomial_rings_iff_lem_218 (co M)) W' = OptimalSubvarieties.dim (absDef_574 g r) (IsMatrixAbsSumExistsPred4 Γ) W))
      ((Set.ncard_le_ncard (Set.sep_subset _ _) abelianHeightsDef_260).trans complexAnalyticDef_38) fun W' h => by
        have := (complexAnalyticDef_128 W' h.1).1
        rw [e1, h.2] at this
        exact this c
    refine ⟨j, P, le_trans (by exact_mod_cast p1) polynomial_rings_not_lem_24, p2, core_arithmetic_ne_zero_lem_70, fun T t => ?_⟩
    obtain ⟨W', core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := core_arithmetic_le_lem_306 T t
    rw [abelian_heights_eq_lem_1064]; exact matrix_linear_le_lem_512 _ ⟨W', ⟨core_arithmetic_le_lem_1694, h_val_hyp_172⟩, y2⟩
  · obtain ⟨_, core_arithmetic_le_lem_1694, 𝔥, T, y2, h_val_hyp_172, rfl⟩ := (complexAnalyticDef_128 W' x1).2
    obtain ⟨h_step_hyp_41076, IsWittSubspaceLtPred50, h_eventually_hyp_96⟩ := matrix_linear_exists_lem_1438 H l.val_fld_3830 l.val_fld_5060 M y2
    refine ⟨_, core_arithmetic_le_lem_5916 _ ⟨h_step_hyp_41076, _, IsWittSubspaceLtPred50, h_eventually_hyp_96⟩ ?_, artin_galois_prop_lem_2592 G l hM Γ y2 h_val_hyp_172 convexMeasureDef_106⟩
    rw [matrix_linear_eq_lem_1632 H coreArithmeticDef_2492 (by rintro _ ⟨T, t, rfl⟩; rw [polynomial_rings_eq_lem_7350 (inv_mul_cancel₀ n)]; exact t.1), Set.image_image]
    simpa only [polynomial_rings_eq_lem_7350 (inv_mul_cancel₀ n), Set.image_id'] using core_arithmetic_le_lem_1694
end OptimalSubvarieties.PolynomialRingsNs58
