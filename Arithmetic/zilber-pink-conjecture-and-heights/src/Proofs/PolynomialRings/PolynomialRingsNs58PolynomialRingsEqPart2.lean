import Proofs.PolynomialRings.PolynomialRingsNs58CoreArithmeticEq
import Proofs.PolynomialRings.MatrixLinearNs192MatrixLinear486

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open MatrixLinearNs2372 Matrix MvPolynomial ArtinGaloisNs298 ArtinGaloisNs298.PolynomialRingsNs58
open OptimalSubvarieties.MatrixLinearNs192 (IsPolynomialRingsEqPred342 IsMonoExistsPred8 OptimalWithin)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem polynomial_rings_eq_lem_4032 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) (matrixDef_896 : IsDiffOnDiffMatrixLePred) (go : IsWittSubspaceEqPred1046) (sp : InjStruct50) (z : IsPolynomialRingsEqPred342) : IsMvpolyPolyAbsExistsPred22 := by
  intro g r M hM hd Γ h1 hN V coreArithmeticDef_800 δ 𝒢 linear_recurrence_eq_lem_500 coreArithmeticDef_2818
  classical
  have H : MatrixLinearNs44 := ⟨G.f.val_fld_4024, G.f.val_fld_3636, l.val_fld_388, l.val_fld_346, l.val_fld_1226, l.val_fld_5166⟩
  have lv := polynomial_rings_lt_lem_186 hM hd
  have core_arithmetic_le_lem_4034 : ConvexMeasureSitesNs 6 g M := lv.mono (by norm_num) le_rfl
  have tac_step_4 := (go g M core_arithmetic_le_lem_4034).good
  have coreArithmeticDef_2492 := b.val_fld_5832 g r M _ _ tac_step_4
  obtain ⟨⟨h_step_hyp_59978, md'⟩, -⟩ := b.val_fld_2890 g r M _ _ tac_step_4
  obtain ⟨D, -⟩ := core_arithmetic_prop_of_matrix_norm_lem l.val_fld_3830 coreArithmeticDef_2492 md'
  obtain ⟨-, supp_coeff_eq_lem_16⟩ := matrix_linear_prop_lem_1132 G.f l.val_fld_388 l.val_fld_346 l.val_fld_1226 l.val_fld_5166 l.val_fld_3830 l.val_fld_1450 l.val_fld_5060 k.val_fld_4834 b.hB1 b.val_fld_5832 b.val_fld_2890 b.val_fld_6416 matrixDef_896 tac_step_4 hM
    dvd_rfl D (sp g M core_arithmetic_le_lem_4034 r ⊥ D) h1 hN
  obtain ⟨-, supp_coeff_eq_lem_16⟩ := supp_coeff_eq_lem_16 V coreArithmeticDef_800
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨ω, polynomial_rings_not_lem_24, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := z g M lv r δ (up (absDef_574 g r) (co M) (matrix_linear_eq_of_mvpoly_poly_lem_4 (M : ℚ)⁻¹) V)
    ⟨𝒢, fun P x => ⟨linear_recurrence_eq_lem_500 P x, fun _ => trivial⟩, Set.ext fun T => and_congr_right fun t => by
      rw [coreArithmeticDef_2818]
      refine ⟨fun ⟨p, hp, sum_eq_lem_1098⟩ P x => ?_, fun h => ⟨matrix_linear_eq_of_mvpoly_poly_lem_4 (M : ℚ) T, ⟨(H.polynomial_rings_mem_lem_494 _ t).1, ?_⟩, ?_⟩⟩
      · obtain ⟨j, -, y⟩ := linear_recurrence_eq_lem_500 P x
        exact artin_galois_eq_zero_of_mvpoly_poly_lem_62 y sum_eq_lem_1098 (abelian_heights_eq_lem_1064 M p ▸ hp.2 P x)
      · rwa [abelian_heights_eq_lem_1064, polynomial_rings_eq_lem_7350 (inv_mul_cancel₀ n)]
      · rw [polynomial_rings_eq_lem_7350 (inv_mul_cancel₀ n)]; exact combinatorics_graph_eq_lem_5790 _⟩
  have sub : {W | OptimalSubvarieties.Optimal (absDef_574 g r) (IsMatrixAbsSumExistsPred4 Γ) (IsMatrixLinearExistsPred438 Γ) V W} ⊆ (fun W' => IsAbsExistsPred14 (IsMatrixLinearExistsPred106 Γ)
      {p ∈ absDef_574 g r | matrix_linear_eq_of_mvpoly_poly_lem_4 (M : ℚ)⁻¹ p ∈ W'}) '' {W | OptimalWithin M _ W} := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := supp_coeff_eq_lem_16 W o; ⟨W', x, y.symm⟩
  refine ⟨(abelianHeightsDef_260.image _).subset sub, ((Set.ncard_le_ncard sub (abelianHeightsDef_260.image _)).trans (Set.ncard_image_le abelianHeightsDef_260)).trans
    (complexAnalyticDef_38.trans ((Nat.le_mul_self ω).trans polynomial_rings_not_lem_24)), fun W o c => ?_⟩
  obtain ⟨-, core_arithmetic_le_lem_306⟩ := supp_coeff_eq_lem_16 W o
  obtain ⟨j, P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := mvpoly_poly_exists_lem_300 (x := fun T => co M T ∘ c) (abelianHeightsDef_260.subset (Set.sep_subset _ fun W' =>
    F.dim (absDef_574 g r) (F.polynomial_rings_iff_lem_218 (co M)) W' = OptimalSubvarieties.dim (absDef_574 g r) (IsMatrixAbsSumExistsPred4 Γ) W))
    ((Set.ncard_le_ncard (Set.sep_subset _ _) abelianHeightsDef_260).trans complexAnalyticDef_38) fun W' h => by
      have := complexAnalyticDef_128 W' h.1
      rw [MatrixLinearNs192.matrixLinearDef_510, h.2] at this
      exact this c
  refine ⟨j, P, by exact_mod_cast p1.trans polynomial_rings_not_lem_24, p2, core_arithmetic_ne_zero_lem_70, fun T t => ?_⟩
  obtain ⟨W', core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := core_arithmetic_le_lem_306 T t
  rw [abelian_heights_eq_lem_1064]; exact matrix_linear_le_lem_512 _ ⟨W', ⟨core_arithmetic_le_lem_1694, h_val_hyp_172⟩, y2⟩

theorem matrixLinearDef_558 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) (matrixDef_896 : IsDiffOnDiffMatrixLePred) (go : IsWittSubspaceEqPred1046) (sp : InjStruct50) (mu' : IsArtinGaloisIffPred26) (z : IsPolynomialRingsEqPred342) :
    IsMvpolyPolyAbsIffPred2 := by
  intro g n M hM hd Γ hN V coreArithmeticDef_800 δ 𝒢 linear_recurrence_eq_lem_500 coreArithmeticDef_2818
  have H : MatrixLinearNs44 := ⟨G.f.val_fld_4024, G.f.val_fld_3636, l.val_fld_388, l.val_fld_346, l.val_fld_1226, l.val_fld_5166⟩
  have complex_analytic_eq_of_nat_deg_lem := core_arithmetic_eq_lem_10906 G.f.val_fld_4024
  have us := matrix_linear_prop_lem_2298 G.f l.val_fld_388 l.val_fld_346 l.val_fld_1226 l.val_fld_5166 l.val_fld_3830 l.val_fld_1450 l.val_fld_4914 l.val_fld_3120 l.val_fld_6568 b.hB1 b.val_fld_5832
  have lv := polynomial_rings_lt_lem_186 hM hd
  have core_arithmetic_le_lem_4034 : ConvexMeasureSitesNs 6 g M := lv.mono (by norm_num) le_rfl
  have tac_step_4 := (go g M core_arithmetic_le_lem_4034).good
  have coreArithmeticDef_2492 := b.val_fld_5832 g (n + 1) M _ _ tac_step_4
  obtain ⟨⟨h_step_hyp_59978, md'⟩, -⟩ := b.val_fld_2890 g (n + 1) M _ _ tac_step_4
  obtain ⟨D₀, -⟩ := core_arithmetic_prop_of_matrix_norm_lem l.val_fld_3830 coreArithmeticDef_2492 md'
  obtain ⟨D⟩ := mu' g M core_arithmetic_le_lem_4034 (n + 1) (submoduleDef_44 n) matrix_linear_mem_lem_44
  have s1 := sp g M core_arithmetic_le_lem_4034 _ _ D
  obtain ⟨P, hP⟩ := (l.val_fld_346 g (n + 1)).2.1
  obtain ⟨mvpoly_poly_eq_lem_1066, -⟩ := matrix_linear_prop_lem_1132 G.f l.val_fld_388 l.val_fld_346 l.val_fld_1226 l.val_fld_5166 l.val_fld_3830 l.val_fld_1450 l.val_fld_5060 k.val_fld_4834 b.hB1 b.val_fld_5832 b.val_fld_2890 b.val_fld_6416 matrixDef_896 tac_step_4 hM
    dvd_rfl D₀ (sp g M core_arithmetic_le_lem_4034 _ _ D₀) (Γ := P) (fun γ => (hP γ).1) fun γ h _ => (hP γ).2 h
  have matrix_linear_le_lem_1054 := (matrix_linear_eq_lem_10164 mvpoly_poly_eq_lem_1066 D₀.PolynomialRingsNs272).2.1 (G.f.val_fld_6206 _ _ _ _ _ _ _ _ _ D₀.model (sp g M core_arithmetic_le_lem_4034 _ _ D₀)).1
  obtain ⟨c1, supp_coeff_eq_lem_16⟩ := polynomial_rings_prop_lem_30 H complex_analytic_eq_of_nat_deg_lem l.val_fld_3830 G.f l.val_fld_1450 k.val_fld_4834 b.hB1 b.val_fld_5832 b.val_fld_6416 matrixDef_896 us
    (polynomial_rings_eq_lem_3550 H G.f.val_fld_528 G.f.val_fld_3590 l.val_fld_3830 b.hB1 b.val_fld_5832 complex_analytic_eq_of_nat_deg_lem) tac_step_4 hM dvd_rfl D s1 hN V coreArithmeticDef_800
  obtain ⟨-, 𝔶, SchemesCurvesNs588, v1, v2, v3, -⟩ := us g n M _ _ tac_step_4 D
  have sY : D.PolynomialRingsNs272 (up (absDef_574 g (n + 1)) D.θ sumDef_8 (convex_measure_eq_lem g n)) := ⟨𝔶, SchemesCurvesNs588, v1, v2, v3⟩
  have matrix_linear_le_lem_2338 := fun p (h : p ∈ convex_measure_eq_lem g n) => (matrix_linear_mem_lem_812 H complex_analytic_eq_of_nat_deg_lem h).1
  have c2 := polynomial_rings_prop_lem_1244 (s1.sub _ sY).1.1 c1
  have st : ∀ W, F.Closed2 (absDef_574 g (n + 1)) D.polynomial_rings_iff_lem_218 W → ∀ p ∈ convex_measure_eq_lem g n, ∀ t, sumDef_8 p + combinatoricsGraphDef_12 g n t ∈ W ↔ sumDef_8 p ∈ W :=
    fun W c p hp t => witt_subspace_mem_lem_272 c (matrix_linear_le_lem_2338 p hp) (matrix_linear_mem_lem_548 H (matrix_linear_le_lem_2338 p hp) t)
      ((matrix_linear_iff_lem_686 H l.val_fld_3830 D (matrix_linear_le_lem_2338 p hp) (matrix_linear_mem_lem_548 H (matrix_linear_le_lem_2338 p hp) t)).2 ⟨1, one_mem _, t, (core_arithmetic_eq_lem_248 _).symm⟩)
  simp only [IsMvpolyPolyExistsPred56, abelian_heights_eq_lem_2088] at coreArithmeticDef_2818 ⊢
  have am : ∀ (x : tensorLiouvilleDef_74 g (n + 1) M → ℂ) β β', eval x (monomial β (1 : ℂ) - monomial β' 1) = 0 ↔ mvpolyPolySumDef_62 x β = mvpolyPolySumDef_62 x β' :=
    fun x β β' => by simp only [map_sub, eval_monomial, one_mul, sub_eq_zero, mvpolyPolySumDef_62]
  have linear_recurrence_eq_lem_320 : ∀ Q ∈ 𝒢 ∪ {Q | ∃ β β', IsDegExistsPred g n M β β' ∧ Q = monomial β 1 - monomial β' 1},
      ∃ j ≤ δ + n + 1, Q.IsHomogeneous j := by
    rintro Q (h | ⟨β, β', x, rfl⟩)
    · exact (linear_recurrence_eq_lem_500 Q h).imp fun j y => ⟨by omega, y.2⟩
    · exact ⟨n + 1, by omega, (isHomogeneous_monomial _ x.1).sub (isHomogeneous_monomial _ x.2.1)⟩
  obtain ⟨ω, polynomial_rings_not_lem_24, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := z g M lv (n + 1) (δ + n + 1) (up (absDef_574 g (n + 1)) D.θ sumDef_8 V)
   ⟨_, fun Q x => ⟨linear_recurrence_eq_lem_320 Q x, fun _ => trivial⟩, by
    rw [linear_recurrence_eq_lem_154 H complex_analytic_eq_of_nat_deg_lem l.val_fld_3830 coreArithmeticDef_2492 D (computable_eq_lem_108 coreArithmeticDef_800)]
    refine Set.Subset.antisymm ?_ fun T h => ?_
    · rintro _ ⟨γ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
      have m := matrix_linear_mem_lem_548 H (matrix_linear_le_lem_2338 p (computable_eq_lem_108 coreArithmeticDef_800 hp)) t
      refine ⟨H.mvpoly_poly_val_exists_lem_10 ((coreArithmeticDef_2492.mem γ).1 a).1 m, fun Q h => ?_⟩
      obtain ⟨j, -, y⟩ := linear_recurrence_eq_lem_320 Q h
      refine artin_galois_eq_zero_of_mvpoly_poly_lem_62 y (((coreArithmeticDef_2492.mem γ).1 a).2 _ m) ?_
      rcases h with h | ⟨β, β', x, rfl⟩
      exacts [(coreArithmeticDef_2818 p (computable_eq_lem_108 coreArithmeticDef_800 hp) t).1 hp Q h, (am _ _ _).2 (x.2.2 p (computable_eq_lem_108 coreArithmeticDef_800 hp) t)]
    · obtain ⟨p, hp, t, x⟩ := abelian_heights_exists_lem_188 H complex_analytic_eq_of_nat_deg_lem b.hB1 h.1 (coreArithmeticDef_2492.off T h.1).2 fun β β' x => (am _ _ _).1 (h.2 _ (Or.inr ⟨β, β', x, rfl⟩))
      obtain ⟨γ, a, y⟩ := coreArithmeticDef_2492.sep _ (matrix_linear_mem_lem_548 H (matrix_linear_le_lem_2338 p hp) t) T h.1 (x ▸ combinatorics_graph_eq_lem_5790 _)
      exact ⟨γ, a, _, ⟨p, (coreArithmeticDef_2818 p hp t).2 fun Q q => x ▸ h.2 Q (Or.inl q), t, rfl⟩, y⟩⟩
  rw [show δ + n + 1 + M + (n + 1) = δ + M + 2 * n + 2 by omega] at polynomial_rings_not_lem_24
  have of := fun W => abs_subset_lem_30 G l k b tac_step_4 s1 matrix_linear_le_lem_1054 c2 (W := W)
  have sub : {W | OptimalSubvarieties.Optimal (convex_measure_eq_lem g n) (IsSubmoduleAbsSumExistsPred2 Γ n) (IsSubmoduleAbsExistsPred4 Γ) V W} ⊆ (fun W' => IsAbsExistsPred14 (IsMatrixLinearExistsPred542 Γ)
      {p ∈ convex_measure_eq_lem g n | sumDef_8 p ∈ W'}) '' {W | OptimalWithin M _ W} := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := supp_coeff_eq_lem_16 W o; ⟨W', (of W' x).1, y.symm⟩
  refine ⟨(abelianHeightsDef_260.image _).subset sub, ((Set.ncard_le_ncard sub (abelianHeightsDef_260.image _)).trans (Set.ncard_image_le abelianHeightsDef_260)).trans
    (complexAnalyticDef_38.trans ((Nat.le_mul_self ω).trans polynomial_rings_not_lem_24)), fun W o c => ?_⟩
  obtain ⟨-, core_arithmetic_le_lem_306⟩ := supp_coeff_eq_lem_16 W o
  obtain ⟨j, Q, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := mvpoly_poly_exists_lem_300 (x := fun T => co M T ∘ c) (abelianHeightsDef_260.subset (Set.sep_subset _ fun W' =>
    F.dim (absDef_574 g (n + 1)) (F.polynomial_rings_iff_lem_218 (co M)) W' = OptimalSubvarieties.dim (convex_measure_eq_lem g n) (IsSubmoduleAbsSumExistsPred2 Γ n) W + 1))
    ((Set.ncard_le_ncard (Set.sep_subset _ _) abelianHeightsDef_260).trans complexAnalyticDef_38) fun W' h => by
      have := complexAnalyticDef_128 W' h.1
      rw [MatrixLinearNs192.matrixLinearDef_510, h.2] at this
      exact this c
  refine ⟨j, Q, by exact_mod_cast p1.trans polynomial_rings_not_lem_24, p2, core_arithmetic_ne_zero_lem_70, fun p hp t => ?_⟩
  obtain ⟨W', core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := core_arithmetic_le_lem_306 p hp
  exact matrix_linear_le_lem_512 _ ⟨W', ⟨(of W' core_arithmetic_le_lem_1694).1, (complex_analytic_eq_lem_128 G l k b tac_step_4 core_arithmetic_le_lem_1694.1).2.trans (congrArg (· + 1) h_val_hyp_172)⟩,
    (st W' core_arithmetic_le_lem_1694.1.1 p (computable_eq_lem_108 o.1.1 hp) t).2 y2⟩

theorem pass (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) : IsMonoExistsPred8 := fun matrixDef_896 go al mu' z =>
  have sp : InjStruct50 := fun g M h r 𝔲 D => (al g M h r 𝔲 D).1
  ⟨polynomial_rings_eq_lem_4032 G l k b matrixDef_896 go sp z, matrixLinearDef_558 G l k b matrixDef_896 go sp mu' z⟩
end OptimalSubvarieties.PolynomialRingsNs58
