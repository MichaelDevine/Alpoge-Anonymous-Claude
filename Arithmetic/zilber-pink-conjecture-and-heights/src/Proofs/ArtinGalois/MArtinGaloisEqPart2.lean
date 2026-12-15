import Proofs.ArtinGalois.FArtinGalois1410
import Proofs.MatrixLinear.ArtinGaloisNs2422CoreArithmeticLe
import Proofs.MatrixLinear.ArtinGaloisNs1886MatrixLe112

set_option autoImplicit false
noncomputable section
open PureShimuraBounds.F
namespace PureShimura.WittSubspaceNs26.M
open Matrix Complex MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122 ConvexMeasureNs412 IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934 ex)
open PureShimura.L
theorem artin_galois_eq_lem_2284 (lv : PureShimura.F.CanonicalHeights) (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (val_fld_3436 : PureShimura.F.MatrixLinearNs2856) (complex_analytic_eq_lem_634 : PureShimura.F.PolynomialRingsNs2336) (alg : ArtinGaloisStruct436) : IsAbsIffPred22 := by
  rintro D M κ _ θ 𝒯 m0 abelian_heights_eq_lem_2914 b
  have abs_lt_lem_58 : ∀ U y, D.ConvexMeasureNs1540 U y → IsAbsExistsPred6 D.L D.y₀ U = D.submoduleAbsDef U y := fun U y a => Set.ext fun v => and_congr_right fun _ =>
    ⟨fun h => sub_mem h a.2.2, fun h => by have := add_mem h a.2.2; rwa [sub_add_cancel] at this⟩
  have sp : ∀ S, artinGaloisDef_1598 D M S ↔ ∃ U y, D.ConvexMeasureNs1540 U y ∧ S = abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y) := fun S =>
    ⟨fun ⟨U, s, ⟨y, hy⟩, e⟩ => ⟨U, y, ⟨hy.1, s, hy.2⟩, by rw [← abs_lt_lem_58 U y ⟨hy.1, s, hy.2⟩]; exact e⟩,
      fun ⟨U, y, a, e⟩ => ⟨U, a.2.1, ⟨y, a.1, a.2.2⟩, by rw [abs_lt_lem_58 U y a]; exact e⟩⟩
  refine ⟨sp, fun p hp => ?_⟩
  have am := (core_arithmetic_le_lem_6338 D ⊥ p (submodule_eq_zero_lem_40 hp)).2.2.2.2.1
  have le : ∀ U, D.ConvexMeasureNs1540 U p → D.submoduleAbsDef (D.submoduleDef_14 p) p ⊆ D.submoduleAbsDef U p := fun U a v h => ⟨h.1, submodule_iff_lem_134 (V := D.submoduleDef_14 p) (sInf_le a.2) h.2⟩
  have mv : ∀ U y, D.ConvexMeasureNs1540 U y → p ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y) → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, D.ConvexMeasureNs1540 (U.map (submoduleDef_162 γ).mulVecLin) p ∧
      arithmeticAction γ '' D.submoduleAbsDef U y = D.submoduleAbsDef (U.map (submoduleDef_162 γ).mulVecLin) p ∧ D.finrankDef_12 (U.map (submoduleDef_162 γ).mulVecLin) p = D.finrankDef_12 U y := by
    rintro U y a ⟨γ, hγ, v, core_arithmetic_eq_lem_15176, rfl⟩
    obtain ⟨o, e⟩ := (val_fld_3436 D U y (abelian_heights_eq_lem_404 a)).1 v core_arithmetic_eq_lem_15176
    obtain ⟨c, d, f⟩ := mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 (((lv D M).1 γ).1 hγ).1 o
    exact ⟨γ, hγ, ⟨hp, c.2.1, matrix_linear_mem_lem_124 (by simpa using add_mem core_arithmetic_eq_lem_15176.2 a.2.2)⟩, by rw [← d, closed_eq_lem_28 core_arithmetic_eq_lem_15176.2], f.trans e⟩
  have matrixLinearDef_510 := fun U y (a : D.ConvexMeasureNs1540 U y) => (alg D M κ θ 𝒯 m0 abelian_heights_eq_lem_2914 b U y (abelian_heights_eq_lem_404 a)).2
  have polynomial_rings_mem_lem_312 : p ∈ artinGaloisDef_1410 D M p := polynomial_rings_mem_lem_546 _ _ (matrix_linear_mem_lem_1500 hp)
  refine ⟨⟨⟨(sp _).2 ⟨_, _, am, rfl⟩, polynomial_rings_mem_lem_312⟩, fun S h => ?_⟩, matrixLinearDef_510 _ _ am, fun N => ⟨?_, ?_⟩⟩
  · obtain ⟨U, y, a, rfl⟩ := (sp S).1 h.1
    obtain ⟨γ, hγ, c, d, -⟩ := mv U y a h.2
    rintro _ ⟨δ, hδ, v, core_arithmetic_eq_lem_15176, rfl⟩
    obtain ⟨w, hw, rfl⟩ := d.symm.subset (le _ c core_arithmetic_eq_lem_15176)
    exact ⟨δ * γ, mul_mem hδ hγ, w, hw, (core_arithmetic_eq_lem_24950 _ _ _).symm⟩
  · rintro ⟨U, y, a, d, e⟩
    obtain ⟨γ, hγ, c, -, f⟩ := mv U y a (e ▸ polynomial_rings_mem_lem_312)
    exact ⟨_, c, f.trans ((matrixLinearDef_510 U y a).symm.trans ((congrArg _ e.symm).trans (matrixLinearDef_510 _ _ am))),
      matrix_linear_eq_lem_7278 (((lv D M).1 γ).1 hγ).1 d⟩
  · rintro ⟨U, a, e, d⟩
    exact ⟨U, p, a, d, congrArg (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M)) (((val_fld_3436 D _ p (abelian_heights_eq_lem_404 am)).2.1 U (abelian_heights_eq_lem_404 a) (le U a)).2 e.le)⟩
end PureShimura.WittSubspaceNs26.M
namespace PureShimura.ArtinGaloisNs2422.M
open Matrix Complex PureShimura.PolynomialRingsNs280 Metric Filter
open MvPolynomial (eval)
open MatrixLinearNs2372 (IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934 ConvexMeasureNs1122)
variable {D : PolynomialRingsNs280} {M : ℕ} {κ : Type} {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {y : ℂ → IsPolynomialRingsEqPred490 D.n ℝ} [Fintype κ] {𝒯 : Finset (Finset κ)} {W : Set (IsPolynomialRingsEqPred490 D.n ℝ)}
theorem polynomial_rings_prop_lem_664 (B : D.Base M θ 𝒯) (hy : D.ArtinGaloisNs2220 y) (P : MvPolynomial κ ℂ) :
    DifferentiableOn ℂ (fun t => eval (θ (y t)) P) (ball 0 1) := by
  simp only [MvPolynomial.eval_eq]
  refine .fun_sum fun m _ => .const_mul (.fun_finsetProd fun i _ => .fun_pow ?_ _) _
  obtain ⟨φ, a, b⟩ := (B.artin_galois_prop_lem_1672 i).1
  exact (a.comp (differentiableOn_pi.2 hy.1) fun t ht => ⟨_, hy.2.1 t ht, rfl⟩).congr fun t ht => b _ (hy.2.1 t ht)

theorem submoduleSubmoduleDef (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (B : D.Base M θ 𝒯) (hy : D.ArtinGaloisNs2220 y) : ∃ (c₀ : κ) (r : ℂ),
    (∀ t ∈ ball (0 : ℂ) 1, r * t ∈ ball (0 : ℂ) 1 ∧ θ (y (r * t)) c₀ ≠ 0) ∧ D.ArtinGaloisNs2220 fun t => y (r * t) := by
  have matrix_linear_eq_lem_4104 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨c₀, c1⟩ := Function.ne_iff.1 (B.model.ne _ (hy.2.1 0 matrix_linear_eq_lem_4104))
  obtain ⟨r, abelianHeightsDef_526, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t ∈ ball (0 : ℂ) r, θ (y t) c₀ ≠ 0 := by
    have := polynomial_rings_prop_lem_664 B hy (.X c₀)
    simp only [MvPolynomial.eval_X] at this
    obtain ⟨ε, a, b⟩ := Metric.eventually_nhds_iff_ball.1
      ((this.differentiableAt (isOpen_ball.mem_nhds matrix_linear_eq_lem_4104)).continuousAt.eventually_ne c1)
    exact ⟨min ε 1, lt_min a one_pos, min_le_right _ _, fun t ht => b t (ball_subset_ball (min_le_left _ _) ht)⟩
  have im : (fun t : ℂ => r * t) '' ball 0 1 = ball 0 r := (smul_unitBall (ofReal_ne_zero.2 abelianHeightsDef_526.ne')).trans (by
    rw [norm_real, Real.norm_of_nonneg abelianHeightsDef_526.le])
  have m0 : ∀ t ∈ ball (0 : ℂ) 1, r * t ∈ ball (0 : ℂ) r := fun t ht => im.le ⟨t, ht, rfl⟩
  have m1 := fun t ht => ball_subset_ball r1 (m0 t ht)
  have core_arithmetic_le_lem_4224 := core_arithmetic_le_lem_4224 ch artinGaloisDef_260 hy abelianHeightsDef_526 r1
  rw [← im, Set.image_image] at core_arithmetic_le_lem_4224
  exact ⟨c₀, r, fun t ht => ⟨m1 t ht, r2 _ (m0 t ht)⟩, fun i => (hy.1 i).comp (differentiable_id.const_mul _).differentiableOn m1,
    fun t ht => hy.2.1 _ (m1 t ht), by_contra fun u =>
      core_arithmetic_le_lem_4224 ((Set.countable_singleton _).mono (Set.forall_mem_image.2 fun t ht => by_contra fun z => u ⟨t, ht, z⟩))⟩

theorem IsAbsExistsPred14 (linear_recurrence_eq_lem_500 : MatrixLinearNs2372.F.CoreArithmeticNs234) (B : D.Base M θ 𝒯) (hy : D.ArtinGaloisNs2220 y) : ∃ W, MatrixLinearNs2372.F.Subvariety D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W ∧
    (∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) ∧ ∀ Z, MatrixLinearNs2372.F.Closed2 D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) Z → (∀ t ∈ ball (0 : ℂ) 1, y t ∈ Z) → W ⊆ Z := by
  have d1 := polynomial_rings_prop_lem_664 B hy
  have artinGaloisDef_632 : ∀ x ∈ y '' ball 0 1, x ∈ D.X := Set.forall_mem_image.2 hy.2.1
  have CoreArithmeticNs1616 := (linear_recurrence_eq_lem_500 _ _ _ _ _ B.model).1 _ artinGaloisDef_632 ⟨_, 0, mem_ball_self one_pos, rfl⟩ (by
    rintro _ ⟨_, P, -, -, rfl⟩ _ ⟨_, Q, -, -, rfl⟩ e
    exact (((d1 P).analyticOnNhd isOpen_ball).eq_zero_or_eq_zero_of_mul_eq_zero ((d1 Q).analyticOnNhd isOpen_ball)
      (fun t ht => e _ ⟨t, ht, rfl⟩) (convex_ball 0 1).isPreconnected).imp Set.forall_mem_image.2 Set.forall_mem_image.2)
  refine ⟨_, CoreArithmeticNs1616, fun t a => ⟨hy.2.1 t a, fun f _ b => b _ ⟨t, a, rfl⟩⟩, ?_⟩
  rintro _ ⟨T, a, rfl⟩ b x c
  exact ⟨c.1, fun f e => c.2 f (a e) (Set.forall_mem_image.2 fun t ht => (b t ht).2 f e)⟩

theorem matrix_linear_eq_lem_2526 (linear_recurrence_eq_lem_486 : MatrixLinearNs2372.F.CoreArithmeticNs124) (linear_recurrence_eq_lem_500 : MatrixLinearNs2372.F.CoreArithmeticNs234) (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (B : D.Base M θ 𝒯) (CoreArithmeticNs1616 : MatrixLinearNs2372.F.Subvariety D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W)
    {c₀ : κ} (h : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W ∧ θ (y t) c₀ ≠ 0) :
    IsMvpolyPolyMatrixExistsPred142 (MatrixLinearNs2372.F.dim D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W) fun t => MatrixLinearNs2372.F.linear_recurrence_le_lem θ c₀ (y t) := fun j => by
  have h0 : ∃ τ ∈ W, θ τ c₀ ≠ 0 := ⟨_, h 0 (mem_ball_self one_pos)⟩
  have matrixLinearDef_510 := (tensorKronecker _ _ _ _ _ B.model).2 W c₀ CoreArithmeticNs1616 h0
  have pr := (((linear_recurrence_eq_lem_500 _ _ _ _ _ B.model).2 c₀).1 W CoreArithmeticNs1616 h0).1
  generalize MatrixLinearNs2372.F.dim D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W = d at j matrixLinearDef_510
  by_contra e
  have : d + 1 ≤ MatrixLinearNs2372.F.IsMvpolyPolyIdealExistsPred70 (MatrixLinearNs2372.F.mvpolyPolyIdealDef_66 θ c₀ W) := by
    refine ((linear_recurrence_eq_lem_486 _ _ pr).1 _).2 ⟨j, fun R a => by_contra fun b => e ⟨R, b, fun t ht => ?_⟩⟩
    have c := MvPolynomial.mem_vanishingIdeal_iff.1 a _ ⟨_, h t ht, rfl⟩
    rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_eq_eval] at c
    exact c
  omega

theorem prime_card_le_lem (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (al : ArtinGaloisStruct436) (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (B : D.Base M θ 𝒯) (hy : D.ArtinGaloisNs2220 y)
    (CoreArithmeticNs1616 : MatrixLinearNs2372.F.Subvariety D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W) (CoreArithmeticNs3740 : ∀ t ∈ ball (0 : ℂ) 1, y t ∈ W) : 0 < MatrixLinearNs2372.F.dim D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W := by
  have matrix_linear_eq_lem_4104 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have x0 := hy.2.1 0 matrix_linear_eq_lem_4104
  obtain ⟨no, -⟩ := tensorKronecker _ _ _ _ _ B.model
  have nb : D.ArtinGaloisNs1668 ⊥ (y 0) := by
    refine ⟨x0, fun _ _ _ e => ?_, fun x e => ?_⟩
    · rw [(Submodule.mem_bot ℚ).1 e, mulVec_zero]; exact zero_mem _
    · rw [submodule_eq_zero_lem_6 (submodule_iff_lem_144 e), mulVec_zero]; exact zero_mem _
  obtain ⟨o, -⟩ := al D M κ θ 𝒯 M0 LinearRecurrenceNs110 B ⊥ (y 0) nb
  have matrix_linear_le_lem_2040 : ∀ x ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef ⊥ (y 0)), ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, x = arithmeticAction γ (y 0) := by
    rintro x ⟨γ, a, z, b, c⟩
    exact ⟨γ, a, c.trans (congrArg (arithmeticAction γ) (sub_eq_zero.1 (submodule_eq_zero_lem_6 b.2)))⟩
  refine Nat.zero_lt_of_lt (((n1 _ _ _ no).2.2.2.2 _ o).2 W CoreArithmeticNs1616
    ⟨fun x a => witt_subspace_mem_lem_272 CoreArithmeticNs1616.1 (CoreArithmeticNs3740 0 matrix_linear_eq_lem_4104) (polynomial_rings_subset_lem_70 o.1 a) ((B.sep _ x0 _ (polynomial_rings_subset_lem_70 o.1 a)).2 (matrix_linear_le_lem_2040 x a)),
      fun a => core_arithmetic_le_lem_4224 ch artinGaloisDef_260 hy one_pos le_rfl ?_⟩)
  have : Countable (CoreArithmeticNs1920 D.n ℤ) := inferInstanceAs (Countable (Fin D.n → Fin D.n → ℤ))
  refine (Set.countable_range fun γ : CoreArithmeticNs1920 D.n ℤ => γ.map (Int.cast : ℤ → ℝ) *ᵥ y 0).mono ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨γ, -, c⟩ := matrix_linear_le_lem_2040 _ (a (CoreArithmeticNs3740 t ht))
  exact ⟨γ.1, c.symm⟩

theorem artin_galois_prop_lem_656 (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (val_fld_5530 : PureShimura.F.ArtinGaloisNs2432) (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (al : ArtinGaloisStruct436) (as : MatrixLinearNs1428) (linear_recurrence_eq_lem_486 : MatrixLinearNs2372.F.CoreArithmeticNs124) (linear_recurrence_eq_lem_500 : MatrixLinearNs2372.F.CoreArithmeticNs234)
    (tensorKronecker : MatrixLinearNs2372.F.ArtinGaloisStruct496) (n1 : MatrixLinearNs2372.F.WittSubspaceWeightNs10) (t0 : IsAbsIffPred22) (t1 : PureShimura.F.PolynomialRingsNs120) : IsArtinGaloisMemPred16 := by
  rintro D M κ _ θ 𝒯 M0 LinearRecurrenceNs110 B V U N v y w hV hy hw rk polynomial_rings_lt_lem_158 core_arithmetic_eq_lem_15176 hU hm h
  replace t0 := t0 D M κ θ 𝒯 M0 LinearRecurrenceNs110 B
  obtain ⟨c₀, y', w', e0, a1, c1, hw, rk, polynomial_rings_lt_lem_158, h⟩ : ∃ (c₀ : κ) (y' : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) (w' : ℂ → CoreArithmeticNs1920 D.n ℂ), y 0 = y' 0 ∧
      D.ArtinGaloisNs2220 y' ∧ (∀ t ∈ ball (0 : ℂ) 1, θ (y' t) c₀ ≠ 0) ∧ MatrixLinearNs2372.ComplexAnalyticNs154 (artinGaloisDef_934 w') ∧ IsMvpolyPolyMatrixExistsPred142 1 (artinGaloisDef_934 w') ∧
      w' 0 = v.map (Int.cast : ℤ → ℂ) ∧ ∀ t ∈ ball (0 : ℂ) 1, y' t ∈ V ∧ D.WittSubspacePointsNs4 (w' t) (y' t) := by
    obtain ⟨c₀, r, m, a1⟩ := submoduleSubmoduleDef ch artinGaloisDef_260 B hy
    refine ⟨c₀, fun t => y (r * t), fun t => w (r * t), congrArg y (mul_zero r).symm, a1, fun t ht => (m t ht).2, fun i =>
      (hw i).comp (differentiable_id.const_mul r).differentiableOn fun t ht => (m t ht).1, fun j => ?_,
      (congrArg w (mul_zero r)).trans polynomial_rings_lt_lem_158, fun t ht => h _ (m t ht).1⟩
    exact (rk j).imp fun P a => ⟨a.1, fun t ht => a.2 _ (m t ht).1⟩
  rw [e0] at hU hm ⊢
  clear e0 hy
  obtain ⟨U', u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := as D M κ θ 𝒯 M0 LinearRecurrenceNs110 B _ c₀ a1 c1
  have matrix_linear_le_lem_238 := t1 D U U' N v y' w' a1 hw rk polynomial_rings_lt_lem_158 core_arithmetic_eq_lem_15176 hU u1 fun t ht => ⟨core_arithmetic_eq_lem_20322 t ht, (h t ht).2⟩
  obtain ⟨W, CoreArithmeticNs1616, CoreArithmeticNs3740, MatrixLinearNs1676⟩ := IsAbsExistsPred14 linear_recurrence_eq_lem_500 B a1
  have matrix_linear_le_lem_1950 := wittMvpolyPolyDef_84 _ _ matrix_linear_le_lem_238 (matrix_linear_eq_lem_2526 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 tensorKronecker B CoreArithmeticNs1616 fun t ht => ⟨CoreArithmeticNs3740 t ht, c1 t ht⟩)
  obtain ⟨s1, s2⟩ := (val_fld_5530 D U' _).2 u1
  rw [submodule_eq_lem_334 core_arithmetic_le_lem_6338 hU hm] at s2
  obtain ⟨witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := al D M κ θ 𝒯 M0 LinearRecurrenceNs110 B _ _ (matrix_linear_exists_lem_634 s1)
  obtain ⟨no, -⟩ := tensorKronecker _ _ _ _ _ B.model
  refine ⟨W, CoreArithmeticNs1616, CoreArithmeticNs3740 0 (mem_ball_self one_pos), MatrixLinearNs1676 V hV fun t ht => (h t ht).1, prime_card_le_lem M0 LinearRecurrenceNs110 ch artinGaloisDef_260 al tensorKronecker n1 B a1 CoreArithmeticNs1616 CoreArithmeticNs3740,
    fun x hx => ?_⟩
  have complexAnalyticDef_66 := MatrixLinearNs1676 _ witt_subspace_eq_lem_2272.1 (fun t ht =>
    ⟨1, one_mem _, _, ⟨(core_arithmetic_eq_lem_20322 t ht).1, submodule_iff_lem_134 le_sup_left (core_arithmetic_eq_lem_20322 t ht).2⟩, (core_arithmetic_eq_lem_248 _).symm⟩) hx
  have h_le_hyp_11112 := (t0.2 x (polynomial_rings_subset_lem_70 CoreArithmeticNs1616.1 hx)).1.2 ⟨(t0.1 _).2 ⟨_, _, s1, rfl⟩, complexAnalyticDef_66⟩
  have mvpolyPolyDef_388 := (n1 _ _ _ no).2.2.2.1 _ _ h_le_hyp_11112
  have core_arithmetic_eq_lem_9966 := (t0.2 _ hU.1).2.1
  rw [witt_subspace_eq_lem_3180] at mvpolyPolyDef_388
  rw [core_arithmetic_eq_lem_9966]
  omega

end PureShimura.ArtinGaloisNs2422.M
theorem PureShimuraBounds.F.polynomial_rings_exists_lem {σ : ℂ ≃+* ℂ} {ζ x : ℂ} (h : σ ζ = ζ) (m : x ∈ IntermediateField.adjoin ℚ {ζ}) : σ x = x :=
  (IntermediateField.adjoin_le_iff (T := (RingHom.eqLocusField σ.toRingHom (.id ℂ)).toIntermediateField fun q => map_ratCast σ q)).2
    (Set.singleton_subset_iff.2 h) m
namespace PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
open Matrix Module PureShimura.L PureShimura.PolynomialRingsNs280
open MatrixLinearNs2372 (ConvexMeasureNs1122)
theorem artin_galois_prop_lem_788 (artinGaloisDef_260 : MatrixLinearNs2372.F.IsAbsExistsPred170) (linear_recurrence_eq_lem_320 : MatrixLinearNs2372.F.PolynomialRingsNs1298) (lv : PureShimura.F.CanonicalHeights) (val_fld_5530 : PureShimura.F.ArtinGaloisNs2432) (complex_analytic_eq_lem_634 : PureShimura.F.PolynomialRingsNs2336) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) (fd : PureShimura.F.IsAbsExistsPred124)
    (t0 : IsAbsIffPred22) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (re : IsArtinGaloisExistsPred570) (al : ArtinGaloisStruct436) (val_lt_lem_128 : IsFinrankExistsPred106) : IsArtinGaloisLtPred6 := by
  intro S D M M0 LinearRecurrenceNs110 ζ hz
  replace val_lt_lem_128 := val_lt_lem_128 S D
  generalize S.C D = C at val_lt_lem_128 hz ⊢
  obtain ⟨B, hζ⟩ := C.base M M0 LinearRecurrenceNs110
  replace t0 := t0 D M _ _ _ M0 LinearRecurrenceNs110 B
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have h_card_subset_hyp_2 : ∀ U y, abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y) ⊆ D.X := by
    rintro U y _ ⟨γ, a, x, b, rfl⟩
    exact WittSubspaceNs26.mvpoly_poly_val_exists_lem_10 (((lv D M).1 γ).1 a).1 b.1
  have galois_mem_lem_4 : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ M) = C.ζ M → ∀ p ∈ D.X, ∃ p', MatrixLinearNs2372.F.ArtinGaloisNs4 D.X (C.θ M) σ p p' ∧ D.sd p' = D.sd p :=
    fun σ h p hp => by
      obtain ⟨p', u, m, c⟩ := (C.ex M σ M0 LinearRecurrenceNs110 h).1 p hp
      exact ⟨p', (C.ex M σ M0 LinearRecurrenceNs110 h).2 p p' u m c, (val_lt_lem_128 σ p p' u m).1⟩
  refine ⟨(t0.1 _).2 ⟨⊤, D.y₀, ⟨x0, fun _ _ _ _ => trivial, matrix_linear_mem_lem_2534⟩, Set.Subset.antisymm
    (fun x h => WittSubspaceNs26.polynomial_rings_mem_lem_546 _ _ ⟨h, matrix_linear_mem_lem_2534⟩) (h_card_subset_hyp_2 _ _)⟩, fun W h => ?_, fun p h => (t0.2 p h).1,
    fun σ h p hp => (galois_mem_lem_4 σ (polynomial_rings_exists_lem h hz) p hp).imp fun p' e => ⟨e.1, by rw [(t0.2 p' e.1.2.1).2.1, (t0.2 p hp).2.1, e.2]⟩, fun N => ?_⟩
  · obtain ⟨U, y, a, rfl⟩ := (t0.1 W).1 h
    refine ⟨(al D M _ _ _ M0 LinearRecurrenceNs110 B U y (abelian_heights_eq_lem_404 a)).1, (linear_recurrence_eq_lem_320 _ _ D.X (C.θ M)).2 MatrixLinearNs2372.F.AlgebraicNumbers _ {x ∈ D.submoduleAbsDef U y | D.CombinatoricsGraphNs366 x}
      (fun x h => WittSubspaceNs26.polynomial_rings_mem_lem_546 _ _ h.1) (fun x h => ⟨B.model.ne x h.1.1, fun i j => ideal_mem_lem_20 ((artinGaloisDef_260 _ artin_galois_eq_lem_7014).2.1 _
        (((abs_subset_lem D).1.image fun z => C.θ M z j / C.θ M z i).mono ?_))⟩) fun f hf z => ?_⟩
    · rintro _ ⟨σ, s, rfl⟩
      obtain ⟨x', c, e⟩ := galois_mem_lem_4 σ (s _ (artin_galois_iff_lem_484.2 hζ)) x h.1.1
      exact ⟨x', ((abs_subset_lem D).2.1 x' c.2.1).2 (e.trans (((abs_subset_lem D).2.1 x h.1.1).1 h.2)),
        (core_arithmetic_eq_lem_20128 c.2.2 j i).trans (map_div₀ σ _ _).symm⟩
    · have c : ContinuousOn f (D.submoduleAbsDef U y) := by
        obtain ⟨_, P, -, -, rfl⟩ := hf
        exact (MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
          ((ho D).2.1 _ (B.artin_galois_prop_lem_1672 i).1).1.mono fun x h => h.1)
      have z' : Set.EqOn f (fun _ => 0) (D.submoduleAbsDef U y) := Set.EqOn.of_subset_closure z c continuousOn_const (fun x h => h.1)
        fun x h => WittSubspaceNs26.closed_eq_lem_28 h.2 ▸ (abs_subset_lem D).2.2 U x (((val_fld_5530 D U y).1 a).1 x h)
      intro p hp
      have hX := h_card_subset_hyp_2 U y hp
      obtain ⟨γ, g, x, b, e⟩ := hp
      exact (ArtinGaloisNs2422.witt_subspace_mem_lem_272 (D := D) ⟨{f}, Set.singleton_subset_iff.2 hf, rfl⟩ ⟨b.1, fun _ e => e ▸ z' b⟩ hX
        ((B.sep x b.1 p hX).2 ⟨γ, g, e⟩)).2 f rfl
  · obtain ⟨c, PP, c0, re⟩ := re D M M0
    refine ((PP.finite_toSet.biUnion fun P _ => fd D P c N c0).image fun U => abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U 0)).subset ?_
    rintro _ ⟨-, U, y, a, d, rfl⟩
    obtain ⟨γ, g, P, hP, r⟩ := re y a.1
    have u := (((lv D M).1 γ).1 g).1
    obtain ⟨n, e, -⟩ := WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 u (abelian_heights_eq_lem_404 a)
    refine ⟨_, Set.mem_biUnion hP ⟨WittSubspaceNs26.matrix_linear_eq_lem_7278 u d, _, r, n⟩, ?_⟩
    rw [WittSubspaceNs26.closed_eq_lem_28 (x := arithmeticAction γ y) (y := 0) (by rw [sub_zero]; exact WittSubspaceNs26.matrix_linear_mem_lem_124 a.2.2)] at e
    simp only [← e]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
      exact ⟨δ * γ, mul_mem h g, x, b, (WittSubspaceNs26.core_arithmetic_eq_lem_24950 _ _ _).symm⟩
    · rintro _ ⟨δ, h, x, b, rfl⟩
      exact ⟨δ * γ⁻¹, mul_mem h (inv_mem g), _, ⟨x, b, rfl⟩, by rw [← WittSubspaceNs26.core_arithmetic_eq_lem_24950, inv_mul_cancel_right]⟩
end PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
