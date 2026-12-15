import Proofs.PolynomialRings.GMatrixLinearMem
import Proofs.PolynomialRings.GPolynomialRingsProd
import Proofs.MatrixLinear.GMatrixLinearIffPart2

set_option autoImplicit false
noncomputable section
namespace MixedShimura.G
open Matrix MvPolynomial Filter Topology Metric PureShimura MixedShimura.A CoreArithmeticNs3622
open MatrixLinearNs2372.F (linear_recurrence_le_lem polynomial_rings_iff_lem_218 Closed2 Subvariety)
open OptimalSubvarieties (ConvexMeasureNs412.mono ConvexMeasureNs412.core_arithmetic_eq_lem_264)
open PureShimura.G (schemesCurvesDef_798 hom matrix_linear_eq_lem_7162 mvpoly_poly_analytic_eq_lem)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem abs_le_lem_1194 (artinGaloisDef_1108 : PureShimura.G.CoreArithmeticNs1694) {D : PolynomialRingsNs280} {M : ℕ} {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯} (m0 : 0 < M) (abelian_heights_eq_lem_2914 : 3 ∣ M) (b : D.Base M θ 𝒯)
    (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) {y₁} (hy : y₁ ∈ D.X) : ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
      (∀ i, AnalyticOnNhd ℂ (fun v => θ (c.pt v) i) c.Ω) ∧ (∀ y ∈ D.X, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0) ∧
      CoreArithmeticNs812 {v ∈ c.Ω | eval (θ (c.pt v)) h ≠ 0} (fun v => linear_recurrence_le_lem θ c₀ (c.pt v)) (fun v => D.mvpoly_poly_coeff_ne_zero_lem (c.pt v)) (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) 1 := by
  obtain ⟨c₀, k, h, H, absDef_552, a, B, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ := artinGaloisDef_1108 D M κ θ 𝒯 m0 abelian_heights_eq_lem_2914 b c y₁ hy
  refine ⟨c₀, k, h, g1, g2, coreArithmeticDef_2204, fun y u v => ?_, isOpen_iff_mem_nhds.2 fun v u => Eventually.and (c.op.1.mem_nhds u.1)
    ((mvpoly_poly_analytic_eq_lem (γ := fun v => θ (c.pt v)) (fun i => coreArithmeticDef_2204 i v u.1) h).continuousAt.eventually_ne u.2), _, inferInstance, some,
    fun v => schemesCurvesDef_798 θ c₀ h (c.pt v), H, absDef_552, a, B, fun z u => ?_, fun v u => ?_⟩
  · have := artin_galois_eq_lem_1364 _ (c.bij.2 y u).1
    rw [(c.bij.2 y u).2.1] at this
    exact (this v).1
  · obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := artin_galois_eq_lem_10278 z fun f x => u f fun v m => x _ (c.bij.1 v m.1).1 m.2
    rw [← (c.bij.2 y core_arithmetic_le_lem_1694).2.1] at y2 h_val_hyp_172
    exact ⟨_, ⟨(c.bij.2 y core_arithmetic_le_lem_1694).1, y2⟩, h_val_hyp_172⟩
  obtain ⟨x0, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, core_arithmetic_le_lem_2382⟩ := artin_galois_eq_lem_1364 v u.1 u.2
  have r := fun i => (coreArithmeticDef_2204 i v u.1).div (coreArithmeticDef_2204 c₀ v u.1) x0
  exact ⟨⟨rfl, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, (one_mul _).trans (mul_one _).symm⟩, fun o => o.rec ((mvpoly_poly_analytic_eq_lem (γ := fun v => linear_recurrence_le_lem θ c₀ (c.pt v)) r h).inv
    (show eval _ h ≠ 0 by rw [matrix_linear_eq_lem_7162, hom g1]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero x0)) u.2)) r, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_2382⟩
theorem submodule_surj_eq_lem_4 {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Function.Surjective.countable (f := fun s : Finset V => Submodule.span ℚ (s : Set V)) fun U => IsNoetherian.noetherian U

theorem core_arithmetic_eq_lem_21458 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) (j : IsAnalyticDetDerivLePred) (convex_measure_eq_lem_2560 : IsAbsIffPred12) (atlas : OptimalSubvarieties.MatrixLinearNs1428.IsComplexAnalyticExistsPred46) (mvpoly_poly_ideal_eq_lem_148 : PureShimura.G.IsMatrixLinearExistsPred448) (poly_exists_lem_24 : IsComplexAnalyticExistsPred34) (l1 : IsFinrankIffPred4) (sqrtNormIntegralDef : IsAnalyticConvexDetIffPred)
    (core_arithmetic_le_lem_1308 : IsAnalyticEventuallyPred) (core_arithmetic_eq_lem_23704 : IsWittSubspaceIffPred12) (al : IsMatrixLinearEqPred1630) (polynomial_rings_lt_lem_158 : IsMvpolyPolyMatrixExistsPred34) (rel : IsWittSubspaceDvdPred6) (as : IsArtinGaloisExistsPred542) : IsAbsExistsPred346 := fun g =>
  ConvexMeasureNs412.mono (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (core_arithmetic_eq_lem_23704 g) (polynomial_rings_mem_lem_68 a convex_measure_eq_lem_2560 core_arithmetic_eq_lem_23704 al g)) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (polynomial_rings_lt_lem_158 g) (witt_subspace_eq_lem_578 a y rel g))) (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (as g) (atlas g))
    (ConvexMeasureNs412.core_arithmetic_eq_lem_264 (a.b.val_fld_284 g) (a.b.val_fld_5882 g)))) fun M m0 ⟨⟨⟨core_arithmetic_eq_lem_23704, al⟩, polynomial_rings_lt_lem_158, rel⟩, ⟨as, atlas⟩, ⟨c, h_step_hyp_5426, tac_step_4⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b V hV => by
  obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
  obtain ⟨⟨h_step_hyp_59978, mvpolyPolyDef_182⟩, q, -⟩ := core_arithmetic_eq_lem_23704 r _ 𝒟 h3 B κ θ 𝒯 b
  have IsFinrankHasSumSumExistsPred : ∀ p ∈ B.X r, ∀ z ∈ submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g ⊥, ⊥) p, z = p := fun p hp z v => by
    obtain ⟨v1, v2⟩ := (abs_exists_lem_138 a convex_measure_eq_lem_2560 𝒟.symm hp).1 v
    obtain ⟨S, s1, s2⟩ := (((a.l.val_fld_3830 g r).2.2 _ hp.1).2.2.2.2.2 _ 𝒟.symm).2.2.2.le v1
    exact Prod.ext (by rw [s2, show S = 0 by simpa [OptimalSubvarieties.submoduleMatrixSubmoduleDef] using s1]; simp [OptimalSubvarieties.IsMatrixCoeffMatrixEqZeroPred]) v2
  have e : Closed2 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) = Closed2 (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) := funext fun W => propext
    (((q ⊤).1 W).trans (and_iff_left_of_imp fun c p u z v => (IsFinrankHasSumSumExistsPred p (OptimalSubvarieties.N.artin_galois_subset_lem_16 c u) z v).symm ▸ u))
  have e1 : Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 𝒟.θ θ)) = Subvariety (B.X r) (polynomial_rings_iff_lem_218 (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ)) := by unfold MatrixLinearNs2372.F.Subvariety; rw [e]
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := polynomial_rings_lt_lem_158 r _ 𝒟 h3 B κ θ 𝒯 b
  rw [MatrixLinearNs2372.F.IsAbsExistsPred300, e1] at abelianHeightsDef_260
  rw [e, e1] at complexAnalyticDef_38
  obtain ⟨G, -⟩ := polynomial_rings_eq_lem_1010 a x j g r M M B 1
  have : ∀ l : B.L r, ∃ m, ∀ z, ArtinGaloisNs1668 l z → finrankDef_12 l z = m := fun l => (em (∃ z, ArtinGaloisNs1668 l z)).elim
    (fun ⟨z, n⟩ => ⟨_, fun _ n' => artin_galois_eq_lem_2904 a convex_measure_eq_lem_2560 n' n⟩) fun n => ⟨0, fun z u => (n ⟨z, u⟩).elim⟩
  choose mU hU using this
  have : Countable (MatrixLinearNs2372.AbelianHeightsNs14 (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := @submodule_surj_eq_lem_4
  have : Countable (MatrixLinearNs2372.Lie (g + r)) := (LieSubalgebra.toSubmodule_injective).countable
  obtain ⟨-, -, 𝓗, hH, -, -, co, -⟩ := a.IsMatrixLinearLePred76 g r
  refine tensor_liouville_prop_of_matrix_lem_6 a.G.f.val_fld_2068 a.G.f.val_fld_1576 a.G.f.val_fld_4112 a.G.f.val_fld_2810 a.G.f.val_fld_4174 mvpoly_poly_ideal_eq_lem_148 (pl := mvpolyPolyIdealDef_20) (π := mvpolyPolyIdealDef_20 (0, B.D.y₀)) (ε := fromBlocks 1 0 0 0) (mU := mU)
    (CoreArithmeticNs3754 := CoreArithmeticNs3754 M ⊥) (ArtinGaloisNs1668 := ArtinGaloisNs1668) (ws := submoduleAbsDef) (abelian_heights_le_lem_94 := abelian_heights_le_lem_94 M) (Ω := G.polynomial_rings_eq_lem_2166.X) (pt := G.IsConvexMeasureExistsPred2) mvpolyPolyDef_182
    (fun S => exists₂_congr fun l z => and_congr_right fun _ => and_iff_right (submodule_le_lem_46 a _)) abelianHeightsDef_260 complexAnalyticDef_38
    (fun l z n => hU l z n ▸ al r _ 𝒟 h3 B κ θ 𝒯 b l z n) (rel r _ 𝒟 h3 B κ θ 𝒯 b)
    ⟨_, fun p hp => ⟨((l1 g r B).1 ⊥ 𝒟.symm p hp).2.1, ?_⟩⟩ (fun _ _ => artin_galois_mem_lem_1248) (fun l p => (Set.countable_range
      fun t : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r) × matrixLinearDef_768 B.D.n => matrix_linear_eq_lem_120 t.1 t.2 p).mono fun z u => ?_) G.op (fun _ => artin_galois_mem_lem_414 G)
    (fun i v u => (matrix_mem_lem_30 _ (((hH _).1 (co M i.1)).1 _ u.1)).mul (matrix_mem_lem_30 _ ((abs_le_lem_1194 x.artinGaloisDef_1108 m0 h3 b G.c ComplexAnalyticNs6.WittSubspaceNs1056.matrix_linear_mem_lem_1022).elim
      fun _ ⟨_, _, h⟩ => h.2.2.1 i.2 _ u.2))) (fun y₁ hy => ?_) (fun W W' c₀ l z hW hW' deriv_norm_integral_le_lem h0 n polynomial_rings_iff_lem_290 => ?_)
    (fun c₀ β Q n hβ hQ rk cl ne => ?_) hV
  · rintro _ ⟨γ, c1, δ, c2, z, matrix_linear_eq_lem_12938, rfl⟩
    obtain rfl := IsFinrankHasSumSumExistsPred p hp z matrix_linear_eq_lem_12938
    obtain ⟨_, -, -, m, -⟩ := (poly_exists_lem_24 g r B).1 γ (OptimalSubvarieties.tensor_liouville_eq_lem_816 a.l c1) δ (core_arithmetic_le_lem_6248 x.lv _ h3 c2)
    obtain ⟨s, s0, d1⟩ := (((a.b.val_fld_5832 g r M c _ tac_step_4).mem γ).1 c1).2 _ hp.1
    obtain ⟨s', s1, d2⟩ := (b.sep _ hp.2 _ (m z hp).1.2).2 ⟨δ, c2, rfl⟩
    exact ⟨(m z hp).1, s * s', mul_ne_zero s0 s1, funext fun i =>
      (congrArg₂ (· * ·) (congrFun d1 i.1) (congrFun d2 i.2)).trans (mul_mul_mul_comm _ _ _ _)⟩
  · obtain ⟨_, rfl, ⟨γ, -, δ, -, _, rfl, e⟩, -⟩ := artin_galois_exists_lem_600 a (Set.singleton_subset_iff.2 (L.matrix_linear_mem_lem_1662 u.1.1.1 u.1.2.1)) u.2
    exact ⟨(γ, δ), e.symm⟩
  · obtain ⟨⟨c₁, _⟩, n₁⟩ := Function.ne_iff.1 (mvpolyPolyDef_182.ne _ hy)
    replace n₁ := left_ne_zero_of_mul n₁
    obtain ⟨c₂, k, h, g1, g2, -, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := abs_le_lem_1194 x.artinGaloisDef_1108 m0 h3 b G.c hy.2
    obtain ⟨L, -, -, 𝒞, f, polynomial_rings_iff_lem_290⟩ := atlas r c₁
    have artin_galois_eq_lem_8148 : ∀ z : B.P r, eval (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ z) (.X (c₁, c₂) * rename (c₁, ·) h) =
        OptimalSubvarieties.co M z.1 c₁ * θ z.2 c₂ * (OptimalSubvarieties.co M z.1 c₁ ^ k * eval (θ z.2) h) := fun z => by
      rw [map_mul, eval_X, eval_rename, ← hom g1]; rfl
    refine ⟨(c₁, c₂), _, _, (isHomogeneous_X ℂ (c₁, c₂)).mul (g1.rename_isHomogeneous (f := (c₁, ·))), (artin_galois_eq_lem_8148 _).trans_ne
      (mul_ne_zero (mul_ne_zero n₁ (coreArithmeticDef_2204 _ hy.2 g2)) (mul_ne_zero (pow_ne_zero _ n₁) g2)), fun z _ n => left_ne_zero_of_mul (artin_galois_eq_lem_8148 z ▸ n), _,
      f.image fun Y => {v : ComplexAnalyticNs6.complexAnalyticDef_90 G.polynomial_rings_eq_lem_2166 | v ∘ .inl ∈ Y.U.Ω ∧ v ∘ .inr ∈ {v ∈ G.c.Ω | eval (θ (G.c.pt v)) h ≠ 0}}, fun v u n => ?_,
      Set.forall_mem_image.2 fun Y _ => ⟨fun v u => ⟨⟨Y.mu.mem _ u.1, u.2.1⟩, mul_ne_zero (Y.rat _ u.1).1
        (coreArithmeticDef_2204 _ (G.c.bij.1 _ u.2.1).1 u.2.2)⟩, ?_⟩⟩
    · rw [artin_galois_eq_lem_8148] at n
      obtain ⟨Y, c1, c2⟩ := polynomial_rings_iff_lem_290 _ u.1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
      exact ⟨_, ⟨Y, c1, rfl⟩, c2, u.2, right_ne_zero_of_mul (right_ne_zero_of_mul n)⟩
    · exact (congrArg (CoreArithmeticNs812 _ · _ _ _) (funext fun v => funext fun k => div_mul_div_comm _ _ _ _)).mp ((polynomial_rings_eq_lem_5734 a j Y).sum_prod_mem_of_mvpoly_poly_lem artin_galois_eq_lem_10278)
  · obtain ⟨l', z', c1, c2, matrix_linear_eq_lem_12938, i, s, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164⟩ := deriv_norm_le_lem_2 a x j poly_exists_lem_24 core_arithmetic_le_lem_1308 tac_step_4 G m0 h3 b rfl mvpolyPolyDef_182 hW hW' deriv_norm_integral_le_lem h0 n polynomial_rings_iff_lem_290
    rw [← hU l z n, ← c2]
    obtain ⟨q, η, R, d1, d2, d3⟩ := artin_galois_iff_lem_284 a x sqrtNormIntegralDef G c1
    have matrix_linear_prop_lem_1382 := polynomial_rings_prop_lem_1164.self_of_nhds.1
    have core_arithmetic_le_lem_3474 := (d3 _ matrix_linear_prop_lem_1382.1 matrix_linear_prop_lem_1382.2.2).1
    exact ⟨q, i, s, η ∘ s, R ∘ s, fun p hp w u => matrix_linear_eq_lem_12938 (d2 p hp w u.1.1), ⟨combinatoricsGraphDef_634, core_arithmetic_le_lem_3474.1.comp combinatoricsGraphDef_634, fun p p' => (core_arithmetic_le_lem_3474.2 p p').comp combinatoricsGraphDef_634⟩, matrix_linear_prop_lem_1382.1, combinatoricsGraphDef_290,
      polynomial_rings_prop_lem_1164.mono fun τ u => ⟨⟨u.1.2.1, (d3 _ u.1.1 u.1.2.2).2, d1 _⟩, u.2⟩⟩
  · have m := fun t u => artin_galois_mem_lem_414 G (cl t u).1.1
    have artin_galois_prop_lem_1672 : MatrixLinearNs2372.ComplexAnalyticNs154 fun t => diff_deriv_eq_lem (G.IsConvexMeasureExistsPred2 (β t)) := differentiableOn_pi.1 fun t u =>
      (polynomial_rings_eq_lem_4658 G (cl t u).1.1).differentiableAt.comp_differentiableWithinAt t (differentiableOn_pi.2 hβ t u)
    obtain ⟨l, c1, c2, matrix_linear_eq_lem_12938⟩ := as h3 r B κ θ 𝒯 b (fun t => G.IsConvexMeasureExistsPred2 (β t)) c₀ ⟨⟨fun i => artin_galois_prop_lem_1672 (.inl i), fun t u => (m t u).1⟩,
      fun i => artin_galois_prop_lem_1672 (.inr i), fun t u => (m t u).2, ne⟩ fun t u => (cl t u).1.2
    exact ⟨l, c1, c2, fun b' h => hU l _ c1 ▸ matrix_linear_eq_lem_12938 n b' (polynomial_rings_eq_lem_5804 a x (fun t u => (m t u).2) artin_galois_prop_lem_1672 hQ (fun t u => (cl t u).2) rk) h⟩
theorem complex_analytic_eq_lem_192 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (y : CoreArithmeticStruct132) (j : IsAnalyticDetDerivLePred) (convex_measure_eq_lem_2560 : IsAbsIffPred12) (atlas : OptimalSubvarieties.MatrixLinearNs1428.IsComplexAnalyticExistsPred46) : IsWittSubspaceEqPred994 :=
  fun mvpoly_poly_ideal_eq_lem_148 poly_exists_lem_24 l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_eq_lem_23704 al polynomial_rings_lt_lem_158 rel _ as _ => core_arithmetic_eq_lem_21458 a x y j convex_measure_eq_lem_2560 atlas mvpoly_poly_ideal_eq_lem_148 poly_exists_lem_24 l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_eq_lem_23704 al polynomial_rings_lt_lem_158 rel as
end MixedShimura.G
