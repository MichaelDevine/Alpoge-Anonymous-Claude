import Proofs.MatrixLinear.AMatrixSumEq
import Proofs.ComplexAnalytic.MatrixLinearNs1428ComplexAnalyticEqPart4

set_option autoImplicit false
noncomputable section
namespace MixedShimura.A
open Matrix Complex PureShimura PureShimura.L Filter Topology Metric CoreArithmeticNs3622 Module
open MatrixLinearNs2372 (artinGaloisDef_1040 ArtinGaloisNs1088)
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_106 sym mvpolyPolySuppDef_10 IsAnalyticMatrixMatrixEqPred convexMeasureDef_96 artinGaloisDef_26 AnalyticConvexStruct zmodDef_250 IsMvpolyPolyEventuallyPred6 IsSubmoduleMatrixMemPred deriv_eq_of_diff_matrix_lem_4 complex_analytic_eq_of_matrix_lem_34 matrix_eq_zero_lem_218 card_le_lem_864)
open OptimalSubvarieties.MatrixLinearNs1428 (LinearRecurrenceNs12)

theorem schemes_curves_eq_lem_1218 {d n : Type} [Fintype d] [DecidableEq n] {c : (d → ℂ) → Matrix n n ℂ} {a Δ D} (abs_ne_zero_of_mvpoly_poly_lem_22 : AnalyticConvexStruct a Δ D) (matrix_linear_eq_lem_6810 : IsAnalyticMatrixMatrixEqPred ℂ c D)
    (one : ∀ u ∈ Δ, c (a u) = 1) {tensorLiouvilleDef_56} (hu₂ : tensorLiouvilleDef_56 ∈ Δ) : LinearRecurrenceNs12 c (a tensorLiouvilleDef_56) := by
  rintro ψ hψ ⟨D', hD', P, hP0, hP1⟩ det_exists_lem_30
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hD')
  have core_arithmetic_prop_lem_2528 := (abs_ne_zero_of_mvpoly_poly_lem_22.matrix_linear_eq_lem_6810 tensorLiouvilleDef_56 hu₂).continuousAt.tendsto
  have h1 : ∀ᶠ u in 𝓝 tensorLiouvilleDef_56, DifferentiableAt ℂ (fun u => ψ (a u)) u ∧ fderiv ℂ (fun u => ψ (a u)) u = 0 := by
    filter_upwards [abs_ne_zero_of_mvpoly_poly_lem_22.isOpen.mem_nhds hu₂, core_arithmetic_prop_lem_2528.eventually det_exists_lem_30, core_arithmetic_prop_lem_2528.eventually hψ.eventually_analyticAt] with u hu hk h_integrable_hyp_66
    have hau := (abs_ne_zero_of_mvpoly_poly_lem_22.matrix_linear_eq_lem_6810 u hu).differentiableAt
    refine ⟨h_integrable_hyp_66.differentiableAt.comp u hau, ?_⟩
    rw [fderiv_fun_comp u h_integrable_hyp_66.differentiableAt hau]
    ext1
    refine hk (fderiv ℂ a u 1) ?_
    rw [← deriv_eq_of_diff_matrix_lem_4 (fun i j => (matrix_linear_eq_lem_6810 i j _ (abs_ne_zero_of_mvpoly_poly_lem_22.maps hu)).differentiableAt) hau,
      complex_analytic_eq_of_matrix_lem_34 (Filter.mem_of_superset (abs_ne_zero_of_mvpoly_poly_lem_22.isOpen.mem_nhds hu) one), matrix_eq_zero_lem_218]
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h3 : ∀ᶠ u in 𝓝 tensorLiouvilleDef_56, ψ (a u) - ψ (a tensorLiouvilleDef_56) = 0 := Filter.mem_of_superset (ball_mem_nhds _ hη) fun u hu =>
    sub_eq_zero.2 (isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball _ _).isPreconnected
      (fun y hy => (h2 y hy).1.differentiableWithinAt) (fun y hy => (h2 y hy).2) hu (mem_ball_self hη))
  have h4 := (ComplexAnalyticNs6.core_arithmetic_eq_lem_3234 _).1 (ball (a tensorLiouvilleDef_56) ε) (fun w => ψ w - ψ (a tensorLiouvilleDef_56)) a tensorLiouvilleDef_56 isOpen_ball (convex_ball _ _).isPreconnected
    (fun w hw => (hb w hw).1.sub analyticAt_const)
    ⟨P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C (ψ (a tensorLiouvilleDef_56)))), Polynomial.comp_X_add_C_ne_zero_iff.2 hP0, fun w hw => by
      simpa [zmodDef_250, Polynomial.map_comp, Polynomial.eval_comp] using hP1 w (hb w hw).2⟩
    (abs_ne_zero_of_mvpoly_poly_lem_22.ind tensorLiouvilleDef_56 hu₂) ((core_arithmetic_prop_lem_2528.eventually (ball_mem_nhds _ hε)).and h3)
  exact Filter.mem_of_superset (ball_mem_nhds _ hε) fun w hw => sub_eq_zero.1 (h4 w hw)

theorem matrix_linear_exists_lem {V V₁ V₂ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
    [Module ℂ V₂] (p : V →ₗ[ℂ] V₁) (i : V₂ →ₗ[ℂ] V) (h : Function.Injective i) (z : ∀ x, p (i x) = 0) (E : Submodule ℂ V) :
    finrank ℂ (E.map p) + finrank ℂ (E.comap i) ≤ finrank ℂ E := by
  rw [← (p.domRestrict E).finrank_range_add_finrank_ker, LinearMap.range_domRestrict]
  exact Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective (f := (i.submoduleComap E).codRestrict _ fun x => z x)
    fun x y e => Subtype.ext (h (congrArg (·.1.1) e))) _
section
variable {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
def matrixDef_628 : (Matrix p p ℂ × Matrix q q ℂ) →ₗ[ℂ] Matrix (p ⊕ q) (p ⊕ q) ℂ := ⟨⟨fun b => fromBlocks b.1 0 0 b.2,
  fun _ _ => by simp [fromBlocks_add]⟩, fun _ _ => by simp [fromBlocks_smul]⟩
end

variable {g r L M : ℕ} {B : CoreArithmeticNs3622 g} {G : PolynomialRingsNs1390 B r L M}
theorem matrix_linear_eq_lem_4518 (v : ComplexAnalyticNs6.complexAnalyticDef_90 G.polynomial_rings_eq_lem_2166) (b₁ b₂) : ComplexAnalyticNs6.ev v (fromBlocks b₁ 0 0 b₂) = fromBlocks (fromBlocks 0 (MatrixLinearNs2372.MatrixLinearNs1428.ev (sym (v ∘ .inl)) b₁) 0 0) 0 0
    ((1 - B.D.mvpoly_poly_coeff_ne_zero_lem B.D.y₀) * B.D.e2 (-(G.c.B *ᵥ v ∘ .inr)) * b₂ * (B.D.e2 (G.c.B *ᵥ v ∘ .inr) * B.D.mvpoly_poly_coeff_ne_zero_lem B.D.y₀)) := by
  change (1 - fromBlocks _ 0 0 _) * G.WittSubspaceNs282.map _ * _ * G.MatrixLinearNs1262.map _ * fromBlocks _ 0 0 _ = _
  rw [(G.hT v).1, (G.hT v).2, complex_analytic_eq_lem_8, complex_analytic_eq_lem_8, sum_mem_lem_1478, sum_mem_lem_1478, sum_mem_lem_1478, sum_mem_lem_1478, mul_assoc _ (B.D.e2 _) (B.D.mvpoly_poly_coeff_ne_zero_lem _), MatrixLinearNs2372.MatrixLinearNs1428.ev,
    ← fromBlocks_toBlocks b₁]
  simp [fromBlocks_multiply, fromCols_mul_fromBlocks, fromCols_mul_fromRows]

theorem top (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (j : IsAnalyticDetDerivLePred) (en : OptimalSubvarieties.MatrixLinearNs1428.IsPolynomialRingsEqPred1350) (core_arithmetic_le_lem_2090 : IsComplexAnalyticIffPred4) {M' c₀} (Y : OptimalSubvarieties.MatrixLinearNs1428.ComplexAnalyticNs30 g r M' L c₀) {m d1 d2 : Type} [Fintype m]
    [Fintype d1] [Fintype d2] {U : ComplexAnalyticNs6.MatrixLinearNs1134 G.polynomial_rings_eq_lem_2166 (Fin Y.n ⊕ m)} {v₁} {C : ComplexAnalyticNs6.ComplexAnalyticNs122 U v₁} {α ρ} {β : ℂ → d1 ⊕ d2 → ℂ} (hP : ComplexAnalyticNs6.CoreArithmeticNs228 C α ρ β)
    (hU : ∀ v ∈ U.Ω, v ∘ .inl ∈ Y.U.Ω ∧ U.x v ∘ .inl = Y.U.x (v ∘ .inl))
    (hG : ∀ v ∈ C.W, ∃ Z, C.G v = fromBlocks (Y.C.IsPrimeAbsMemPred (v ∘ .inl)) 0 0 Z) : ∃ u ∈ ball 0 ρ, ∃ l, ArtinGaloisNs1668 l (G.IsConvexMeasureExistsPred2 (α u)) ∧
      (∀ᶠ t in 𝓝 u, G.IsConvexMeasureExistsPred2 (α t) ∈ submoduleAbsDef l (G.IsConvexMeasureExistsPred2 (α u))) ∧ finrankDef_12 l (G.IsConvexMeasureExistsPred2 (α u)) + 1 ≤ Fintype.card d1 := by
  classical
  obtain ⟨R⟩ := ComplexAnalyticNs6.core_arithmetic_eq_lem_6926 _ _ _ _ U _ C _ _ β hP
  obtain ⟨X⟩ := ComplexAnalyticNs6.core_arithmetic_eq_lem_990 _ _ _ _ U _ C _ _ β hP R
  obtain ⟨u, hu, S, Γ, 𝔥, E, -, polynomial_rings_iff_lem_290, cn, -, sec, h_step_hyp_7474, lie, polynomial_rings_eq_lem_5700, hE, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := ComplexAnalyticNs6.core_arithmetic_eq_lem_21610 _ _ _ _ U _ C _ _ β hP X
  obtain ⟨can, det, one, -⟩ := ComplexAnalyticNs6.core_arithmetic_eq_lem_10266 _ _ _ _ U _ C _ _ β X
  have polynomial_rings_lt_lem_158 := X.abs_ne_zero_of_mvpoly_poly_lem_22.maps hu
  choose! Z IsConvexMeasureExistsPred82 using hG
  have off : ∀ i k, (∀ A A', fromBlocks A 0 0 A' i k = (0 : ℂ)) → ∀ w ∈ X.D, X.artinGaloisDef_1108 w i k = 0 := fun i k e =>
    (ComplexAnalyticNs6.core_arithmetic_eq_lem_3234 _).1 _ _ β u X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956 X.abs_ne_zero_of_mvpoly_poly_lem_22.conv.isPreconnected (X.convexMeasureDef_704 i k) ⟨X.Q.P (.inr (i, k)), fun z => X.Q.ne
      (zero_dvd_iff.1 (by simpa [z] using X.Q.lc (.inr (i, k)))), fun w hw => (X.mvpoly_poly_exists_lem_76 w hw).2 (.inr (i, k))⟩ (X.abs_ne_zero_of_mvpoly_poly_lem_22.ind u hu)
      (mem_of_superset (X.abs_ne_zero_of_mvpoly_poly_lem_22.isOpen.mem_nhds hu) fun t ht => ⟨X.abs_ne_zero_of_mvpoly_poly_lem_22.maps ht, by
        rw [(X.val t ht).2.2, IsConvexMeasureExistsPred82 _ (hP.mem (X.sub ht)), e]⟩)
  have gb : ∀ w ∈ X.D, X.artinGaloisDef_1108 w = fromBlocks (X.artinGaloisDef_1108 w).toBlocks₁₁ 0 0 (X.artinGaloisDef_1108 w).toBlocks₂₂ := fun w hw => by
    ext (i | i) (k | k)
    exacts [rfl, off _ _ (fun _ _ => rfl) w hw, off _ _ (fun _ _ => rfl) w hw, rfl]
  set c₁ := fun w => 1 * (X.artinGaloisDef_1108 w).toBlocks₁₁ * (Y.C.IsPrimeAbsMemPred (X.s w ∘ .inl))⁻¹
  set c₂ := fun w => (X.artinGaloisDef_1108 w).toBlocks₂₂ * (Z (X.s w))⁻¹
  have IsCoreArithmeticLtPred24 : ∀ w ∈ X.D, X.c w = fromBlocks (c₁ w) 0 0 (c₂ w) := fun w hw => by
    have m := (X.matrix_linear_eventually_lem_18 w hw).1
    rw [ComplexAnalyticNs6.ComplexAnalyticNs64.c, IsConvexMeasureExistsPred82 _ m, det_eq_of_matrix_lem_238 (IsConvexMeasureExistsPred82 _ m ▸ (det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (C.ne _ m).1))
      (C.ne _ m).2)), gb w hw, sum_mem_lem_1478, ← one_mul (toBlocks₁₁ _)]
  have IsNormAbsLtPred : ∀ w ∈ X.D, ∀ i, artinGaloisDef_26 X.c i w = matrixDef_628 (artinGaloisDef_26 c₁ i w, artinGaloisDef_26 c₂ i w) := fun w hw i => by
    rw [artinGaloisDef_26, complex_analytic_eq_of_matrix_lem_34 (mem_of_superset (X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956.mem_nhds hw) IsCoreArithmeticLtPred24), abs_lt_lem_38, IsCoreArithmeticLtPred24 w hw, det_eq_of_matrix_lem_238 (IsCoreArithmeticLtPred24 w hw ▸ det w hw), sum_mem_lem_1478]
    rfl
  obtain ⟨𝔨, rfl, linear_recurrence_eq_lem_500⟩ : ∃ 𝔨, 𝔥 = Submodule.map matrixDef_628 𝔨 ∧ Submodule.span ℂ (Set.range fun i => artinGaloisDef_26 c₁ i (β u)) = 𝔨.map (.fst ℂ _ _) :=
    ⟨Submodule.span ℂ (Set.range fun i => (artinGaloisDef_26 c₁ i (β u), artinGaloisDef_26 c₂ i (β u))), by
      simp only [h_step_hyp_7474, IsNormAbsLtPred _ polynomial_rings_lt_lem_158, Submodule.map_span, ← Set.range_comp]; exact ⟨rfl, rfl⟩⟩
  have linear_recurrence_eq_lem_320 : ∀ b, matrixDef_628 b ∈ 𝔨.map matrixDef_628 → b.1 ∈ 𝔨.map (.fst ℂ _ _) := fun b ⟨b', h1, h2⟩ => ⟨b', h1, (fromBlocks_inj.1 h2).1⟩
  obtain ⟨S₁, Γ₁, 𝔩, 𝔫, -, mon, h_step_hyp_37506, md₁⟩ := en g r _ _ Y.U _ Y.C ⟨fun i => X.Q.P (Sum.map .inl (Prod.map .inl .inl) i), X.Q.h, X.Q.ne,
    fun _ => X.Q.lc _, fun _ => X.Q.sep _⟩ X.D (β u) (fun w => X.s w ∘ .inl) (fun w => (X.artinGaloisDef_1108 w).toBlocks₁₁) 1 Y.mu Y.full
    ⟨⟨X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956, X.abs_ne_zero_of_mvpoly_poly_lem_22.conv, polynomial_rings_lt_lem_158⟩, ⟨fun w hw => (polynomial_rings_eq_lem_1000 _ _).comp (X.card_ne_zero_of_mvpoly_poly_lem w hw), fun i k => X.convexMeasureDef_704 _ _⟩, fun w hw =>
      ⟨⟨(X.mvpoly_poly_exists_lem_76 w hw).1, (hU _ (C.sub (X.matrix_linear_eventually_lem_18 w hw).1)).1, fun i => by
        have := (X.mvpoly_poly_exists_lem_76 w hw).2 (Sum.map .inl (Prod.map .inl .inl) i)
        rw [← (ComplexAnalyticNs6.core_arithmetic_eq_lem_21706 _ _ _ _ U _ C _ _ β hP X w hw).1] at this
        rw [← (hU _ (C.sub (X.matrix_linear_eventually_lem_18 w hw).1)).2]
        cases i <;> exact this⟩, left_ne_zero_of_mul ((det_fromBlocks_zero₂₁ _ _ _).symm.trans_ne (gb w hw ▸ (X.matrix_linear_eventually_lem_18 w hw).2.1))⟩, by
      rw [one_mul, (X.val u hu).2.2, IsConvexMeasureExistsPred82 _ (hP.mem (X.sub hu)), X.val_prod_le_lem u hu]; rfl⟩
    (schemes_curves_eq_lem_1218 X.abs_ne_zero_of_mvpoly_poly_lem_22 (fun i k => (can (.inl i) (.inl k)).congr X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956 fun w hw => congrFun (congrFun (IsCoreArithmeticLtPred24 w hw) (.inl i)) (.inl k))
      (fun t ht => (fromBlocks_inj.1 ((IsCoreArithmeticLtPred24 _ (X.abs_ne_zero_of_mvpoly_poly_lem_22.maps ht)).symm.trans ((one t ht).trans fromBlocks_one.symm))).1) hu)
    (linear_recurrence_eq_lem_500 ▸ by
      rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
      refine linear_recurrence_eq_lem_320 (b * b' - b' * b) ?_
      rw [map_sub, show matrixDef_628 (b * b') = matrixDef_628 b * matrixDef_628 b' from (sum_mem_lem_1478 _ _ _ _).symm,
        show matrixDef_628 (b' * b) = matrixDef_628 b' * matrixDef_628 b from (sum_mem_lem_1478 _ _ _ _).symm]
      exact lie _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩) fun w hw i => linear_recurrence_eq_lem_500.ge (linear_recurrence_eq_lem_320 _ (IsNormAbsLtPred w hw i ▸ (sec w hw).2 i))
  obtain ⟨V, v1, v2⟩ := matrix_linear_mem_of_mvpoly_poly_lem_126 a x j G polynomial_rings_iff_lem_290 cn lie polynomial_rings_eq_lem_5700 fun _ ⟨b, _, e⟩ => ⟨_, _, e.symm⟩
  have s1 : ∀ t ∈ X.Δ, (G.IsConvexMeasureExistsPred2 (α t)).1 ∈ (fun p => sym p.2.1) '' S₁ := fun t ht =>
    ⟨_, h_step_hyp_37506 _ (X.abs_ne_zero_of_mvpoly_poly_lem_22.maps ht), congrArg (fun v => sym (v ∘ Sum.inl)) (X.val_prod_le_lem t ht)⟩
  obtain ⟨n1, polynomial_rings_not_lem_24, -⟩ := mon.matrix_linear_prop_lem_2132 _ (s1 u hu)
  obtain ⟨convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := v1 _ (sec _ polynomial_rings_lt_lem_158).1
  simp only [X.val_prod_le_lem u hu] at convexMeasureDef_106 polynomial_rings_le_lem_1608 md₁
  let ι : IsPolynomialRingsEqPred490 B.D.n ℚ →ₗ[ℚ] IsPolynomialRingsEqPred490 B.E.n ℚ := LinearMap.funLeft ℚ ℚ B.e.symm ∘ₗ (LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ).symm.toLinearMap ∘ₗ .inr _ _ _
  obtain ⟨p1, p2⟩ := core_arithmetic_le_lem_2090 g r B (𝔩, V) _ (V.comap ι) ⟨n1, convexMeasureDef_106⟩ fun _ => Iff.rfl
  obtain ⟨k, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736⟩ := (x.val_fld_3346 _ _ _).1 p1
  have matrix_linear_eq_lem_10522 := ((x.val_fld_3436 _ _ _ p1).2.1 k matrix_linear_le_lem_512.1 core_arithmetic_iff_lem_736.ge).1
  refine ⟨u, X.sub hu, (𝔩, V), ⟨n1, convexMeasureDef_106⟩, mem_of_superset (X.abs_ne_zero_of_mvpoly_poly_lem_22.isOpen.mem_nhds hu) fun t ht =>
    ⟨polynomial_rings_not_lem_24 (s1 t ht), X.val_prod_le_lem t ht ▸ polynomial_rings_le_lem_1608 _ (sec _ (X.abs_ne_zero_of_mvpoly_poly_lem_22.maps ht)).1⟩, ?_⟩
  let π : ComplexAnalyticNs6.AbelianHeightsNs14 G.polynomial_rings_eq_lem_2166 ℂ →ₗ[ℂ] ArtinGaloisNs1088 (g + r) := ⟨⟨fun b => b.toBlocks₁₁.toBlocks₁₂, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have q0 := matrix_linear_exists_lem π (matrixDef_628 ∘ₗ .inr ℂ _ _) (fun _ _ e => (fromBlocks_inj.1 e).2.2.2) (fun _ => rfl) E
  have witt_subspace_eq_lem_336 := md₁ (E.map π) fun _ h => (linear_recurrence_eq_lem_500.le h).elim fun b hb => ⟨_, matrix_linear_eq_of_mvpoly_poly_lem_12 _ ⟨b, hb.1, rfl⟩, hb.2 ▸ congrArg π (matrix_linear_eq_lem_4518 _ b.1 b.2)⟩
  obtain ⟨core_arithmetic_le_lem_1694, y2⟩ := G.c.bij.1 _ (U.schemes_curves_eq_lem_3268 1 (one_mem _) _ (C.sub (hP.mem (X.sub hu)))).2
  obtain ⟨a1, -, -, -, -, -, a2⟩ := x.hc _ B.D.L _ B.D.mem
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := a1.surjOn core_arithmetic_le_lem_1694
  obtain ⟨polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := (x.coe B.D _ (mem_connectedComponentIn B.D.mem)).2.2 b mvpoly_poly_eq_lem_1986
  have core_arithmetic_le_lem_4402 := (G.c.bij.2 _ core_arithmetic_le_lem_1694).2.2
  rw [polynomial_rings_eq_lem_4406] at polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690
  rw [y2, polynomial_rings_eq_lem_3516] at core_arithmetic_le_lem_4402
  have core_arithmetic_exists_lem_182 := ComplexAnalyticNs6.CoreArithmeticNs2580.finrank_submodule_le_lem_26 B.D k (G.IsConvexMeasureExistsPred2 (α u)).2 _ _ (E.comap (matrixDef_628 ∘ₗ .inr ℂ _ _)) (fun z hz => by
    have := matrix_linear_eq_of_mvpoly_poly_lem_12 _ (v2 k ((x.val_fld_3346 _ _ _).2 matrix_linear_le_lem_512).2.1 core_arithmetic_ne_zero_lem_70 z hz)
    rwa [matrix_linear_eq_lem_4518, MatrixLinearNs2372.MatrixLinearNs1428.ev, Matrix.mul_zero, Matrix.zero_mul, fromBlocks_zero] at this) fun z hz h0 =>
      ComplexAnalyticNs6.CoreArithmeticNs2580.finrank_inj_card_eq_lem B.D (core_arithmetic_le_lem_4402 ▸ (a2 b mvpoly_poly_eq_lem_1986).1.2) (core_arithmetic_le_lem_4402 ▸ polynomial_rings_exists_lem_690) (ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_zero_lem_140 B.D.mem (by
        rw [← G.c.op.2.2.2.2, ← mulVec_mulVec]; exact ComplexAnalyticNs6.WittSubspaceNs1056.core_arithmetic_eq_lem_19226 B.D.mem _)) hz ((mul_assoc _ _ _).trans h0)
  exact (Nat.succ_le_succ (p2.trans ((add_le_add witt_subspace_eq_lem_336 (matrix_linear_eq_lem_10522.trans core_arithmetic_exists_lem_182)).trans q0))).trans hE

theorem complex_analytic_eq_lem_888 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (j : IsAnalyticDetDerivLePred) (atlas : OptimalSubvarieties.MatrixLinearNs1428.IsComplexAnalyticExistsPred46) (en : OptimalSubvarieties.MatrixLinearNs1428.IsPolynomialRingsEqPred1350) (l1 : IsFinrankIffPred4) (core_arithmetic_le_lem_1308 : IsAnalyticEventuallyPred) (core_arithmetic_le_lem_2090 : IsComplexAnalyticIffPred4) (complex_analytic_eq_lem_214 : IsWittSubspaceExistsPred196) : IsArtinGaloisExistsPred542 := by
  classical
  intro g
  obtain ⟨M₀, prop_fld_1538, core_arithmetic_eq_of_matrix_lem_476⟩ := atlas g
  refine ⟨M₀, prop_fld_1538, fun M hM hd h3 r B κ _ θ 𝒯 hB z c₀ ⟨⟨h_step_hyp_59470, m₁⟩, h_step_hyp_3168, m₂, t₁, ht₁, ne⟩ h0 => ?_⟩
  obtain ⟨L, -, -, 𝒞, -, polynomial_rings_iff_lem_290⟩ := core_arithmetic_eq_of_matrix_lem_476 M hM hd r c₀.1
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have IsMatrixSumEqPred2 : ∀ t ∈ ball (0 : ℂ) 1, sym (mvpolyPolySuppDef_10 (z t).1) = (z t).1 := fun t ht => MatrixLinearNs2372.MatrixLinearNs1428.matrix_eq_lem_2478 (m₁ t ht).1
  obtain ⟨Y, -, hY⟩ := polynomial_rings_iff_lem_290 (mvpolyPolySuppDef_10 (z 0).1) ((congrArg (· ∈ OptimalSubvarieties.absDef_574 g r) (IsMatrixSumEqPred2 0 hz)).mpr (m₁ 0 hz))
    ((IsMatrixSumEqPred2 0 hz).symm ▸ left_ne_zero_of_mul (h0 0 hz))
  obtain ⟨G, U, v₁, C, e₁, -, -, -, hU, f₂, f₁, hG⟩ := complex_analytic_eq_lem_214 g r L M M B _ Y κ θ 𝒯 c₀.2 hM h3 hB _ ⟨m₁ 0 hz, m₂ 0 hz⟩ hY
    (right_ne_zero_of_mul (h0 0 hz))
  have norm_exists_lem_166 := fun t ht => G.c.bij.2 _ (m₂ t ht)
  let α : ℂ → ComplexAnalyticNs6.complexAnalyticDef_90 G.polynomial_rings_eq_lem_2166 := fun t => Sum.elim (mvpolyPolySuppDef_10 (z t).1) (G.c.cd (z t).2)
  have pa : ∀ t ∈ ball (0 : ℂ) 1, G.IsConvexMeasureExistsPred2 (α t) = z t := fun t ht => Prod.ext (IsMatrixSumEqPred2 t ht) (norm_exists_lem_166 t ht).2.1
  obtain rfl : v₁ = α 0 := (Sum.elim_comp_inl_inr v₁).symm.trans (congrArg₂ Sum.elim
    ((MatrixLinearNs2372.MatrixLinearNs1428.core_arithmetic_eq_lem_766 _).symm.trans (congrArg (mvpolyPolySuppDef_10 ·.1) e₁))
    ((G.c.bij.1 _ (U.schemes_curves_eq_lem_3268 1 (one_mem _) _ (C.sub C.mem)).2).2.symm.trans (congrArg (G.c.cd ·.2) e₁)))
  obtain ⟨A, hA⟩ := G.c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 G.c.op.2.2.2.1)
  have lin : ∀ p, ∃ P : MvPolynomial _ ℂ, ∀ t ∈ ball (0 : ℂ) 1, α t p = MvPolynomial.eval (diff_deriv_eq_lem (z t)) P := by
    rintro (p | p)
    · exact ⟨.X (.inl p.1), fun t _ => (MvPolynomial.eval_X (f := diff_deriv_eq_lem (z t)) (Sum.inl p.1)).symm⟩
    · refine ⟨∑ i, .C (LinearMap.toMatrix' A p i) * .X (.inr i), fun t ht => (congrFun (LinearMap.congr_fun hA _) p).symm.trans ?_⟩
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, diff_deriv_eq_lem, Sum.elim_inr, ← (norm_exists_lem_166 t ht).2.2]
      exact congrFun (LinearMap.toMatrix'_mulVec A _).symm p
  have artin_galois_prop_lem_1672 : MatrixLinearNs2372.ComplexAnalyticNs154 fun t => diff_deriv_eq_lem (z t) := fun p => p.rec h_step_hyp_59470 h_step_hyp_3168
  have matrix_linear_eq_lem_6810 := fun p => (artin_galois_prop_lem_1672 p).analyticOnNhd isOpen_ball
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht => analyticAt_pi_iff.2 fun p => (lin p).elim fun P e =>
    AnalyticOnNhd.congr isOpen_ball (fun t ht => AnalyticAt.aeval_mvPolynomial (matrix_linear_eq_lem_6810 · t ht) P) (fun t ht => (e t ht).symm) t ht
  obtain ⟨s, t, ρ, β, hP, ind⟩ := ComplexAnalyticNs6.core_arithmetic_eq_lem_5478 _ _ U α C (han 0 hz) fun h => ne ((pa _ ht₁).symm.trans ((congrArg G.IsConvexMeasureExistsPred2
    (han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht₁)).trans e₁))
  have artin_galois_le_lem_2234 : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have p0 := lt_min hP.pos one_pos
  obtain ⟨u, hu, l, n1, polynomial_rings_not_lem_24, convexMeasureDef_106⟩ := top a x j en core_arithmetic_le_lem_2090 Y (ρ := min ρ 1) ⟨p0, hP.analytic_fld_2.mono artin_galois_le_lem_2234, hP.mem.mono_left artin_galois_le_lem_2234, hP.sum_eq_of_diff_lem.mono artin_galois_le_lem_2234, fun Q h =>
    (ComplexAnalyticNs6.core_arithmetic_eq_lem_3234 _).2 _ β (convex_ball _ _).isPreconnected hP.sum_eq_of_diff_lem hP.ind 0 (mem_ball_self hP.pos) Q
      (mem_of_superset (ball_mem_nhds 0 p0) h), hP.ne, fun p => (hP.prop_fld_2358 p).imp fun _ x => ⟨x.1, fun w h => x.2 w (artin_galois_le_lem_2234 h)⟩,
    fun p => (hP.abs_eq_lem_1334 p).imp fun _ x => ⟨x.1, fun w h => x.2 w (artin_galois_le_lem_2234 h)⟩,
    fun i j => (hP.prop_fld_2276 i j).imp fun _ x => ⟨x.1, fun w h => x.2 w (artin_galois_le_lem_2234 h)⟩⟩ (fun v h => ⟨(hU v h).1, (hU v h).2.1⟩) hG
  replace hu := ball_subset_ball (min_le_right _ _) hu
  let ev : (Unit → ℂ) →L[ℂ] ℂ := .proj ()
  obtain ⟨_, rfl, polynomial_rings_le_lem_1608⟩ := core_arithmetic_le_lem_1308 g r B Unit (ev ⁻¹' ball 0 1) (fun w => z (ev w)) {submoduleAbsDef l (G.IsConvexMeasureExistsPred2 (α u))} (isOpen_ball.preimage ev.continuous)
    (((convex_ball _ _).linear_preimage (ev.restrictScalars ℝ).toLinearMap).isConnected ⟨0, hz⟩)
    (fun w hw => (AnalyticAt.pi (matrix_linear_eq_lem_6810 · _ hw)).comp (ev.analyticAt w)) (Set.image_subset_iff.2 fun w hw => ⟨m₁ _ hw, m₂ _ hw⟩)
    (Set.countable_singleton _) (fun _ e => ⟨l, _, n1, e⟩) ⟨fun _ => u, hu, ((ev.continuous.tendsto fun _ => u).eventually
      (polynomial_rings_not_lem_24.and (isOpen_ball.mem_nhds hu))).mono fun t ht => ⟨_, rfl, pa _ ht.2 ▸ ht.1⟩⟩
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, -⟩ := (((l1 g r B).2 l _).2 n1).2.2.1 (z 0) (polynomial_rings_le_lem_1608 ⟨0, hz, rfl⟩)
  refine ⟨l, linear_recurrence_eq_lem_486, fun t ht => linear_recurrence_eq_lem_500.ge (polynomial_rings_le_lem_1608 ⟨fun _ => t, ht, rfl⟩), fun a' b ha hb => ?_⟩
  have : ∀ p, ∃ k, ∀ v ∈ U.Ω, U.x v (C.f p) = MatrixLinearNs2372.F.linear_recurrence_le_lem (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) c₀ (G.IsConvexMeasureExistsPred2 v) k := by
    rintro (p | p)
    · obtain ⟨k, e⟩ := Y.cf p
      refine ⟨(k, c₀.2), fun v h => ?_⟩
      rw [f₁, e]
      exact (congrFun (hU v h).2.1 _).trans (((Y.rat _ (hU v h).1).2 k).trans (mul_div_mul_right _ _ (hU v h).2.2.1).symm)
    · obtain ⟨k, e⟩ := f₂ p
      refine ⟨(c₀.1, k), fun v h => ?_⟩
      rw [e]
      exact ((hU v h).2.2.2 k).trans (mul_div_mul_left _ _ (Y.rat _ (hU v h).1).1).symm
  choose f hf using this
  have matrix_linear_ne_zero_lem_490 : IsMvpolyPolyEventuallyPred6 0 fun u (i : s) => Sum.elim (α u) (fun p => MatrixLinearNs2372.F.linear_recurrence_le_lem (artin_galois_exists_lem_240 (OptimalSubvarieties.co M) θ) c₀ (z u) (f p)) i.1 := fun P hP' => by
    refine ind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    simpa only [hf _ _ (C.sub (hP.mem h2)), pa u h3] using h1
  have h1 := card_le_lem_864 s _ matrix_linear_ne_zero_lem_490 (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _
    ((a.G.f.val_fld_4174 _ _ a' _ α artin_galois_prop_lem_1672 (fun p t ht => (analyticAt_pi_iff.1 (han t ht) p).differentiableAt.differentiableWithinAt) ha).2
      fun p => (lin p).elim fun P e => ⟨Polynomial.X - Polynomial.C P, ⟨0, hz, ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩,
        fun t ht => by simp [e t ht]⟩) (by
    rintro (p | p) hp
    · exact ⟨p, fun u _ => rfl⟩
    · simp at hp)
  have h2 := card_le_lem_864 s _ matrix_linear_ne_zero_lem_490 (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  rw [Fintype.card_coe] at convexMeasureDef_106
  omega

theorem complex_analytic_eq_lem_408 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (j : IsAnalyticDetDerivLePred) : IsMatrixLinearEqPred1688 := fun atlas en _ _ _ _ l1 core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090 complex_analytic_eq_lem_214 _ => complex_analytic_eq_lem_888 a x j atlas en l1 core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090 complex_analytic_eq_lem_214
end MixedShimura.A
