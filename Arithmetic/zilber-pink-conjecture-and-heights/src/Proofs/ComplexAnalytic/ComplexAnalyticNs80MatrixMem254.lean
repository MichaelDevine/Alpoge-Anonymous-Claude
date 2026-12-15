import Proofs.MatrixLinear.MatrixLinearNs984MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs80
open Matrix Complex Filter Topology Metric MatrixLinearNs642.B PureShimura.ComplexAnalyticNs6.WittSubspaceNs1056 PureShimura.ComplexAnalyticNs6.ConvexMeasureNs1628 PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs144 PureShimura.ComplexAnalyticNs6.MatrixLinearNs984 MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428

variable {n : ℕ} {L : MatrixMatrixSumStruct n}

lemma matrix_mem_lem_254 {y : IsPolynomialRingsEqPred490 n ℝ} (h : y ∈ matrix_linear_nonempty_lem_12 L) : (1 + (2 : ℝ) • ad L ℝ y ^ 2) * ad L ℝ y = -ad L ℝ y := by
  rw [add_mul, one_mul, Matrix.smul_mul, ← pow_succ, h.1]
  module
lemma complex_analytic_eq_lem_370 {y : IsPolynomialRingsEqPred490 n ℝ} (h : y ∈ matrix_linear_nonempty_lem_12 L) : (1 + (2 : ℝ) • ad L ℝ y ^ 2) * (1 + (2 : ℝ) • ad L ℝ y ^ 2) = 1 := by
  have e : (1 + (2 : ℝ) • ad L ℝ y ^ 2) * ad L ℝ y ^ 2 = -ad L ℝ y ^ 2 :=
    (congrArg _ (pow_two _)).trans (by rw [← mul_assoc, matrix_mem_lem_254 h, neg_mul, pow_two])
  rw [mul_add, mul_one, Matrix.mul_smul, e, smul_neg, add_neg_cancel_right]

lemma convexMeasureDef_116 (L : MatrixMatrixSumStruct n) (P Q : CoreArithmeticNs1920 n ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (y : IsPolynomialRingsEqPred490 n ℝ) (i j : Fin n),
    |(P * (1 + (2 : ℝ) • ad L ℝ y ^ 2) * Q : CoreArithmeticNs1920 n ℝ) i j| ≤ C * (1 + ‖y‖ ^ 2) := by
  obtain ⟨C, C0, h⟩ := matrix_linear_eq_lem_10708 (W := Fin n → Fin n → ℝ) (((LinearMap.mul ℝ (CoreArithmeticNs1920 n ℝ)).compl₁₂
    (LinearMap.mulLeft ℝ P ∘ₗ matrixDef_478 L ℝ) (LinearMap.mulRight ℝ Q ∘ₗ matrixDef_478 L ℝ)).compr₂ (ofLinearEquiv ℝ).symm.toLinearMap)
  have en : ∀ (M : CoreArithmeticNs1920 n ℝ) i j, |M i j| ≤ ‖of.symm M‖ := fun M i j =>
    (norm_le_pi_norm (of.symm M i) j).trans (norm_le_pi_norm (of.symm M) i)
  refine ⟨‖of.symm (P * Q)‖ + 2 * C, by positivity, fun y i j => ?_⟩
  have a := (en (P * ad L ℝ y * (ad L ℝ y * Q)) i j).trans (h y y)
  have b := en (P * Q) i j
  rw [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, pow_two, ← mul_assoc, mul_assoc _ _ Q,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  nlinarith [mul_nonneg (norm_nonneg (of.symm (P * Q))) (sq_nonneg ‖y‖)]

theorem matrix_linear_eq_lem_1488 (u1 : PolynomialRingsNs994) : IsMatrixLinearEqPred66 := by
  intro matrix_linear_eq_lem_7046 D c M a ρ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_2166
  have abs_le_lem_1766 : ∀ v ∈ c.Ω, ComplexAnalyticNs176 ℝ (fun v => ad D.L ℝ (c.pt v)) v := fun v h => .ad D.L (c.matrix_linear_eq_lem_6810.1 v h)
  have dl : ∀ (Λ : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] CoreArithmeticNs1920 D.n ℝ), ∀ v ∈ c.Ω, ∀ w,
      convexMeasureDef_96 ℝ (fun v => Λ (c.pt v)) v w = Λ (fderiv ℝ c.pt v w) := fun Λ v h w => Matrix.ext fun i j =>
    congrArg (· w) ((LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ Λ)).hasFDerivAt.comp v
      (c.matrix_linear_eq_lem_6810.1 v h).differentiableAt.hasFDerivAt).fderiv
  refine ⟨⟨ρ, fun v => (2 : ℝ) • ad D.L ℝ (c.pt v), fun v => D.exp_norm_exists_lem_6 (c.pt v), ⟨fun i j v h => (abs_le_lem_1766 v h).smul 2 i j,
    fun i j v h => ((ComplexAnalyticNs176.const _).mul ((ComplexAnalyticNs176.const 1).add ((abs_le_lem_1766 v h).cont_measurable_norm_eq_lem.smul 2))).mvpoly_poly_eq_lem_14 i j⟩,
    fun v h => ⟨(core_arithmetic_mem_lem_1270 (c.bij.1 v h).1).2, fun w => ?_⟩, fun γ v h => ?_, fun β hβ m => ?_⟩,
    fun γ => (polynomial_rings_eq_lem_2166.1 γ 0).2, fun _ => rfl⟩
  · have y := core_arithmetic_mem_lem_1270 (c.bij.1 v h).1
    have p : fderiv ℝ c.pt v w ∈ Lie.pp D.L (c.pt v) := ideal_prime_iff_lem.2 (by
      have := c.cr v h (I • w)
      rwa [c.cr v h w, mulVec_neg, neg_neg, smul_smul, I_mul_I, neg_one_smul, map_neg, eq_comm] at this)
    have e1 := ((u1 ℝ _ c.Ω).1 _ _ _ (fun v => ((-2 : ℝ) • matrix_linear_mem_lem_2370 D.L ℝ) * ad D.L ℝ (c.pt v)) (fun v => ad D.L ℝ (c.pt v))
      (fun i j v h => (ComplexAnalyticNs176.const _).mul (abs_le_lem_1766 v h) i j) fun i j v h => abs_le_lem_1766 v h i j).2 v h w
    rw [show convexMeasureDef_96 ℝ (fun v => ad D.L ℝ (c.pt v)) v w = ad D.L ℝ _ from dl (matrixDef_478 D.L ℝ) v h w,
      show convexMeasureDef_96 ℝ (fun v => ((-2 : ℝ) • matrix_linear_mem_lem_2370 D.L ℝ) * ad D.L ℝ (c.pt v)) v w = ((-2 : ℝ) • matrix_linear_mem_lem_2370 D.L ℝ) * ad D.L ℝ _ from
        dl (LinearMap.mulLeft ℝ _ ∘ₗ matrixDef_478 D.L ℝ) v h w] at e1
    have e2 : convexMeasureDef_96 ℝ (fun v => D.exp_norm_exists_lem_6 (c.pt v)) v w =
        convexMeasureDef_96 ℝ (fun v => ((-2 : ℝ) • matrix_linear_mem_lem_2370 D.L ℝ) * ad D.L ℝ (c.pt v) * ad D.L ℝ (c.pt v)) v w := by
      rw [show (fun v => D.exp_norm_exists_lem_6 (c.pt v)) = fun v => -matrix_linear_mem_lem_2370 D.L ℝ + ((-2 : ℝ) • matrix_linear_mem_lem_2370 D.L ℝ) * ad D.L ℝ (c.pt v) *
        ad D.L ℝ (c.pt v) from funext fun v => by
          rw [PolynomialRingsNs280.exp_norm_exists_lem_6, mul_add, mul_one, Matrix.mul_smul, pow_two, mul_assoc, Matrix.smul_mul, neg_add, neg_smul]]
      exact Matrix.ext fun i j => DFunLike.congr_fun (fderiv_const_add (𝕜 := ℝ) (x := v) (f := fun v =>
        ((-2 : ℝ) • matrix_linear_mem_lem_2370 D.L ℝ * ad D.L ℝ (c.pt v) * ad D.L ℝ (c.pt v) : CoreArithmeticNs1920 D.n ℝ) i j) ((-matrix_linear_mem_lem_2370 D.L ℝ) i j)) w
    have matrix_linear_eq_lem_9940 : convexMeasureDef_96 ℝ (fun v => (2 : ℝ) • ad D.L ℝ (c.pt v)) v (I • w) = (2 : ℝ) • matrixDef_478 D.L ℝ _ :=
      dl ((2 : ℝ) • matrixDef_478 D.L ℝ) v h (I • w)
    refine (e2.trans e1).trans (Eq.trans ?_ (congrArg (D.exp_norm_exists_lem_6 (c.pt v) * ·) matrix_linear_eq_lem_9940).symm)
    rw [c.cr v h, map_neg, ← matrix_linear_eq_lem_13338, matrix_linear_eq_lem_4996, PolynomialRingsNs280.exp_norm_exists_lem_6, Matrix.mul_smul, neg_mul_neg, mul_assoc (matrix_linear_mem_lem_2370 D.L ℝ), mul_sub,
      ← mul_assoc _ (ad D.L ℝ (c.pt v)), matrix_mem_lem_254 y, ← mul_assoc _ (ad D.L ℝ (fderiv ℝ c.pt v w)), core_arithmetic_eq_lem_19686 y p, neg_mul (_ * _),
      mul_assoc (ad D.L ℝ (fderiv ℝ c.pt v w)), matrix_mem_lem_254 y]
    simp only [mul_sub, mul_neg, neg_mul, Matrix.smul_mul, mul_assoc]
    module
  · have g := combinatorics_graph_le_lem_676 γ.2
    rw [complex_analytic_eq_lem_334 γ h]
    change (card_iff_lem_18 (ρ γ))ᵀ * D.exp_norm_exists_lem_6 (c.pt (a γ v)) * card_iff_lem_18 (ρ γ) = D.exp_norm_exists_lem_6 (c.pt v)
    rw [(polynomial_rings_eq_lem_2166.1 γ v).1, (polynomial_rings_eq_lem_2166.1 γ v).2, (c.bij.2 _ (polynomial_rings_mem_lem_578 g (c.bij.1 v h).1)).2.1]
    change (artinGaloisDef_1108 ℝ γ.1)ᵀ * -(matrix_linear_mem_lem_2370 D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ (artinGaloisDef_1108 ℝ γ.1 *ᵥ c.pt v) ^ 2)) * artinGaloisDef_1108 ℝ γ.1 = _
    rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (artinGaloisDef_1108 ℝ γ.1), add_mul, Matrix.smul_mul,
      ← (SemiconjBy.pow_right (matrix_linear_eq_lem_11240 g (c.pt v)) 2).eq, one_mul, mul_add, Matrix.mul_smul, ← mul_assoc, det_ne_zero_lem_166 g, PolynomialRingsNs280.exp_norm_exists_lem_6,
      mul_add, mul_one, Matrix.mul_smul]
  · obtain ⟨C, k, h⟩ := matrix_linear_eq_lem_7046 D (fun u => c.pt (β u)) (fun u hu => (c.bij.1 _ (m hu)).1)
      (AnalyticOnNhd.congr val_lt_lem_294 (fun u hu => (matrix_linear_prop_of_mvpoly_poly_lem_16 c.B.mulVecLin _).comp (hβ u hu)) fun u hu => (matrix_linear_eq_lem_13114 c (m hu)).symm)
    obtain ⟨A, PolynomialRingsNs498, hA⟩ := convexMeasureDef_116 D.L (-matrix_linear_mem_lem_2370 D.L ℝ) 1
    obtain ⟨B, constantZero, hB⟩ := convexMeasureDef_116 D.L (-1) (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹
    refine ⟨(A + B) * (1 + C ^ 2), k * 2, fun u hu i j => ?_⟩
    have y := core_arithmetic_mem_lem_1270 (c.bij.1 _ (m hu)).1
    have b : 1 + ‖c.pt (β u)‖ ^ 2 ≤ (1 + C ^ 2) * ackermannBound u ^ (k * 2) := by
      rw [add_mul, one_mul, pow_mul, ← mul_pow]
      exact add_le_add (one_le_pow₀ (one_le_pow₀ (matrix_linear_le_lem_14 hu))) (pow_le_pow_left₀ (norm_nonneg _) (h u hu) 2)
    change |D.exp_norm_exists_lem_6 (c.pt (β u)) i j| ≤ _ ∧ |(D.exp_norm_exists_lem_6 (c.pt (β u)))⁻¹ i j| ≤ _
    rw [inv_eq_left_inv (B := -1 * (1 + (2 : ℝ) • ad D.L ℝ (c.pt (β u)) ^ 2) * (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹) (by
      rw [PolynomialRingsNs280.exp_norm_exists_lem_6, neg_one_mul, neg_mul, neg_mul_neg, mul_assoc, nonsing_inv_mul_cancel_left _ _ (det_ne_zero_lem_14 D.mem).isUnit,
        complex_analytic_eq_lem_370 y]), PolynomialRingsNs280.exp_norm_exists_lem_6, ← neg_mul, ← mul_one (-matrix_linear_mem_lem_2370 D.L ℝ * _), mul_assoc (A + B)]
    exact ⟨(hA _ i j).trans (mul_le_mul (by linarith) b (by positivity) (by positivity)),
      (hB _ i j).trans (mul_le_mul (by linarith) b (by positivity) (by positivity))⟩

variable {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ}

lemma matrix_linear_mem_lem_1070 (h : ∀ u ∈ U, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 u ∈ matrixLinearDef_666 U) : ∀ u ∈ matrixLinearDef_666 U, ad D.L ℝ y *ᵥ u ∈ matrixLinearDef_666 U := fun _ hu =>
  (Submodule.span_le (p := (matrixLinearDef_666 U).comap (ad D.L ℝ y).mulVecLin)).2 (by rintro _ ⟨u, hu, rfl⟩; exact h u hu) hu

lemma complex_analytic_mem_lem_24 (h : D.ArtinGaloisNs1668 U y) (hx : x ∈ D.submoduleAbsDef U y) : D.ArtinGaloisNs1668 U x := ⟨hx.1, h.2.1, fun u hu => by
  have : ad D.L ℝ (matrix_linear_prop_of_prime_lem_26 u) *ᵥ (x - y) ∈ matrixLinearDef_666 U := matrix_linear_mem_lem_1070 (fun w hw => Submodule.subset_span ⟨_, h.2.1 u hu w hw, funext fun i => by
    simp [matrix_linear_prop_of_prime_lem_26, ad, mulVec, dotProduct, Matrix.sum_apply]⟩) _ hx.2
  rw [mulVec_sub, matrix_eq_lem_1910 _ x, matrix_eq_lem_1910 _ y] at this
  simpa using sub_mem (h.2.2 u hu) this⟩

lemma finrank_submodule_le_lem_26 (hy : y ∈ D.X) (h : D.ArtinGaloisNs1668 U x) : D.finrankDef_12 U y ≤ D.finrankDef_12 U x := by
  refine Nat.div_le_div_right (LinearMap.finrank_le_finrank_of_injective (f := (ad D.L ℝ x).mulVecLin.restrict
    (p := matrixLinearDef_666 U ⊓ D.pp y) (q := matrixLinearDef_666 U ⊓ D.pp x) fun u hu => ⟨matrix_linear_mem_lem_1070 h.2.2 u hu.1, u, rfl⟩)
    ((injective_iff_map_eq_zero _).2 fun ⟨u, _, w, e⟩ z => Subtype.ext (by_contra fun (u0 : u ≠ 0) => ?_)))
  have z : ad D.L ℝ x *ᵥ u = 0 := congrArg Subtype.val z
  have a : 0 < u ⬝ᵥ _ *ᵥ u := (core_arithmetic_mem_lem_1270 h.1).2.dotProduct_mulVec_pos u0
  have b : 0 < u ⬝ᵥ _ *ᵥ u := (core_arithmetic_mem_lem_1270 hy).2.dotProduct_mulVec_pos u0
  have t : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ u = -u := by
    rw [← e, mulVecLin_apply, mulVec_mulVec, matrix_mem_lem_254 (core_arithmetic_mem_lem_1270 hy), neg_mulVec]
  rw [neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, z, mulVec_zero, smul_zero,
    add_zero, dotProduct_neg] at a
  rw [neg_mulVec, ← mulVec_mulVec, t, mulVec_neg, neg_neg] at b
  linarith

theorem det_prop_of_matrix_card_lem_6 (norm_exists_lem_134 : IsDiffExistsPred10) : IsMatrixLinearEventuallyPred6 := by
  intro D U y t₀ abs_ne_zero_of_mvpoly_poly_lem_22 h₀ matrix_linear_prop_lem_2132 ev
  obtain ⟨c, -⟩ := norm_exists_lem_134 D
  obtain ⟨F, -, hF⟩ := left c
  have a1 := (differentiableOn_pi.2 abs_ne_zero_of_mvpoly_poly_lem_22.1).analyticOnNhd isOpen_ball
  have a2 : AnalyticOnNhd ℝ y (ball 0 1) := AnalyticOnNhd.congr isOpen_ball
    (fun t ht => (c.matrix_linear_eq_lem_6810.1 _ (c.bij.2 _ (abs_ne_zero_of_mvpoly_poly_lem_22.2.1 t ht)).1).comp_of_eq ((matrix_linear_prop_of_mvpoly_poly_lem_16 F _).comp (a1 t ht)).restrictScalars
      (hF _ (abs_ne_zero_of_mvpoly_poly_lem_22.2.1 t ht))) fun t ht => (congrArg c.pt (hF _ (abs_ne_zero_of_mvpoly_poly_lem_22.2.1 t ht))).trans (c.bij.2 _ (abs_ne_zero_of_mvpoly_poly_lem_22.2.1 t ht)).2.1
  have w : ∀ t ∈ ball (0 : ℂ) 1, y t - y t₀ ∈ matrixLinearDef_666 U := fun t ht =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ =>
      AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun t => φ (y t - y t₀))
        (fun t ht => (matrix_linear_prop_of_mvpoly_poly_lem_16 φ _).comp ((a2 t ht).sub analyticAt_const)) (convex_ball _ _).isPreconnected h₀
        (ev.mono fun t ht => (Submodule.mem_dualAnnihilator _).1 hφ _ ht.2) ht
  have z := mem_ball_self (x := (0 : ℂ)) one_pos
  have n0 := complex_analytic_mem_lem_24 matrix_linear_prop_lem_2132 ⟨abs_ne_zero_of_mvpoly_poly_lem_22.2.1 0 z, w 0 z⟩
  exact ⟨n0, (finrank_submodule_le_lem_26 n0.1 matrix_linear_prop_lem_2132).antisymm (finrank_submodule_le_lem_26 matrix_linear_prop_lem_2132.1 n0), fun t ht => ⟨abs_ne_zero_of_mvpoly_poly_lem_22.2.1 t ht, by
    simpa using sub_mem (w t ht) (w 0 z)⟩⟩

end PureShimura.ComplexAnalyticNs6.ComplexAnalyticNs80
