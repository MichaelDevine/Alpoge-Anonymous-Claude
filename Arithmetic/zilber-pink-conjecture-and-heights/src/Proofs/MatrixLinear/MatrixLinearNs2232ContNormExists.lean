import Proofs.MatrixLinear.MatrixLinearNs2232MatrixSumProd

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs2232
open Matrix PureShimura.L
open NormedSpace (exp)
variable {n : ℕ} {Q T : CoreArithmeticNs1920 n ℝ} {L : MatrixMatrixSumStruct n} {y b : IsPolynomialRingsEqPred490 n ℝ}
theorem cont_norm_exists_lem_10 (A : CoreArithmeticNs1920 n ℝ) : ∃ K, 0 < K ∧ ∀ x, ‖A *ᵥ x‖ ≤ K * ‖x‖ := A.mulVecLin.toContinuousLinearMap.bound
theorem norm_exists_lem_164 (h : Q.PosDef) : ∃ R, 0 < R ∧ ∀ v, ‖v‖ ^ 2 ≤ R * (v ⬝ᵥ Q *ᵥ v) := by
  obtain ⟨R, MatrixLinearNs1918, hR⟩ := (matrix_linear_exists_lem_198 h 1 (S := {x | x ⬝ᵥ Q *ᵥ x ≤ 1}) (isClosed_le (by fun_prop) continuous_const)
    fun _ => id).isBounded.exists_pos_norm_le
  refine ⟨R ^ 2, by positivity, fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | d
  · simp
  have p : 0 < v ⬝ᵥ Q *ᵥ v := h.dotProduct_mulVec_pos d
  have s := Real.sqrt_pos.2 p
  have := hR ((√(v ⬝ᵥ Q *ᵥ v))⁻¹ • v) (by
    rw [Set.mem_setOf_eq, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt p.le,
      smul_eq_mul, inv_mul_cancel₀ p.ne'])
  rw [norm_smul, norm_inv, Real.norm_of_nonneg s.le, inv_mul_le_iff₀ s] at this
  have := pow_le_pow_left₀ (norm_nonneg v) this 2
  rwa [mul_pow, Real.sq_sqrt p.le, mul_comm] at this
theorem matrix_linear_le_lem_1342 (c : MatrixLinearNs1762 Q T) (f : ℝ → ℝ) (y : IsPolynomialRingsEqPred490 n ℝ) : (c.F f *ᵥ y) ⬝ᵥ Q *ᵥ c.F f *ᵥ y = y ⬝ᵥ Q *ᵥ c.F (f * f) *ᵥ y := by
  rw [map_mul, mulVec_mulVec y Q (_ * _), ← mul_assoc, ← c.sym, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y,
    vecMul_transpose]
theorem matrix_linear_le_lem_1956 (c : MatrixLinearNs1762 Q T) {f g : ℝ → ℝ} {r s : ℝ} (h : ∀ a ∈ c.s, r * f a < s * g a) (y : IsPolynomialRingsEqPred490 n ℝ) :
    r * y ⬝ᵥ Q *ᵥ c.F f *ᵥ y ≤ s * y ⬝ᵥ Q *ᵥ c.F g *ᵥ y := by
  have : 0 ≤ y ⬝ᵥ _ := (c.pos (s • g - r • f) fun a m => sub_pos.2 (h a m)).posSemidef.dotProduct_mulVec_nonneg y
  rwa [← mulVec_mulVec, map_sub, map_smul, map_smul, sub_mulVec, smul_mulVec, smul_mulVec, mulVec_sub, mulVec_smul, mulVec_smul,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, sub_nonneg] at this
theorem cont_det_norm_exists_lem_2 (L : MatrixMatrixSumStruct n) (y : IsPolynomialRingsEqPred490 n ℝ) : ∃ ε, 0 < ε ∧ ∀ e, e ≠ 0 → ad L ℝ (sumDef L y e) *ᵥ e = e → ε ≤ ‖e‖ := by
  have c : Continuous fun e => (1 - ad L ℝ (sumDef L y e)).det := by unfold sumDef; fun_prop
  obtain ⟨ε, e0, k⟩ := Metric.eventually_nhds_iff.1 ((c.continuousAt (x := 0)).eventually_ne (y := 0) (by simp [sumDef, sum_eq_zero_lem_176]))
  exact ⟨ε, e0, fun e d s => not_lt.1 fun l => d (eq_zero_of_mulVec_eq_zero (k (by rwa [dist_zero_right])) (by
    rw [sub_mulVec, s, one_mulVec, sub_self]))⟩
theorem norm_exists_lem_224 (h : y ∈ matrix_linear_nonempty_lem_12 L) : ∃ C, 0 < C ∧ ∀ x ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L y, ‖x‖ ≤ C * -(y ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ x) := by
  obtain ⟨R, MatrixLinearNs1918, hR⟩ := norm_exists_lem_164 (matrix_linear_eq_lem_5762 h)
  obtain ⟨ε, e0, he⟩ := cont_det_norm_exists_lem_2 L y
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε ∧ (y ≠ 0 → δ ≤ ‖y‖) := by
    rcases eq_or_ne y 0 with d | d
    exacts [⟨ε, e0, le_rfl, fun k => (k d).elim⟩, ⟨_, lt_min e0 (norm_pos_iff.2 d), min_le_left _ _, fun _ => min_le_right _ _⟩]
  refine ⟨2 * R / δ, by positivity, fun x m => ?_⟩
  rw [(closed_eq_lem_2 h).1] at m
  obtain ⟨b, m, rfl⟩ := m
  obtain ⟨Y, p, e, -⟩ := matrix_linear_exists_lem_1332 h m
  rcases eq_or_ne y 0 with d | d
  · rw [e, d]; simp
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) (p.sym h)
  obtain ⟨t, t1, o, k⟩ := spec h p c
  obtain ⟨μ, m0, m1, log_sum_prod_exists_lem⟩ : ∃ μ, 0 ≤ μ ∧ (∀ a : t, |a.1| ≤ μ) ∧ δ ≤ ‖c.E μ *ᵥ y‖ := by
    rcases t.eq_empty_or_nonempty with rfl | q
    · refine ⟨0, le_rfl, by simp, (d2 d).trans_eq (congrArg _ (c.matrix_linear_eq_zero_lem_1474 ?_).symm)⟩
      rw [k.trans (Finset.sum_of_isEmpty _), sum_eq_zero_lem_176, zero_mulVec, zero_smul]
    · have := t1 _ (t.max'_mem q)
      exact ⟨_, this.1.le, fun a => (abs_of_pos (t1 _ a.2).1).trans_le (t.le_max' _ a.2),
        d1.trans (he _ this.2 (o.coreArithmeticDef_42 ⟨_, t.max'_mem q⟩))⟩
  have w := Real.exp_pos μ
  have h2 := matrix_linear_le_lem_1956 c (f := Real.exp * Real.exp) (g := Real.exp) (r := 1) (s := 2 * Real.exp μ) (fun a q => by
    obtain ⟨v, d, s⟩ := c.norm_le_of_matrix_abs_lem_2 a q
    have := Real.exp_le_exp.2 (o.le h Subtype.val m0 m1 ((congrArg (ad L ℝ · *ᵥ v) k).symm.trans s) d)
    have := Real.exp_pos a
    rw [Pi.mul_apply]
    nlinarith) y
  obtain ⟨g, g1, g2⟩ : ∃ g : ℝ → ℝ, c.E μ = c.F g ∧ ∀ a, Real.exp μ * (g * g) a < 2 * Real.exp a := ⟨_, rfl, fun a => by
    have := Real.exp_pos a
    by_cases q : a = μ <;> simp [q] <;> linarith⟩
  have h4 := matrix_linear_le_lem_1956 c (fun a _ => g2 a) y
  rw [← matrix_linear_le_lem_1342] at h2 h4
  have h1 := hR (c.F Real.exp *ᵥ y)
  have h3 := (pow_le_pow_left₀ d0.le log_sum_prod_exists_lem 2).trans (hR _)
  have : -(y ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ c.F Real.exp *ᵥ y) = y ⬝ᵥ matrixMatrixDef_250 L y *ᵥ c.F Real.exp *ᵥ y := by
    generalize c.F Real.exp *ᵥ y = x
    rw [matrixMatrixDef_250, ← matrix_linear_eq_lem_3284 h, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec y (_)ᵀ, vecMul_transpose, matrix_eq_lem_2460]
  rw [e, (complex_analytic_eq_lem_660 c).1, this, div_mul_eq_mul_div, le_div_iff₀ d0]
  rw [← g1] at h4
  generalize y ⬝ᵥ matrixMatrixDef_250 L y *ᵥ c.F Real.exp *ᵥ y = P at h2 h4 ⊢
  have h5 : Real.exp μ * δ ^ 2 ≤ 2 * R * P := by
    linarith [mul_le_mul_of_nonneg_left h3 w.le, mul_le_mul_of_nonneg_left h4 MatrixLinearNs1918.le]
  have core_arithmetic_eq_lem_23628 : 0 ≤ 2 * R * P := le_trans (by positivity) h5
  have h7 : ‖c.F Real.exp *ᵥ y‖ ^ 2 ≤ 2 * R * P * Real.exp μ := by linarith [mul_le_mul_of_nonneg_left h2 MatrixLinearNs1918.le]
  refine (sq_le_sq₀ (by positivity) core_arithmetic_eq_lem_23628).1 ?_
  linarith [mul_le_mul_of_nonneg_left h5 core_arithmetic_eq_lem_23628, mul_le_mul_of_nonneg_right h7 (sq_nonneg δ)]
theorem polynomial_rings_eq_lem_3212 : IsNormExistsPred54 := fun D => by
  obtain ⟨C, C0, h⟩ := norm_exists_lem_224 D.mem
  obtain ⟨K, K0, k⟩ := cont_norm_exists_lem_10 (matrix_linear_mem_lem_2370 D.L ℝ)
  obtain ⟨N, hN⟩ : ∃ N, N = (D.n * K + 1) * C := ⟨_, rfl⟩
  refine ⟨fun i => round (N * D.y₀ i), fun x m => ?_⟩
  have := Finset.sum_le_card_nsmul Finset.univ (fun i => (round (N * D.y₀ i) - N * D.y₀ i) *
      (matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x) i) (K * ‖x‖) fun i _ => (le_abs_self _).trans (by
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((abs_sub_round _).trans (by norm_num))).trans
      ((norm_le_pi_norm (matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x) i).trans (k x)))
  have h' := mul_le_mul_of_nonneg_left (h x m) (show 0 ≤ D.n * K + 1 by positivity)
  rw [← mul_assoc, ← hN] at h'
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, Finset.card_fin, nsmul_eq_mul] at this
  simp only [matrixLinearDef_2, dotProduct, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, Rat.cast_intCast] at h' ⊢
  linarith
theorem core_arithmetic_eq_lem_21458 (h : y ∈ matrix_linear_nonempty_lem_12 L) (p : MatrixLinearNs2128 L y b) {B : ℝ} (k : ∀ r : ℝ, ‖exp (ad L ℝ (r • b)) *ᵥ y‖ ≤ B) : b = 0 := by
  obtain ⟨c⟩ := matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 h) (p.sym h)
  obtain ⟨t, t1, -, e⟩ := spec h p c
  refine e.trans (Finset.sum_eq_zero fun a _ => False.elim ?_)
  obtain ⟨a0, d⟩ := t1 _ a.2
  obtain ⟨K, K0, hK⟩ := cont_norm_exists_lem_10 (c.E a)
  obtain ⟨u, hu⟩ : ∃ u, u = K * B / ‖c.E a *ᵥ y‖ := ⟨_, rfl⟩
  have := (hK _).trans (mul_le_mul_of_nonneg_left (k (u / a)) K0.le)
  rw [matrix_linear_eq_zero_lem_1314, show (u / a) • ad L ℝ b = c.F ((u / a) • id) by rw [map_smul, c.id], c.exp, mulVec_mulVec,
    show c.E a * c.F _ = c.F _ * c.E a from ((Commute.all _ _).map c.F).eq, ← mulVec_mulVec, c.matrix_linear_exists_lem_20 (c.matrix_linear_lt_lem_158 a y), norm_smul,
    ← le_div_iff₀ (norm_pos_iff.2 d), ← hu] at this
  simp only [Function.comp, Pi.smul_apply, id, smul_eq_mul, div_mul_cancel₀ _ a0.ne', Real.norm_eq_abs, Real.abs_exp] at this
  linarith [Real.add_one_le_exp u]
theorem lin_indep_iff_of_mvpoly_poly_lem : PolynomialRingsNs120 := by
  intro D t U y N v ht h pj
  have combinatorics_graph_eq_lem_5482 := complex_analytic_eq_zero_lem_58 (pj.2 t).2
  rw [show matrix_linear_prop_of_prime_lem_26 ((N : ℚ) • submoduleDef_248 t - submoduleDef_248 (v *ᵥ t)) = (N : ℝ) • matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) - matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (v *ᵥ t)) from funext fun i => by simp [matrix_linear_prop_of_prime_lem_26]] at combinatorics_graph_eq_lem_5482
  simp only [sub_dotProduct, smul_dotProduct, sub_eq_zero, smul_eq_mul] at combinatorics_graph_eq_lem_5482
  generalize matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 t) = T at ht combinatorics_graph_eq_lem_5482
  obtain ⟨f, hf⟩ : ∃ f : IsPolynomialRingsEqPred490 D.n ℝ →L[ℝ] ℝ, ∀ x, T ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x = f x :=
    ⟨(toBilin' (matrix_linear_mem_lem_2370 D.L ℝ) T).toContinuousLinearMap, fun _ => (toBilin'_apply' _ _ _).symm⟩
  simp only [matrixLinearDef_2, hf] at ht combinatorics_graph_eq_lem_5482
  have cl : IsClosed (D.submoduleAbsDef U y) := (closed_eq_lem_2 D.mem).2.inter
    ((matrixLinearDef_666 U).closed_of_finiteDimensional.preimage (continuous_sub_right y))
  have polynomialRingsDef_766 : y ∈ Metric.closedBall 0 (-f y) ∩ D.submoduleAbsDef U y := ⟨mem_closedBall_zero_iff.2 (ht y h.1), h.1, by simp⟩
  obtain ⟨z, ⟨-, hz⟩, mvpolyPolySumDef_62⟩ := ((isCompact_closedBall 0 (-f y)).inter_right cl).exists_isMaxOn ⟨y, polynomialRingsDef_766⟩ f.continuous.continuousOn
  have nz := matrix_linear_le_lem_94 h hz
  replace mvpolyPolySumDef_62 : ∀ x ∈ D.submoduleAbsDef U z, f x ≤ f z := fun x m => by
    by_cases b : ‖x‖ ≤ -f y
    · exact mvpolyPolySumDef_62 ⟨mem_closedBall_zero_iff.2 b, m.1, by simpa using add_mem m.2 hz.2⟩
    · exact (neg_le_neg_iff.1 ((not_le.1 b).le.trans (ht x m.1))).trans (mvpolyPolySumDef_62 polynomialRingsDef_766)
  refine ⟨z, hz, (pj.2 t).1, fun a ha e => ?_⟩
  have sU := submodule_iff_lem_144 (pj.2 t).1
  replace e := (matrix_linear_eq_lem_6016 (L := D.L) _ _).trans ((congrArg matrix_linear_prop_of_prime_lem_26 e).trans (funext fun _ => Rat.cast_zero : matrix_linear_prop_of_prime_lem_26 0 = 0))
  generalize matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (v *ᵥ t)) = s at combinatorics_graph_eq_lem_5482 sU e
  have IsSchemesCurvesNeZeroPred10 : ad D.L ℝ z *ᵥ s = 0 := complex_analytic_eq_zero_lem_56 nz _ (matrix_linear_mem_of_submodule_lem_232 nz.2.2 s sU) fun Y m => by
    obtain ⟨F, PolynomialRingsNs1186, MatrixLinearNs1124⟩ := matrix_linear_eq_lem_11066 (matrixDef_478 D.L ℝ) 0 z
    have d1 : HasDerivAt (fun r : ℝ => r • Y) Y 0 := by simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
    have d2 := (f.hasFDerivAt.comp _ MatrixLinearNs1124.hasFDerivAt).comp_hasDerivAt_of_eq 0 d1 (zero_smul ℝ Y).symm
    have := IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun r => by
      simpa only [Function.comp, ← matrix_linear_eq_lem_13338, zero_smul, sum_eq_zero_lem_176, zero_mulVec, add_zero, NormedSpace.exp_zero, one_mulVec] using
        mvpolyPolySumDef_62 _ (matrix_linear_mem_lem_928 nz ((matrixLinearDef_666 U).smul_mem r m))) d2
    rw [ContinuousLinearMap.comp_apply, PolynomialRingsNs1186, zero_mulVec, zero_add, ← matrix_linear_eq_lem_13338] at this
    rw [matrix_eq_lem_1636, matrix_eq_lem_1910, mulVec_neg, dotProduct_neg, neg_neg, ← combinatorics_graph_eq_lem_5482 _ (matrix_linear_mem_lem_278 nz m), this, mul_zero]
  have bs : ad D.L ℝ (ad D.L ℝ z *ᵥ matrix_linear_prop_of_prime_lem_26 a) *ᵥ s = 0 := by
    rw [matrix_linear_eq_lem_4996, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e, IsSchemesCurvesNeZeroPred10, mulVec_zero, mulVec_zero, sub_zero]
  refine core_arithmetic_eq_lem_21458 (matrix_linear_mem_lem_2604 hz.1) (matrix_linear_eq_lem_5566 (matrix_linear_mem_lem_2604 hz.1) _) (B := -f z) fun r => ?_
  have m := matrix_linear_mem_lem_928 nz ((matrixLinearDef_666 U).smul_mem r (nz.2.2 a ha))
  have k : ∀ w, ad D.L ℝ (r • ad D.L ℝ z *ᵥ matrix_linear_prop_of_prime_lem_26 a) *ᵥ w ∈ LinearMap.ker (toBilin' (matrix_linear_mem_lem_2370 D.L ℝ) s) := fun w =>
    (toBilin'_apply' _ _ _).trans (by rw [← neg_eq_zero, ← matrix_eq_lem_1636, matrix_linear_eq_zero_lem_1314, smul_mulVec, bs, smul_zero, zero_dotProduct])
  have := (combinatorics_graph_eq_lem_5482 _ m.2).trans ((toBilin'_apply' _ _ _).symm.trans (polynomial_rings_le_lem_380 (fun w _ => k w) (k z)))
  rw [mul_eq_zero, map_sub, sub_eq_zero] at this
  exact (ht _ m.1).trans_eq (congrArg _ (this.resolve_left (Nat.cast_ne_zero.2 pj.1.ne')))

end PureShimura.MatrixLinearNs806.MatrixLinearNs2232
