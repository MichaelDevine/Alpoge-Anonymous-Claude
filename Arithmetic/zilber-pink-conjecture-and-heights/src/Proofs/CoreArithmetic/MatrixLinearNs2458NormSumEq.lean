import Proofs.PolynomialRings.PolynomialRingsNs1194CoreArithmeticNs2564
import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.ComplexAnalytic.PolynomialRingsNs1260MatrixEq36
import Proofs.CoreArithmetic.LCoreArithmeticIffPart2

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1194.MatrixLinearNs2458
open Matrix PureShimura PolynomialRingsNs120 Filter Metric ComplexAnalyticNs6.MatrixLinearNs984

theorem nz (x : ℤ) : ∀ᶠ b : ℕ in atTop, x ≤ b := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
theorem norm_sum_eq_lem_28 (x : ℝ) : ∀ᶠ b : ℕ in atTop, x ≤ b := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
theorem ev {n : ℕ} (C : ℝ) (e : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ y : IsPolynomialRingsEqPred490 n ℝ, C * (1 + ‖y‖) ^ e ≤ PolynomialRingsNs736.mvpoly_poly_coeff_ne_zero_lem b y := by
  filter_upwards [eventually_ge_atTop (e + 1), norm_sum_eq_lem_28 C] with b l k y
  refine le_trans ?_ (PolynomialRingsNs736.norm_le_lem_866 l)
  rw [mul_pow]
  exact mul_le_mul (k.trans (le_self_pow₀ (Nat.one_le_cast.2 (by omega)) e.succ_ne_zero))
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg y)) e.le_succ) (by positivity) (by positivity)
theorem abelian_heights_le_lem_14 {T j y w : ℝ} (MatrixLinearNs2180 : 0 ≤ T) (ideal_zmod_eventually_lem : 0 ≤ j) (sumDef_200 : 0 ≤ y) (polynomial_rings_lt_lem_158 : 0 ≤ w) (h : w ≤ T * (j + y + w))
    (l : 2 * T * ((1 + j) * (1 + y)) ≤ 1) : w ≤ 1 := by
  have a := mul_nonneg MatrixLinearNs2180 ideal_zmod_eventually_lem
  have b := mul_nonneg MatrixLinearNs2180 sumDef_200
  have c := mul_nonneg a sumDef_200
  linarith [mul_le_mul_of_nonneg_right (show 2 * T ≤ 1 by linarith) polynomial_rings_lt_lem_158]

section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {J : IsPolynomialRingsEqPred490 n ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L)
include matrix_eq_zero_lem_168
theorem core_arithmetic_iff_lem_206 : ∃ C : ℝ, 0 < C ∧ ∀ (b : IsPolynomialRingsEqPred490 n ℝ) (ε : ℝ), 0 < ε → ε ≤ 1 → (1 + ε) • b ∈ Lie.core_arithmetic_mem_lem_4 L J →
    ∀ y, ε * ‖y‖ ≤ C * ‖y - ad L ℝ b *ᵥ y‖ := by
  obtain ⟨s, s0, hs⟩ := norm_le_lem_262 matrix_eq_zero_lem_168.2
  obtain ⟨B, constantZero, hB⟩ := matrix_linear_eq_lem_10708 (tensorLiouvilleDef_126 L J)
  refine ⟨2 * B / s, by positivity, fun b ε e0 e1 h y => ?_⟩
  have core_arithmetic_le_lem_4728 := matrix_linear_le_lem_2166 matrix_eq_zero_lem_168 h y
  have core_arithmetic_le_lem_2850 : 0 ≤ tensorLiouvilleDef_126 L J (y - (1 + ε) • ad L ℝ b *ᵥ y) (y - (1 + ε) • ad L ℝ b *ᵥ y) :=
    (integral_eq_lem_164 _ _).symm ▸ matrix_eq_zero_lem_168.2.posSemidef.dotProduct_mulVec_nonneg _
  have core_arithmetic_le_lem_3670 := (le_abs_self _).trans (hB y (y - ad L ℝ b *ᵥ y))
  have core_arithmetic_le_lem_3792 : s * ‖y‖ ^ 2 ≤ tensorLiouvilleDef_126 L J y y := (integral_eq_lem_164 y y).symm ▸ hs y
  simp only [ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_zero_lem_1314, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    convex_measure_le_lem_2462 matrix_eq_zero_lem_168 (ad L ℝ b *ᵥ y) y] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670
  rw [div_mul_eq_mul_div, le_div_iff₀ s0]
  rcases (norm_nonneg y).eq_or_lt with z | z
  · rw [← z, mul_zero, zero_mul]; positivity
  refine le_of_mul_le_mul_left ?_ z
  have p : 0 ≤ B * ‖y‖ * ‖y - ad L ℝ b *ᵥ y‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left core_arithmetic_le_lem_3670 (by linarith : 0 ≤ 1 + ε), mul_le_mul_of_nonneg_left core_arithmetic_le_lem_3792 e0.le,
    mul_le_mul_of_nonneg_left e1 p]
theorem IsSumZmodLePred8 : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Lie.core_arithmetic_mem_lem_4 L J, ∀ b' ∈ Lie.core_arithmetic_mem_lem_4 L J, C * (1 + ‖Lie.MatrixLinearNs1182 L J b‖) ^ 2 * ‖b' - b‖ ≤ 1 →
    ‖Lie.MatrixLinearNs1182 L J b' - Lie.MatrixLinearNs1182 L J b‖ ≤ 1 := by
  obtain ⟨a, a0, h⟩ := deriv_norm_integral_le_lem_2 matrix_eq_zero_lem_168 PureShimura.L.core_arithmetic_eq_lem_10876
  obtain ⟨C, C0, k⟩ := core_arithmetic_iff_lem_206 matrix_eq_zero_lem_168
  obtain ⟨A, PolynomialRingsNs498, hA⟩ := norm_le_lem_1022 L
  obtain ⟨δ, d0, d1, artin_galois_eq_lem_276⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ a := ⟨min 1 a, by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨2 * (C * A * (1 + ‖J‖)) / δ, by positivity, fun b m b' m' l => ?_⟩
  have e := val_exists_lem m
  have e' := val_exists_lem m'
  have h := h b m
  generalize Lie.MatrixLinearNs1182 L J b = y at *
  generalize Lie.MatrixLinearNs1182 L J b' = y' at *
  have n0 := norm_nonneg y
  have k := k b (δ / (1 + ‖y‖)) (by positivity) ((div_le_self d0.le (by linarith)).trans d1) (h _ (by positivity) (by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right artin_galois_eq_lem_276 n0])) (y' - y)
  have q : y' - y - ad L ℝ b *ᵥ (y' - y) = ad L ℝ (b' - b) *ᵥ (J + y + (y' - y)) := by
    rw [show ad L ℝ (b' - b) = ad L ℝ b' - ad L ℝ b from map_sub (MatrixLinearNs642.B.matrixDef_478 L ℝ) b' b]
    simp only [sub_mulVec, mulVec_add, mulVec_sub]
    linear_combination e' - e
  rw [q, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← le_div_iff₀' d0] at k
  refine abelian_heights_le_lem_14 (T := C * A * ‖b' - b‖ * (1 + ‖y‖) / δ) (by positivity) (norm_nonneg J) n0 (norm_nonneg _) (k.trans ?_)
    (le_of_eq_of_le (by ring) l)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hA _ _).trans
    (mul_le_mul_of_nonneg_left norm_add₃_le (by positivity))) C0.le) (by positivity)) d0.le).trans_eq (by ring)
end

theorem matrixLinearDef_486 {D : PolynomialRingsNs280} (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) : ∀ᶠ b : ℕ in atTop, ∀ y ∈ D.X, ‖c.cd y‖ ≤ b ∧
    ∀ v ∈ closedBall (c.cd y) (tensorPower b ‖y‖)⁻¹, v ∈ c.Ω ∧ ‖c.pt v - y‖ ≤ 1 := by
  obtain ⟨δ, d0, -, hδ⟩ := sum_mem_of_ideal_lem_10 c L.matrix_linear_eq_lem_10916 L.submodule_eq_lem_448 L.core_arithmetic_eq_lem_10876
  obtain ⟨C, C0, hC⟩ := IsSumZmodLePred8 D.mem
  obtain ⟨R, hR⟩ := c.op.2.2.1.exists_norm_le
  obtain ⟨E, -, hE⟩ := (LinearMap.toContinuousLinearMap (ComplexAnalyticNs6.WittSubspaceNs1056.coreArithmeticDef_1744 D.n ∘ₗ c.B.mulVecLin.restrictScalars ℝ)).bound
  filter_upwards [ev (n := D.n) (2 / δ) 1, ev (n := D.n) (C * E) 2, norm_sum_eq_lem_28 R] with b h1 h2 h3 y m
  obtain ⟨m1, log_sum_prod_exists_lem, -⟩ := c.bij.2 y m
  refine ⟨(hR _ m1).trans h3, fun v k => ?_⟩
  have r : PolynomialRingsNs736.mvpoly_poly_coeff_ne_zero_lem b y * ‖v - c.cd y‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 k) PolynomialRingsNs736.norm_le_lem_444.le).trans_eq (mul_inv_cancel₀ PolynomialRingsNs736.norm_le_lem_444.ne')
  have o : v ∈ c.Ω := hδ _ m1 (by
    have := (mul_le_mul_of_nonneg_right (h1 y) (norm_nonneg _)).trans r
    rw [pow_one, mul_assoc, div_mul_eq_mul_div, div_le_one d0] at this
    rw [mem_ball_iff_norm, log_sum_prod_exists_lem, lt_div_iff₀ (by positivity)]
    linarith)
  have u := artinGaloisDef_26 c L.matrix_linear_eq_lem_10916 L.submodule_eq_lem_448 m1
  have u' := artinGaloisDef_26 c L.matrix_linear_eq_lem_10916 L.submodule_eq_lem_448 o
  have := hC _ u.1 _ u'.1
  rw [← u.2, ← u'.2, log_sum_prod_exists_lem, ← map_sub, ← mulVec_sub] at this
  exact ⟨o, this ((mul_le_mul_of_nonneg_left (hE (v - c.cd y)) (by positivity)).trans (le_of_eq_of_le (by ring)
    ((mul_le_mul_of_nonneg_right (h2 y) (norm_nonneg _)).trans r)))⟩
theorem core_arithmetic_le_lem_1142 {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ D.X) (e : IsPolynomialRingsEqPred490 D.n ℂ) : 0 ≤ matrixLinearDef_38 D y e :=
  have q : ∀ x, 0 ≤ x ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ x := (CombinatoricsGraphNs1064.P.IsConvexMeasureExistsPred2 h).2.posSemidef.dotProduct_mulVec_nonneg
  (add_nonneg (q fun i => (e i).re) (q fun i => (e i).im)).trans_eq (by
    simp [matrixLinearDef_38, dotProduct, mulVec, Finset.mul_sum, Finset.sum_add_distrib])

theorem core_arithmetic_eq_lem_21458 (c2 : MatrixLinearNs826.IsPolynomialRingsEqPred1016) (tr : AbsStruct106) (finrankDef_12 : IsComplexAnalyticExistsPred62) : IsAbsExistsPred346 := fun D => by
  obtain ⟨K⟩ := c2 D
  obtain ⟨c, h⟩ := MatrixLinearNs1216.PolynomialRingsNs1260.complex_analytic_eq_lem_156 D
  obtain ⟨e, Ψ, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := finrankDef_12 D
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop 65536, eventually_ge_atTop D.n, eventually_ge_atTop c, norm_sum_eq_lem_28 ‖D.y₀‖, matrixLinearDef_486 K.toComplexAnalyticNs30,
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k => nz |D.L.c i j k|,
    eventually_all.2 fun i => eventually_all.2 fun p => (norm_sum_eq_lem_28 ‖K.A p i‖).and (norm_sum_eq_lem_28 ‖K.B i p‖),
    eventually_all.2 fun i => eventually_all.2 fun j => (norm_sum_eq_lem_28 ‖e i j‖).and (norm_sum_eq_lem_28 ‖Ψ i j‖)] with b l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 core_arithmetic_le_lem_4034 core_arithmetic_le_lem_1406 h_dvd_hyp_108
  refine ⟨⟨⟨l1, sqrtNormIntegralDef, core_arithmetic_le_lem_4034⟩, fun β z ρ m a t u => MatrixLinearNs1216.PolynomialRingsNs1260.matrix_linear_eq_lem_4676 (m (mem_ball_self (pos_of_mem_ball u))) (m u) (pow_le_pow_right₀
    ((one_le_div (sub_pos.2 (mem_ball_iff_norm.1 u))).2 (sub_le_self _ (norm_nonneg _))) core_arithmetic_le_lem_1308) (h β z ρ m a t u), fun y m y₁ m₁ v =>
      (tr D y m y₁ m₁ v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast l1) (core_arithmetic_le_lem_1142 m _))⟩, ⟨core_arithmetic_le_lem_2090, core_arithmetic_le_lem_1406⟩, core_arithmetic_le_lem_6338, e, Ψ, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, h_dvd_hyp_108⟩

end PureShimuraBounds.PolynomialRingsNs1194.MatrixLinearNs2458
