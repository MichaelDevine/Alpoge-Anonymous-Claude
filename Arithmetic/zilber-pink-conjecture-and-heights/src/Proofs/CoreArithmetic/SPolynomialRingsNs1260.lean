import Proofs.MatrixLinear.SMatrixLinearEqPart2

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.S
open Matrix Complex PureShimura PureShimura.L Set
open OptimalSubvarieties (matrixMatrixDef_14)
variable {n : ℕ} {D : SchemesCurvesNs262 n} {y v : IsPolynomialRingsEqPred490 n ℝ} {s μ μ₀ : IsPolynomialRingsEqPred490 n ℂ} {a c c' : CoreArithmeticNs1920 n ℝ} {ι : Type} (ρ : ι → IsPolynomialRingsEqPred490 n ℂ) {χ : IsPolynomialRingsEqPred490 n ℚ}

def PolynomialRingsNs1260 : Subalgebra ℝ (ι → ℝ) where
  carrier := {f | ∃ (C : ℝ) (N : ℕ), ∀ t, |f t| ≤ C * (1 + ‖ρ t‖) ^ N}
  mul_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C * C', N + N', fun t => by
    rw [Pi.mul_apply, abs_mul, pow_add, mul_mul_mul_comm]
    exact mul_le_mul (h t) (h' t) (abs_nonneg _) ((abs_nonneg _).trans (h t))⟩
  add_mem' := fun ⟨C, N, h⟩ ⟨C', N', h'⟩ => ⟨C + C', N + N', fun t => by
    have p : ∀ k, 1 ≤ (1 + ‖ρ t‖) ^ k := fun k => one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
    rw [pow_add, add_mul, ← mul_assoc, mul_left_comm C']
    exact (abs_add_le _ _).trans (add_le_add ((h t).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h t)) (p _)))
      ((h' t).trans (le_mul_of_one_le_left ((abs_nonneg _).trans (h' t)) (p _))))⟩
  algebraMap_mem' x := ⟨|x|, 0, fun t => by simp⟩
theorem core_arithmetic_mem_of_abs_lem_4 {f g : ι → ℝ} (h : g ∈ PolynomialRingsNs1260 ρ) (e : ∀ t, |f t| ≤ g t) : f ∈ PolynomialRingsNs1260 ρ :=
  h.imp fun _ h => h.imp fun _ h t => (e t).trans ((le_abs_self _).trans (h t))
theorem sum_mem_lem_1906 (x : ℝ) : (fun _ => x) ∈ PolynomialRingsNs1260 ρ := (PolynomialRingsNs1260 ρ).algebraMap_mem x
theorem sum_mem_lem_1228 {κ : Type} [Fintype κ] {f : κ → ι → ℝ} (h : ∀ k, f k ∈ PolynomialRingsNs1260 ρ) : (fun t => ∑ k, f k t) ∈ PolynomialRingsNs1260 ρ :=
  Finset.sum_fn _ f ▸ sum_mem fun k _ => h k
def PolynomialRingsRingNs : Subalgebra ℝ (ι → CoreArithmeticNs1920 n ℝ) where
  carrier := {F | ∀ i j, (fun t => F t i j) ∈ PolynomialRingsNs1260 ρ}
  mul_mem' h h' i j := sum_mem_lem_1228 ρ fun k => mul_mem (h i k) (h' k j)
  add_mem' h h' i j := add_mem (h i j) (h' i j)
  algebraMap_mem' _ _ _ := sum_mem_lem_1906 ρ _
theorem core_arithmetic_mem_lem_1264 (A : CoreArithmeticNs1920 n ℝ) : (fun _ => A) ∈ PolynomialRingsRingNs ρ := fun _ _ => sum_mem_lem_1906 ρ _
theorem core_arithmetic_mem_lem_950 {F : ι → CoreArithmeticNs1920 n ℝ} (h : F ∈ PolynomialRingsRingNs ρ) (u v : IsPolynomialRingsEqPred490 n ℝ) : (fun t => u ⬝ᵥ F t *ᵥ v) ∈ PolynomialRingsNs1260 ρ :=
  sum_mem_lem_1228 ρ fun i => mul_mem (sum_mem_lem_1906 ρ _) (sum_mem_lem_1228 ρ fun j => mul_mem (h i j) (sum_mem_lem_1906 ρ _))
theorem core_arithmetic_mem_lem_1004 (f : ℂ →ₗ[ℝ] ℝ) (P : CoreArithmeticNs1920 n ℂ) : (fun t => ad D.L ℝ (f ∘ (P *ᵥ ρ t))) ∈ PolynomialRingsRingNs ρ := fun i j =>
  let T := LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j ∘ₗ matrixDef_478 D.L ℝ ∘ₗ f.compLeft _ ∘ₗ P.mulVecLin.restrictScalars ℝ)
  ⟨‖T‖, 1, fun t => (T.le_opNorm (ρ t)).trans (mul_le_mul_of_nonneg_left (by simp) (norm_nonneg _))⟩
theorem core_arithmetic_mem_lem_1148 {x : ι → IsPolynomialRingsEqPred490 n ℝ} (h : (fun t => ad D.L ℝ (x t)) ∈ PolynomialRingsRingNs ρ) : (fun t => coreArithmeticDef_1504 D (x t)) ∈ PolynomialRingsRingNs ρ ∧ (fun t => coreArithmeticDef_1504 D (-x t)) ∈ PolynomialRingsRingNs ρ :=
  ⟨add_mem (add_mem (one_mem _) h) ((PolynomialRingsRingNs ρ).smul_mem (pow_mem h 2) _), by
    simp only [coreArithmeticDef_1504, matrix_linear_eq_lem_11984]
    exact add_mem (add_mem (one_mem _) (neg_mem h)) ((PolynomialRingsRingNs ρ).smul_mem (pow_mem (neg_mem h) 2) _)⟩

def complexAnalyticDef_2 (D : SchemesCurvesNs262 n) (x : IsPolynomialRingsEqPred490 n ℝ) : IsPolynomialRingsEqPred490 n ℝ := CoreArithmeticNs20 D ℝ *ᵥ x - absDef_436 D ℝ x • matrix_det_eq_lem_2 ℝ D.w
def primeDef (D : SchemesCurvesNs262 n) (χ : IsPolynomialRingsEqPred490 n ℚ) (y x : IsPolynomialRingsEqPred490 n ℝ) : ℝ := -(complexAnalyticDef_2 D x ⬝ᵥ (matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L y) *ᵥ complexAnalyticDef_2 D x) + absDef_436 D ℝ x ^ 2 +
  matrix_det_eq_lem_2 ℝ χ ⬝ᵥ (ad D.L ℝ (PolynomialRingsNs244 D ℝ *ᵥ x) * ad D.L ℝ y) *ᵥ PolynomialRingsNs244 D ℝ *ᵥ x + (BinaryPolynomial D ℝ *ᵥ x) ⬝ᵥ BinaryPolynomial D ℝ *ᵥ x
def IsNcardAbsEqZeroPred (D : SchemesCurvesNs262 n) (χ : IsPolynomialRingsEqPred490 n ℚ) : CoreArithmeticNs1920 n ℝ := matrix_linear_mem_lem_2370 D.L ℝ + PolynomialRingsNs8 D ℝ χ + (BinaryPolynomial D ℝ)ᵀ * BinaryPolynomial D ℝ
theorem core_arithmetic_eq_lem_21996 (u z : IsPolynomialRingsEqPred490 n ℝ) : u ⬝ᵥ IsNcardAbsEqZeroPred D χ *ᵥ z = u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ z - matrix_det_eq_lem_2 ℝ χ ⬝ᵥ ad D.L ℝ (PolynomialRingsNs244 D ℝ *ᵥ u) *ᵥ PolynomialRingsNs244 D ℝ *ᵥ z +
    (BinaryPolynomial D ℝ *ᵥ u) ⬝ᵥ BinaryPolynomial D ℝ *ᵥ z := by
  rw [IsNcardAbsEqZeroPred, add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, matrix_linear_eq_lem_5228, ← mulVec_mulVec z, dotProduct_mulVec u _ᵀ, vecMul_transpose,
    sub_eq_add_neg]
section
variable (h : ConvexMeasureNs26 D y) (p : MatrixLinearNs2040 D y (matrix_det_eq_lem_2 ℝ χ))
include h p
theorem core_arithmetic_ne_zero_lem_150 {x : IsPolynomialRingsEqPred490 n ℝ} (z : x ≠ 0) : 0 < primeDef D χ y x := by
  have a : complexAnalyticDef_2 D x ≠ 0 → complexAnalyticDef_2 D x ⬝ᵥ (matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L y) *ᵥ complexAnalyticDef_2 D x < 0 := fun c =>
    (h.2.1 _ (sub_mem (matrix_abs_lt_lem_2 x) ((G D ℝ 0).smul_mem _ polynomial_rings_lt_lem_158))).2 c (by rw [← complex_analytic_lt_lem_8]; exact core_arithmetic_eq_of_tendsto_lem (normSumDef_16 h) _)
  have b := p _ (prod_eq_lem_6 x)
  rw [mulVec_mulVec] at b
  have a' : complexAnalyticDef_2 D x ⬝ᵥ (matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L y) *ᵥ complexAnalyticDef_2 D x ≤ 0 := (eq_or_ne (complexAnalyticDef_2 D x) 0).elim (fun e => by simp [e]) fun e => (a e).le
  have b' : 0 ≤ matrix_det_eq_lem_2 ℝ χ ⬝ᵥ (ad D.L ℝ (PolynomialRingsNs244 D ℝ *ᵥ x) * ad D.L ℝ y) *ᵥ PolynomialRingsNs244 D ℝ *ᵥ x :=
    (eq_or_ne (PolynomialRingsNs244 D ℝ *ᵥ x) 0).elim (fun e => by simp [e, -mulVec_mulVec]) fun e => (b e).le
  have c' : 0 ≤ (BinaryPolynomial D ℝ *ᵥ x) ⬝ᵥ BinaryPolynomial D ℝ *ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have d := sq_nonneg (absDef_436 D ℝ x)
  refine not_le.1 fun q => z ?_
  rw [primeDef] at q
  have e0 : complexAnalyticDef_2 D x = 0 := by_contra fun e => by linarith [a e]
  rw [complexAnalyticDef_2, pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (show absDef_436 D ℝ x ^ 2 = 0 by linarith), zero_smul, sub_zero] at e0
  rw [← matrix_linear_exists_lem_22 (D := D) x, e0, show PolynomialRingsNs244 D ℝ *ᵥ x = 0 from by_contra fun e => by linarith [b e],
    dotProduct_self_eq_zero.1 (show (BinaryPolynomial D ℝ *ᵥ x) ⬝ᵥ BinaryPolynomial D ℝ *ᵥ x = 0 by linarith), add_zero, add_zero]
theorem abs_exists_lem_454 : ∃ ε > 0, ∀ x i, |x i| ≤ 1 + ε * primeDef D χ y x := by
  obtain ⟨ε, e, q⟩ := (isCompact_sphere (0 : IsPolynomialRingsEqPred490 n ℝ) 1).exists_forall_le' (f := primeDef D χ y) (a := 0)
    (Continuous.continuousOn (by unfold primeDef complexAnalyticDef_2 absDef_436; fun_prop)) fun x m => core_arithmetic_ne_zero_lem_150 h p (by rintro rfl; simp at m)
  refine ⟨ε⁻¹, inv_pos.2 e, fun x i => (norm_le_pi_norm x i).trans ?_⟩
  obtain rfl | z := eq_or_ne x 0
  · simp [primeDef, complexAnalyticDef_2, absDef_436]
  obtain ⟨t, u, m, p, rfl⟩ : ∃ t : ℝ, ∃ u : IsPolynomialRingsEqPred490 n ℝ, ‖u‖ = 1 ∧ 0 < t ∧ x = t • u :=
    ⟨‖x‖, ‖x‖⁻¹ • x, by simp [norm_smul, z], norm_pos_iff.2 z, (smul_inv_smul₀ (norm_ne_zero_iff.2 z) x).symm⟩
  have e1 : complexAnalyticDef_2 D (t • u) = t • complexAnalyticDef_2 D u := by simp only [complexAnalyticDef_2, absDef_436, mulVec_smul, smul_dotProduct, smul_sub, smul_assoc]
  have e2 : primeDef D χ y (t • u) = t ^ 2 * primeDef D χ y u := by
    simp only [primeDef, e1, absDef_436, mulVec_smul, smul_dotProduct, dotProduct_smul, matrix_linear_eq_zero_lem_1314, smul_mul_assoc, smul_mulVec, smul_eq_mul]; ring
  have := (one_le_inv_mul₀ e).2 (q u (by simpa using m))
  rw [e2, norm_smul, m, Real.norm_of_nonneg p.le, mul_left_comm]
  nlinarith [sq_nonneg (t - 1), mul_le_mul_of_nonneg_left this (sq_nonneg t)]
theorem det_eq_lem_126 : IsUnit (IsNcardAbsEqZeroPred D χ).det := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1
    ((injective_iff_map_eq_zero (IsNcardAbsEqZeroPred D χ).mulVecLin).2 fun z e => by_contra fun c => (core_arithmetic_ne_zero_lem_150 h p c).ne' (by
  have f : ∀ u, _ = (0 : ℝ) := fun u => (core_arithmetic_eq_lem_21996 u z).symm.trans (by rw [show IsNcardAbsEqZeroPred D χ *ᵥ z = 0 from e, dotProduct_zero])
  have linear_recurrence_eq_lem_476 : ∀ u, matrix_linear_mem_lem_2370 D.L ℝ *ᵥ CoreArithmeticNs20 D ℝ *ᵥ u = matrix_linear_mem_lem_2370 D.L ℝ *ᵥ u := fun u => by
    conv_rhs => rw [← matrix_linear_exists_lem_22 (D := D) u, mulVec_add, mulVec_add, matrix_linear_eq_zero_lem_1208 (prod_eq_lem_6 u), matrix_linear_eq_zero_lem_1208 (log_sum_prod_exists_lem u), add_zero, add_zero]
  have k : ∀ u, u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ z = 0 := fun u => by
    rw [matrix_linear_eq_lem_2948, ← linear_recurrence_eq_lem_476, matrix_linear_eq_lem_2948]; simpa [matrix_linear_eq_zero_lem_1528 (matrix_abs_lt_lem_2 u), sum_eq_zero_lem_176, -mulVec_mulVec] using f (CoreArithmeticNs20 D ℝ *ᵥ u)
  have t : absDef_436 D ℝ z = 0 := by rw [inj_card_abs_le_lem, matrix_linear_eq_lem_2948 z, k, mul_zero]
  have m := matrix_linear_mem_lem_996 h.1 (prod_eq_lem_6 z)
  have f1 := f (ad D.L ℝ y *ᵥ PolynomialRingsNs244 D ℝ *ᵥ z)
  have f2 := f (BinaryPolynomial D ℝ *ᵥ z)
  rw [k, (matrix_linear_eq_zero_lem_806 m).2.1, (matrix_linear_eq_zero_lem_806 m).2.2, matrix_eq_lem_1910] at f1
  rw [k, (polynomial_rings_exists_lem_626 (log_sum_prod_exists_lem z)).2.1, (polynomial_rings_exists_lem_626 (log_sum_prod_exists_lem z)).2.2, sum_eq_zero_lem_176] at f2
  rw [primeDef, complexAnalyticDef_2, t, zero_smul, sub_zero, ← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_2948, linear_recurrence_eq_lem_476, k]
  simp only [dotProduct_neg, zero_dotProduct, zero_mulVec, dotProduct_zero] at f1 f2
  linarith)))
end
theorem matrix_linear_eq_lem_3344 (h : ConvexMeasureNs26 D y) (hc : MatrixLinearNs2814 D.L c) (e : c * c' = 1) (w : c *ᵥ matrix_det_eq_lem_2 ℝ D.w = matrix_det_eq_lem_2 ℝ D.w) (f : ∀ s ∈ G D ℝ 2, c *ᵥ s = s) :
    (∀ x, primeDef D χ (c *ᵥ y) (c *ᵥ x) = primeDef D χ y x) ∧ cᵀ * IsNcardAbsEqZeroPred D χ * c = IsNcardAbsEqZeroPred D χ := by
  have p : ∀ x, CoreArithmeticNs20 D ℝ *ᵥ c *ᵥ x = c *ᵥ CoreArithmeticNs20 D ℝ *ᵥ x ∧ PolynomialRingsNs244 D ℝ *ᵥ c *ᵥ x = c *ᵥ PolynomialRingsNs244 D ℝ *ᵥ x ∧ BinaryPolynomial D ℝ *ᵥ c *ᵥ x = BinaryPolynomial D ℝ *ᵥ x := fun x => by
    have := matrix_linear_eq_of_mvpoly_poly_lem_8 (matrix_linear_prop_lem_1686 hc w (matrix_abs_lt_lem_2 x)) (matrix_linear_prop_lem_1686 hc w (prod_eq_lem_6 x)) (matrix_linear_prop_lem_1686 hc w (log_sum_prod_exists_lem x))
    rwa [← mulVec_add, ← mulVec_add, matrix_linear_exists_lem_22, f _ (log_sum_prod_exists_lem x)] at this
  have k : ∀ u v, (c *ᵥ u) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ c *ᵥ v = u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v := fun u v => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hc.matrix_linear_mem_lem_2370 e]
  refine ⟨fun x => ?_, mvpoly_poly_coeff_eq_lem_76 fun u z => ?_⟩
  · have t : absDef_436 D ℝ (c *ᵥ x) = absDef_436 D ℝ x := by rw [inj_card_abs_le_lem, inj_card_abs_le_lem, ← k x, w]
    have g : complexAnalyticDef_2 D (c *ᵥ x) = c *ᵥ complexAnalyticDef_2 D x := by rw [complexAnalyticDef_2, complexAnalyticDef_2, t, (p x).1, mulVec_sub, mulVec_smul, w]
    simp only [primeDef, t, g, p, hc.matrixDef_210 e, ← mulVec_mulVec, ← hc.matrix_linear_le_of_matrix_lem_2, k, f _ (matrix_linear_eq_zero_lem_256 (prod_eq_lem_6 x) (matrix_linear_mem_lem_996 h.1 (prod_eq_lem_6 x)))]
    rw [mulVec_mulVec _ c', mul_eq_one_comm.1 e,         one_mulVec]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    simp only [core_arithmetic_eq_lem_21996, p, k, ← hc.matrix_linear_le_of_matrix_lem_2, f _ (matrix_linear_eq_zero_lem_256 (prod_eq_lem_6 u) (prod_eq_lem_6 z))]
theorem combinatorics_graph_eq_of_finrank_lem (h : ConvexMeasureNs26 D y) (core_arithmetic_eq_lem_15176 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : (-imLm : ℂ →ₗ[ℝ] ℝ) ∘ (CoreArithmeticNs20 D ℂ *ᵥ mvpolyPolyMvpolyDef_246 D y v s) = y ∧
    ((2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (PolynomialRingsNs244 D ℂ *ᵥ mvpolyPolyMvpolyDef_246 D y v s) = v ∧ reLm ∘ (BinaryPolynomial D ℂ *ᵥ mvpolyPolyMvpolyDef_246 D y v s) = reLm ∘ s := by
  obtain ⟨a, b, c⟩ := matrix_linear_eq_lem_2600 h core_arithmetic_eq_lem_15176 hs
  rw [a, b, c, matrix_linear_eq_lem_12302, matrix_linear_eq_lem_12302]
  refine ⟨?_, ?_, ?_⟩ <;> funext i <;> simp [mvpoly_poly_eq_lem_10, matrix_det_eq_lem_2]
theorem artin_galois_exists_of_submodule_lem {y' : IsPolynomialRingsEqPred490 n ℝ} {s' : IsPolynomialRingsEqPred490 n ℂ} (h : ConvexMeasureNs26 D y) (h' : ConvexMeasureNs26 D y') (hs : s ∈ G D ℂ 2) (hs' : s' ∈ G D ℂ 2) (b : IsMatrixLinearEqPred634 D μ₀ a)
    (e : matrixMatrixDef_14 a *ᵥ mvpolyPolyMvpolyDef_246 D y 0 s = mvpolyPolyMvpolyDef_246 D y' 0 s') : (coreArithmeticDef_1504 D (reLm ∘ s - reLm ∘ s') * a) *ᵥ matrix_det_eq_lem_2 ℝ D.w = matrix_det_eq_lem_2 ℝ D.w ∧
      (coreArithmeticDef_1504 D (reLm ∘ s - reLm ∘ s') * a) *ᵥ y = y' := by
  rw [matrix_linear_mem_lem_238 h hs, matrix_linear_mem_lem_238 h' hs', m₀, m₀, mulVec_add, mulVec_sub, mulVec_smul, mulVec_smul, ← matrix_linear_eq_lem_12992, matrix_linear_eq_of_matrix_lem_516, matrix_linear_eq_of_matrix_lem_516, complex_analytic_mem_lem_166 b.2.2.1 hs] at e
  have m := sub_mem (matrix_linear_mem_lem_2412 reLm hs) (matrix_linear_mem_lem_2412 reLm hs')
  have m' := sub_mem (matrix_linear_mem_lem_2412 imLm hs) (matrix_linear_mem_lem_2412 imLm hs')
  have e1 : a *ᵥ matrix_det_eq_lem_2 ℝ D.w = matrix_det_eq_lem_2 ℝ D.w + (2 : ℝ) • (reLm ∘ s - reLm ∘ s') := funext fun i => by
    have := congrArg re (congrFun e i); simp [mvpoly_poly_eq_lem_10] at this ⊢; linarith
  have e2 : a *ᵥ y = y' + (imLm ∘ s - imLm ∘ s') := funext fun i => by
    have := congrArg im (congrFun e i); simp [mvpoly_poly_eq_lem_10] at this ⊢; linarith
  generalize reLm ∘ s - reLm ∘ s' = t, imLm ∘ s - imLm ∘ s' = u at *
  have matrix_linear_eq_lem_9940 := MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 b.2.1 y (matrix_det_eq_lem_2 ℝ D.w)
  rw [e1, e2] at matrix_linear_eq_lem_9940
  simp only [matrix_linear_mem_lem_626 (k := 0) h.1, matrix_linear_mem_lem_626 (k := 0) h'.1, matrix_linear_mem_lem_626 m', matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_smul, matrix_linear_eq_zero_lem_1064 m' m, h'.2.2.2 t m] at matrix_linear_eq_lem_9940
  have matrix_linear_eq_lem_662 : u = 0 := by simpa using matrix_linear_eq_lem_9940
  simp only [← mulVec_mulVec, e1, e2, matrix_linear_eq_lem_662, coreArithmeticDef_1504, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_smul, mulVec_neg, matrix_linear_mem_lem_626 m,
    matrix_linear_eq_zero_lem_1064 m m, matrix_eq_lem_1910 t y', h'.2.2.2 t m, mulVec_zero]
  constructor <;> module
theorem size (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) (q : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) :
    ∃ (C : ℝ) (N : ℕ), ∀ a, IsMatrixLinearEqPred634 D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖matrixMatrixDef_14 a *ᵥ μ‖) ^ N := by
  obtain ⟨y₀, v₀, s₀, h, core_arithmetic_eq_lem_15176, hs, rfl⟩ := h₀
  obtain ⟨y, m, v, b, s, d, rfl⟩ := (matrix_linear_iff_lem_266 h core_arithmetic_eq_lem_15176 hs).1 q
  have hy := LinearRecurrenceNatNs8.convex_measure_le_lem_18 m
  obtain ⟨χ, p⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds
    (matrix_linear_eventually_lem_74 (D := D) (y := y) fun u q => (hy.2.2.1.choose_spec u q).2)
  obtain ⟨ε, -, l⟩ := abs_exists_lem_454 (χ := χ) hy p
  have u := det_eq_lem_126 (χ := χ) hy p
  let ρ := fun a : {a // IsMatrixLinearEqPred634 D (mvpolyPolyMvpolyDef_246 D y₀ v₀ s₀) a} => matrixMatrixDef_14 a.1 *ᵥ mvpolyPolyMvpolyDef_246 D y v s
  have k : ∀ a, ∃ c c' : CoreArithmeticNs1920 n ℝ, (∀ i j, |c' i j| ≤ 1 + ε * primeDef D χ ((-imLm : ℂ →ₗ[ℝ] ℝ) ∘ (CoreArithmeticNs20 D ℂ *ᵥ ρ a)) (Pi.single j 1)) ∧
      c = (IsNcardAbsEqZeroPred D χ)⁻¹ * (c'ᵀ * IsNcardAbsEqZeroPred D χ) ∧ ∀ v' t, v' = ((2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (PolynomialRingsNs244 D ℂ *ᵥ ρ a) →
        t = reLm ∘ s - reLm ∘ (BinaryPolynomial D ℂ *ᵥ ρ a) → a.1 = coreArithmeticDef_1504 D v' * coreArithmeticDef_1504 D (-t) * c * coreArithmeticDef_1504 D (-v) ∧
          a.1⁻¹ = coreArithmeticDef_1504 D v * c' * coreArithmeticDef_1504 D t * coreArithmeticDef_1504 D (-v') := fun a => by
    obtain ⟨y', m', v', b', s', d', e⟩ := (matrix_linear_iff_lem_266 h core_arithmetic_eq_lem_15176 hs).1 (matrix_linear_mem_lem_2376 a.2 q)
    obtain ⟨c0, c1, c2⟩ := combinatorics_graph_eq_of_finrank_lem (LinearRecurrenceNatNs8.convex_measure_le_lem_18 m') b' d'
    have A := matrix_linear_eq_lem_2506 (matrix_linear_mem_lem_2808 h core_arithmetic_eq_lem_15176 hs (neg_mem b')) (matrix_linear_eq_lem_2506 a.2 (matrix_linear_mem_lem_2808 h core_arithmetic_eq_lem_15176 hs b))
    have T := sub_mem (matrix_linear_mem_lem_2412 reLm d) (matrix_linear_mem_lem_2412 reLm d')
    have C := matrix_linear_eq_lem_2506 (matrix_linear_eq_zero_lem_306 h core_arithmetic_eq_lem_15176 hs T) A
    obtain ⟨w, z⟩ := artin_galois_exists_of_submodule_lem hy (LinearRecurrenceNatNs8.convex_measure_le_lem_18 m') d d' A (by
      rw [matrix_eq_lem_692, matrix_eq_lem_692, ← mulVec_mulVec, ← mulVec_mulVec, exp_norm_le_lem_88 hy b d, e, artin_galois_le_lem_1608 (LinearRecurrenceNatNs8.convex_measure_le_lem_18 m') b' d'])
    generalize hc : coreArithmeticDef_1504 D (reLm ∘ s - reLm ∘ s') * _ = c at C w z
    obtain ⟨c', core_arithmetic_le_lem_4728⟩ : ∃ c', c * c' = 1 := ⟨_, mul_nonsing_inv _ C.1.isUnit⟩
    obtain ⟨g1, g2⟩ := matrix_linear_eq_lem_3344 (χ := χ) hy C.2.1 core_arithmetic_le_lem_4728 w C.2.2.1
    simp only [ρ, e, c0, c1, c2]
    refine ⟨c, c', fun i j => ?_, ?_, ?_⟩
    · have := l (c' *ᵥ Pi.single j 1) i
      rwa [← g1, z, mulVec_mulVec, core_arithmetic_le_lem_4728, one_mulVec, mulVec_single_one] at this
    · rw [show c'ᵀ * IsNcardAbsEqZeroPred D χ = IsNcardAbsEqZeroPred D χ * c by
        conv_lhs => rw [← g2, ← mul_assoc, ← mul_assoc, ← transpose_mul, core_arithmetic_le_lem_4728, transpose_one, one_mul], nonsing_inv_mul_cancel_left _ _ u]
    rintro v' _ rfl rfl
    have core_arithmetic_le_lem_2850 := mul_eq_one_comm.1 core_arithmetic_le_lem_4728
    have mvpolyPolyDef_950 := (matrix_linear_mem_lem_1970 b).2.1
    have core_arithmetic_eq_lem_9840 := (matrix_linear_mem_lem_1970 b').2.1
    have prop_fld_68 := mul_eq_one_comm.1 (matrix_linear_mem_lem_1970 T).2.1
    subst hc
    generalize coreArithmeticDef_1504 D v = X, coreArithmeticDef_1504 D (-v) = X', coreArithmeticDef_1504 D v' = Y, coreArithmeticDef_1504 D (-v') = Y', coreArithmeticDef_1504 D (-(_ - _)) = Z', coreArithmeticDef_1504 D (_ - _) = Z at core_arithmetic_le_lem_2850 mvpolyPolyDef_950 core_arithmetic_eq_lem_9840 prop_fld_68 ⊢
    exact ⟨by linear_combination (norm := noncomm_ring) -(a.1 * mvpolyPolyDef_950) - core_arithmetic_eq_lem_9840 * a.1 * X * X' - Y * prop_fld_68 * Y' * a.1 * X * X',
      inv_eq_left_inv (by linear_combination (norm := noncomm_ring) X * core_arithmetic_le_lem_2850 * X' + mvpolyPolyDef_950 - X * c' * Z * Y' * a.1 * mvpolyPolyDef_950)⟩
  choose c c' linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 using k
  have Y := core_arithmetic_mem_lem_1004 (D := D) ρ (-imLm) (CoreArithmeticNs20 D ℂ)
  have V := core_arithmetic_mem_lem_1148 ρ (core_arithmetic_mem_lem_1004 (D := D) ρ ((2 : ℝ) • reLm) (PolynomialRingsNs244 D ℂ))
  have T := core_arithmetic_mem_lem_1148 (D := D) ρ (x := fun a => reLm ∘ s - reLm ∘ (BinaryPolynomial D ℂ *ᵥ ρ a)) (by
    simp only [matrix_linear_eq_lem_7996]; exact sub_mem (core_arithmetic_mem_lem_1264 ρ _) (core_arithmetic_mem_lem_1004 ρ _ _))
  have n1 : c' ∈ PolynomialRingsRingNs ρ := fun i j => core_arithmetic_mem_of_abs_lem_4 ρ (add_mem (one_mem _) (mul_mem (sum_mem_lem_1906 ρ ε) (add_mem (add_mem (add_mem (neg_mem (core_arithmetic_mem_lem_950 ρ
    (mul_mem (core_arithmetic_mem_lem_1264 ρ _) (add_mem (one_mem _) ((PolynomialRingsRingNs ρ).smul_mem (pow_mem Y 2) 2))) _ _)) (sum_mem_lem_1906 ρ _))
      (core_arithmetic_mem_lem_950 ρ (mul_mem (core_arithmetic_mem_lem_1264 ρ _) Y) _ _)) (sum_mem_lem_1906 ρ _)))) fun a => linear_recurrence_eq_lem_486 a i j
  have polynomial_rings_not_lem_24 : c ∈ PolynomialRingsRingNs ρ := (congrArg (· ∈ PolynomialRingsRingNs ρ) (funext linear_recurrence_eq_lem_500)).mpr
    (mul_mem (core_arithmetic_mem_lem_1264 ρ _) (mul_mem (show (fun a => (c' a)ᵀ) ∈ PolynomialRingsRingNs ρ from fun i j => n1 j i) (core_arithmetic_mem_lem_1264 ρ _)))
  have convexMeasureDef_106 := (congrArg (· ∈ PolynomialRingsRingNs ρ) (funext fun a => (linear_recurrence_eq_lem_320 a _ _ rfl rfl).1)).mpr (mul_mem (mul_mem (mul_mem V.1 T.2) polynomial_rings_not_lem_24) (core_arithmetic_mem_lem_1264 ρ _))
  have polynomial_rings_le_lem_1608 := (congrArg (· ∈ PolynomialRingsRingNs ρ) (funext fun a => (linear_recurrence_eq_lem_320 a _ _ rfl rfl).2)).mpr (mul_mem (mul_mem (mul_mem (core_arithmetic_mem_lem_1264 ρ _) n1) T.1) V.2)
  have matrixLinearDef_184 : ∀ f ∈ PolynomialRingsNs1260 ρ, (fun a => |f a|) ∈ PolynomialRingsNs1260 ρ := fun f h => h.imp fun _ h => h.imp fun _ h a => (abs_abs _).trans_le (h a)
  obtain ⟨C, N, z⟩ := sum_mem_lem_1228 ρ fun p : Fin n × Fin n => add_mem (matrixLinearDef_184 _ (convexMeasureDef_106 p.1 p.2)) (matrixLinearDef_184 _ (polynomial_rings_le_lem_1608 p.1 p.2))
  exact ⟨C, N, fun a m i j => (Finset.single_le_sum (f := fun p : Fin n × Fin n => |a p.1 p.2| + |a⁻¹ p.1 p.2|)
    (fun _ _ => by positivity) (Finset.mem_univ (i, j))).trans ((le_abs_self _).trans (z ⟨a, m⟩))⟩

def polynomial_rings_mem_of_mvpoly_poly_lem_112 (D : SchemesCurvesNs262 n) (μ₀ : IsPolynomialRingsEqPred490 n ℂ) : Subgroup (matrixLinearDef_768 n) where
  carrier := {γ | IsMatrixLinearEqPred634 D μ₀ (artinGaloisDef_1108 ℝ γ)}
  mul_mem' a b := (congrArg (IsMatrixLinearEqPred634 D μ₀) (matrix_eq_lem_940 _ _)).mpr (matrix_linear_eq_lem_2506 a b)
  one_mem' := (congrArg (IsMatrixLinearEqPred634 D μ₀) matrix_eq_lem_1670).mpr matrix_linear_eq_zero_lem_90
  inv_mem' a := (congrArg (IsMatrixLinearEqPred634 D μ₀) (inv_eq_right_inv (matrix_linear_eq_lem_8980 _).1)).mp (matrix_linear_eq_lem_110 a)
theorem core_arithmetic_iff_lem_760 {Γ : Subgroup (matrixLinearDef_768 n)} : SchemesCurvesGaloisNs D μ₀ Γ ↔ Γ ≤ polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀ ∧ (Γ.subgroupOf (polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀)).FiniteIndex :=
  and_congr_right fun l => ⟨fun ⟨T, f, h⟩ => by
    have := (f.preimage (polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀).subtype_injective.injOn).to_subtype
    have : Finite (polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀ ⧸ Γ.subgroupOf (polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀)) := .of_surjective
      (fun t : (polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀).subtype ⁻¹' T => QuotientGroup.mk t.1) fun q => QuotientGroup.induction_on q fun γ => by
        obtain ⟨t, a, b⟩ := h γ γ.2
        exact ⟨⟨⟨t, by simpa using (polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀).mul_mem γ.2 ((polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀).inv_mem (l _ b))⟩, a⟩, QuotientGroup.eq.2 b⟩
    exact Subgroup.finiteIndex_of_finite_quotient,
  fun _ => ⟨range fun q : polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀ ⧸ Γ.subgroupOf (polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀) => q.out.1, finite_range _, fun γ m =>
    ⟨_, ⟨QuotientGroup.mk ⟨γ, m⟩, rfl⟩, (QuotientGroup.eq (s := Γ.subgroupOf (polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀))).1
      (QuotientGroup.out_eq' (QuotientGroup.mk ⟨γ, m⟩))⟩⟩⟩
theorem polynomial_rings_eq_lem_90 : IsArtinGaloisExistsPred448 := fun _ D μ₀ h₀ => by
  refine ⟨fun _ _ a b => ⟨matrix_linear_eq_lem_2506 a b, matrix_linear_eq_lem_110 a⟩, fun μ q => ⟨fun s m => ?_, matrix_linear_exists_lem_402 h₀ q, size h₀ q⟩, fun Γ Γ' a b => ?_⟩
  · obtain ⟨y₀, v₀, s₀, h, core_arithmetic_eq_lem_15176, hs, rfl⟩ := h₀
    exact matrix_linear_mem_lem_1716 h core_arithmetic_eq_lem_15176 hs m q
  obtain ⟨-, a⟩ := core_arithmetic_iff_lem_760.1 a
  obtain ⟨-, b⟩ := core_arithmetic_iff_lem_760.1 b
  refine ⟨(Γ.subgroupOf (polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀) ⊓ Γ'.subgroupOf (polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀)).normalCore.map (polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀).subtype, ?_,
    core_arithmetic_iff_lem_760.2 ⟨Subgroup.map_subtype_le _, ?_⟩, ?_⟩
  · rintro _ ⟨γ, m, rfl⟩
    exact (Γ.subgroupOf (polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀) ⊓ Γ'.subgroupOf (polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀)).normalCore_le m
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective (polynomial_rings_mem_of_mvpoly_poly_lem_112 D μ₀).subtype_injective]
    infer_instance
  · rintro γ m _ ⟨s, q, rfl⟩
    exact ⟨_, (Subgroup.normalCore_normal _).conj_mem s q ⟨γ, m⟩, rfl⟩
end MixedShimura.S
