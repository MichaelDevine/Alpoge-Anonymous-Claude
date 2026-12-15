import Proofs.MatrixLinear.SMatrixLinearEqPart2

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.S
open Matrix Complex PureShimura PureShimura.L Set
open OptimalSubvarieties (matrixMatrixDef_14)
variable {n m k : ℕ} {D : SchemesCurvesNs262 n} {y y₀ v : IsPolynomialRingsEqPred490 n ℝ} {s u ξ ν μ : IsPolynomialRingsEqPred490 n ℂ}

theorem diff_prop_of_deriv_lem_2 {M N : CoreArithmeticNs1920 n ℝ} (h : ∀ u ∈ G D ℝ k, M *ᵥ u = N *ᵥ u) (q : u ∈ G D ℂ k) : matrixMatrixDef_14 M *ᵥ u = matrixMatrixDef_14 N *ᵥ u := by
  rw [matrix_linear_iff_lem_1276 u, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, matrix_linear_eq_of_matrix_lem_516, matrix_linear_eq_of_matrix_lem_516, matrix_linear_eq_of_matrix_lem_516, matrix_linear_eq_of_matrix_lem_516, h _ (matrix_linear_mem_lem_2412 _ q), h _ (matrix_linear_mem_lem_2412 _ q)]
theorem schemes_curves_eq_zero_of_submodule_lem (h : ∀ f : ℂ →ₗ[ℝ] ℝ, f ∘ u = 0) : u = 0 := by rw [matrix_linear_iff_lem_1276 u, h, h, matrix_linear_eq_zero_lem_54]; simp
theorem matrix_linear_mem_lem_114 (q : u ∈ G D ℂ k) : ad D.L ℂ (m₀ D y) *ᵥ u = -I • ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ u - ((2 : ℂ)⁻¹ * k) • u := by
  rw [m₀, matrix_linear_eq_lem_7996, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, sub_mulVec, smul_mulVec, smul_mulVec, ← W, submodule_iff_lem_66.1 q, smul_smul]
theorem CoreArithmeticNs3006 {x : IsPolynomialRingsEqPred490 n ℂ} (h : x ∈ G D ℂ 0) (e : ad D.L ℂ x *ᵥ ξ = -ξ) : ad D.L ℂ x *ᵥ CoreArithmeticNs20 D ℂ *ᵥ ξ = -(CoreArithmeticNs20 D ℂ *ᵥ ξ) ∧
    ad D.L ℂ x *ᵥ PolynomialRingsNs244 D ℂ *ᵥ ξ = -(PolynomialRingsNs244 D ℂ *ᵥ ξ) := by
  have := matrix_linear_exists_lem_284 (D := D) x ξ
  simp only [e, matrix_linear_eq_zero_lem_1528 h, sum_eq_zero_lem_176, zero_mulVec, add_zero, mulVec_neg] at this
  exact ⟨this.1.symm, this.2.1.symm⟩
theorem matrix_linear_eq_zero_lem_1652 (c : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ) (e : ad D.L ℂ μ *ᵥ ξ = -ξ) :
    ad D.L ℂ ξ * coreArithmeticDef_2384 (ad D.L ℂ μ) = 0 ∧ ad D.L ℂ ξ ^ 3 = 0 :=
  (sum_le_lem_4 c (by rw [← matrix_linear_eq_lem_4996, e, matrix_linear_eq_lem_11984])).imp_right And.right
theorem matrix_linear_eq_zero_lem_228 (c : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ) (e : ad D.L ℂ μ *ᵥ ν = ν) : coreArithmeticDef_2384 (ad D.L ℂ μ) * ad D.L ℂ ν = 0 := by
  have k := matrix_linear_eq_lem_4996 (L := D.L) μ ν
  rw [e] at k
  have := (sum_le_lem_4 (H := -ad D.L ℂ μ) (W := ad D.L ℂ ν) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.1
  rwa [coreArithmeticDef_1290, neg_mul_neg, neg_add_eq_sub] at this
theorem matrix_linear_eq_lem_13214 (core_arithmetic_eq_lem_15176 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : MatrixLinearNs2814 D.L (e2 D s * e2 D (mvpoly_poly_eq_lem_10 v)) ∧
    e2 D s * e2 D (mvpoly_poly_eq_lem_10 v) * (e2 D (-mvpoly_poly_eq_lem_10 v) * e2 D (-s)) = 1 ∧ mvpolyPolyMvpolyDef_246 D y v s = (e2 D s * e2 D (mvpoly_poly_eq_lem_10 v)) *ᵥ m₀ D y :=
  have a := matrix_linear_eq_lem_6778 (matrix_linear_eq_zero_lem_726 hs)
  have b := matrix_linear_eq_lem_6778 (matrix_linear_eq_zero_lem_726 (PolynomialRingsNs96 core_arithmetic_eq_lem_15176))
  ⟨a.1.mul b.1, by rw [mul_assoc, ← mul_assoc (e2 D (mvpoly_poly_eq_lem_10 v)), b.2, one_mul, a.2], by rw [matrix_linear_mem_lem_868, matrix_linear_eq_lem_12188 hs, mulVec_mulVec]⟩
section
variable (h : ConvexMeasureNs26 D y)
include h
theorem submodule_eq_zero_lem_24 : m₀ D y ∈ G D ℂ 0 := sub_mem (Submodule.smul_mem _ _ (PolynomialRingsNs96 (k := 0) h.1)) (Submodule.smul_mem _ _ polynomial_rings_lt_lem_158)
theorem coreArithmeticDef_42 (q : u ∈ G D ℂ 1) : ad D.L ℂ (m₀ D y) *ᵥ ad D.L ℂ (m₀ D y) *ᵥ u = -(ad D.L ℂ (m₀ D y) *ᵥ u) := by
  have := diff_prop_of_deriv_lem_2 (M := ad D.L ℝ y * ad D.L ℝ y) (N := (-4⁻¹ : ℝ) • 1) (fun v m => by
    have := (h.2.2.1.choose_spec v m).1
    rw [smul_mulVec, pow_two] at this
    rw [smul_mulVec, one_mulVec]; linear_combination (norm := module) (4⁻¹ : ℝ) • this) q
  rw [matrix_eq_lem_692, matrix_linear_eq_lem_11946, ← mulVec_mulVec, show matrixMatrixDef_14 ((-4⁻¹ : ℝ) • 1 : CoreArithmeticNs1920 n ℝ) = (-4⁻¹ : ℂ) • 1 by
    ext i j; by_cases e : i = j <;> simp [matrixMatrixDef_14, e], smul_mulVec, one_mulVec] at this
  rw [matrix_linear_mem_lem_114 (matrix_linear_mem_lem_996 (submodule_eq_zero_lem_24 h) q), matrix_linear_mem_lem_114 q, mulVec_sub, mulVec_smul, mulVec_smul, this]
  match_scalars <;> ring_nf
  rw [I_sq]; norm_num
theorem IsCoreArithmeticLePred4 (q : u ∈ G D ℂ 2) : ad D.L ℂ (m₀ D y) *ᵥ u = -u := by rw [matrix_linear_mem_lem_114 q, matrix_linear_eq_lem_6646 (normSumDef_16 h) _ q, matrix_linear_eq_zero_lem_1714 h]; simp
theorem matrix_linear_eq_lem_10042 : ad D.L ℂ (m₀ D y) * ad D.L ℂ (m₀ D y) * ad D.L ℂ (m₀ D y) = ad D.L ℂ (m₀ D y) := matrix_eq_lem_776 fun u => by
  have a := PolynomialRingsNs96 (k := 0) h.1
  have := diff_prop_of_deriv_lem_2 (M := ad D.L ℝ y * (ad D.L ℝ y * ad D.L ℝ y)) (N := ad D.L ℝ (-y)) (fun v m => by
    rw [← pow_three, (h.2.1 v m).1, matrix_linear_eq_lem_11984, neg_mulVec]) (matrix_abs_lt_lem_2 u)
  rw [matrix_eq_lem_692, matrix_eq_lem_692, matrix_linear_eq_lem_11946, matrix_linear_eq_lem_11946, matrix_linear_eq_zero_lem_1172, matrix_linear_eq_lem_11984, neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at this
  rw [← matrix_linear_exists_lem_22 (D := D) u]
  simp only [← mulVec_mulVec, mulVec_add, coreArithmeticDef_42 h (prod_eq_lem_6 u), IsCoreArithmeticLePred4 h (log_sum_prod_exists_lem u), mulVec_neg, neg_neg, matrix_linear_mem_lem_114 (matrix_abs_lt_lem_2 u), matrix_linear_mem_lem_114 (matrix_linear_mem_lem_996 a (matrix_abs_lt_lem_2 u)),
    matrix_linear_mem_lem_114 (matrix_linear_mem_lem_996 a (matrix_linear_mem_lem_996 a (matrix_abs_lt_lem_2 u))), mulVec_smul, this, Nat.cast_zero, mul_zero, zero_smul, sub_zero]
  match_scalars <;> simp
theorem matrix_linear_mem_lem_1496 (q : u ∈ G D ℂ 1) : coreArithmeticDef_2384 (ad D.L ℂ (m₀ D y)) *ᵥ u = -(ad D.L ℂ (m₀ D y) *ᵥ u) := by
  rw [coreArithmeticDef_2384, smul_mulVec, sub_mulVec, ← mulVec_mulVec, coreArithmeticDef_42 h q]; module
theorem matrix_linear_mem_lem_336 (q : v ∈ G D ℝ 1) : ((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ mvpoly_poly_eq_lem_10 v) = v := by
  rw [matrix_linear_mem_lem_114 (PolynomialRingsNs96 q), matrix_linear_eq_lem_12302]; funext i; simp [mvpoly_poly_eq_lem_10]
end
theorem polyDef_8 (h : μ ∈ matrix_linear_nonempty_lem_12 D) : ad D.L ℂ μ * ad D.L ℂ μ * ad D.L ℂ μ = ad D.L ℂ μ := by
  obtain ⟨y, v, s, h, core_arithmetic_eq_lem_15176, hs, rfl⟩ := h
  obtain ⟨a, b, c⟩ := matrix_linear_eq_lem_13214 (y := y) core_arithmetic_eq_lem_15176 hs
  have b' := mul_eq_one_comm.1 b
  have := matrix_linear_eq_lem_10042 h
  rw [← mvpolyPolyMvpolyDef_246, c, a.matrix_linear_eq_lem_11628 b]
  generalize e2 D s * e2 D (mvpoly_poly_eq_lem_10 v) = g, e2 D (-mvpoly_poly_eq_lem_10 v) * e2 D (-s) = g', ad D.L ℂ (m₀ D y) = M at *
  linear_combination (norm := noncomm_ring) g * this * g' + g * M * b' * M * g' * g * M * g' + g * M * M * b' * M * g'
def SchemesCurvesNs116 (D : SchemesCurvesNs262 n) (μ₀ ξ μ : IsPolynomialRingsEqPred490 n ℂ) : Prop := ad D.L ℂ μ *ᵥ (μ - (μ₀ + ξ)) = μ - (μ₀ + ξ)
theorem SchemesCurvesNs116.map {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {g : CoreArithmeticNs1920 n ℂ} (t : SchemesCurvesNs116 D μ₀ ξ μ) (a : MatrixLinearNs2814 D.L g) : SchemesCurvesNs116 D (g *ᵥ μ₀) (g *ᵥ ξ) (g *ᵥ μ) := by
  rw [SchemesCurvesNs116, ← mulVec_add, ← mulVec_sub, ← a.matrix_linear_le_of_matrix_lem_2, t]
section
variable (h₀ : ConvexMeasureNs26 D y₀) (h : ConvexMeasureNs26 D y) (x0 : ξ ∈ G D ℂ 0) (e : ad D.L ℂ (m₀ D y₀) *ᵥ ξ = -ξ) (t : SchemesCurvesNs116 D (m₀ D y₀) ξ (m₀ D y))
include h₀ h x0 e t
theorem PolynomialRingsNs120 (q : u ∈ G D ℂ 1) : ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) ∈ G D ℂ 1 ∧
    ad D.L ℂ (m₀ D y₀) *ᵥ ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) = -(ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ)) ∧
    ad D.L ℂ (m₀ D y) *ᵥ ad D.L ℂ u *ᵥ (m₀ D y₀ + ξ) = ad D.L ℂ (m₀ D y) *ᵥ u := by
  have a := congrArg (· *ᵥ u) (matrix_linear_eq_zero_lem_1652 (matrix_linear_eq_lem_10042 h₀) e).1
  have b := congrArg (· *ᵥ u) (matrix_linear_eq_zero_lem_228 (matrix_linear_eq_lem_10042 h) t)
  have k := add_mem (submodule_eq_zero_lem_24 h₀) x0
  simp only [← mulVec_mulVec, matrix_linear_mem_lem_1496 h₀ q, matrix_linear_mem_lem_1496 h (matrix_linear_mem_lem_996 (sub_mem (submodule_eq_zero_lem_24 h) k) q), mulVec_neg, zero_mulVec, neg_eq_zero] at a b
  rw [matrix_linear_eq_lem_7996, sub_mulVec, mulVec_sub, coreArithmeticDef_42 h q, sub_eq_zero] at b
  rw [matrix_eq_lem_1910 u, mulVec_neg, mulVec_neg, ← b, neg_neg, neg_neg]
  exact ⟨neg_mem (matrix_linear_mem_lem_996 k q), by rw [matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, coreArithmeticDef_42 h₀ q, matrix_linear_eq_lem_128 _ ξ, e, a, matrix_linear_eq_lem_11984, neg_mulVec]; abel, rfl⟩
theorem IsMatrixLinearEqZeroPred34 {χ : IsPolynomialRingsEqPred490 n ℝ} (p₀ : MatrixLinearNs2040 D y₀ χ) (p : MatrixLinearNs2040 D y χ) (q : u ∈ G D ℂ 1) (f : ad D.L ℂ (m₀ D y₀) *ᵥ u = -u) :
    ad D.L ℂ (mvpoly_poly_eq_lem_10 (((-2 : ℝ) • reLm : ℂ →ₗ[ℝ] ℝ) ∘ (ad D.L ℂ (m₀ D y) *ᵥ u))) *ᵥ (m₀ D y₀ + ξ) = u := by
  have core_arithmetic_eq_lem_15176 := matrix_linear_mem_lem_2412 ((-2 : ℝ) • reLm) (matrix_linear_mem_lem_996 (submodule_eq_zero_lem_24 h) q)
  have r := matrix_linear_mem_lem_336 h core_arithmetic_eq_lem_15176
  obtain ⟨a, b, c⟩ := PolynomialRingsNs120 h₀ h x0 e t (PolynomialRingsNs96 core_arithmetic_eq_lem_15176)
  rw [← c] at r
  generalize ad D.L ℂ (mvpoly_poly_eq_lem_10 _) *ᵥ (m₀ D y₀ + ξ) = u' at a b r ⊢
  have d := sub_mem a q
  have d' := matrix_linear_mem_lem_996 (submodule_eq_zero_lem_24 h) d
  have z : ad D.L ℂ (m₀ D y) *ᵥ (u' - u) = 0 := by
    have e1 := coreArithmeticDef_42 h d
    have e2 : reLm ∘ (ad D.L ℂ (m₀ D y) *ᵥ (u' - u)) = 0 := funext fun i => by
      simpa [mulVec_sub, sub_eq_zero] using congrFun r i
    generalize ad D.L ℂ (m₀ D y) *ᵥ (u' - u) = x at *
    have matrix_linear_eq_lem_9940 := matrix_linear_mem_lem_336 h (matrix_linear_mem_lem_2412 imLm d')
    rw [matrix_linear_iff_lem_1276 x, e2, matrix_linear_eq_zero_lem_54, zero_add] at e1 ⊢
    rw [mulVec_smul, ← smul_neg, smul_right_inj I_ne_zero] at e1
    rw [e1] at matrix_linear_eq_lem_9940
    rw [show imLm ∘ x = 0 from funext fun i => by have := congrFun matrix_linear_eq_lem_9940 i; simp [mvpoly_poly_eq_lem_10] at this ⊢; linarith, matrix_linear_eq_zero_lem_54, smul_zero]
  have z' : ad D.L ℂ (m₀ D y₀) *ᵥ (u' - u) = -(u' - u) := by rw [mulVec_sub, b, f]; abel
  rw [matrix_linear_mem_lem_114 d] at z z'
  have matrix_linear_ne_zero_lem_38 : matrixMatrixDef_14 (ad D.L ℝ y₀ + ad D.L ℝ y) *ᵥ (u' - u) = 0 := smul_right_injective _ (neg_ne_zero.2 I_ne_zero) (by
    rw [← matrix_linear_eq_lem_7480, matrix_linear_eq_lem_11946, show mvpoly_poly_eq_lem_10 (y₀ + y) = mvpoly_poly_eq_lem_10 y₀ + mvpoly_poly_eq_lem_10 y from map_add (matrixLinearDef_406 n) _ _, matrix_linear_eq_lem_7480, add_mulVec]
    linear_combination (norm := module) z + z')
  refine sub_eq_zero.1 (schemes_curves_eq_zero_of_submodule_lem fun φ => by_contra fun c => (add_pos (p₀ _ (matrix_linear_mem_lem_2412 φ d) c) (p _ (matrix_linear_mem_lem_2412 φ d) c)).ne' ?_)
  rw [← dotProduct_add, ← mulVec_add, ← add_mulVec, ← matrix_linear_mem_of_matrix_lem_36 φ (_ + _), matrix_linear_ne_zero_lem_38, show φ ∘ (0 : IsPolynomialRingsEqPred490 n ℂ) = 0 from funext fun _ => φ.map_zero]
  simp
theorem MatrixLinearNs352 (core_arithmetic_eq_lem_15176 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) (f : ad D.L ℂ (mvpoly_poly_eq_lem_10 v) *ᵥ (m₀ D y₀ + ξ) = u) :
    SchemesCurvesNs116 D (m₀ D y₀) (ξ + u + (s + (2 : ℂ)⁻¹ • ad D.L ℂ (mvpoly_poly_eq_lem_10 v) *ᵥ u)) (mvpolyPolyMvpolyDef_246 D y v s) := by
  obtain ⟨a, -, c⟩ := matrix_linear_eq_lem_13214 (y := y) core_arithmetic_eq_lem_15176 hs
  have q := f ▸ (PolynomialRingsNs120 h₀ h x0 e t (PolynomialRingsNs96 core_arithmetic_eq_lem_15176)).1
  have z : absDef_436 D ℂ ξ = 0 := by rw [← neg_neg ξ, ← e, ← mulVec_neg, matrix_linear_eq_zero_lem_242]
  have := t.map a
  rw [SchemesCurvesNs116, ← c, ← mulVec_add] at this
  rw [SchemesCurvesNs116, show m₀ D y₀ + (ξ + u + _) = (e2 D s * e2 D (mvpoly_poly_eq_lem_10 v)) *ᵥ (m₀ D y₀ + ξ) from ?_, this]
  simp only [matrix_linear_eq_lem_12188 hs, ← mulVec_mulVec]
  simp only [e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, f, mulVec_add (ad D.L ℂ s), mulVec_smul, matrix_linear_eq_zero_lem_260 hs q,
    matrix_linear_eq_zero_lem_1064 hs (matrix_linear_eq_zero_lem_256 (PolynomialRingsNs96 core_arithmetic_eq_lem_15176) q), matrix_eq_lem_1910 s ξ, matrix_eq_lem_1910 s (m₀ D y₀), IsCoreArithmeticLePred4 h₀ hs, matrix_linear_eq_lem_6646 (normSumDef_16 h) ξ hs, z]
  module
end
end MixedShimura.S
