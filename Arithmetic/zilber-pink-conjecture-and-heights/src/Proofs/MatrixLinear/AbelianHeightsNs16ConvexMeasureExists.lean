import Proofs.ComplexAnalytic.AbelianHeightsNs16CoreArithmeticNs1810
import Proofs.MatrixLinear.MatrixLinearNs2792LinearRecurrenceNat
import Proofs.MatrixLinear.MatrixLinearNs1470CombinatoricsGraphNs1064
import Proofs.MatrixLinear.MatrixLinearNs844Lam

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.AbelianHeightsNs16
open Matrix Complex Set Filter Topology MatrixLinearNs642.B MatrixLinearNs642.MatrixLinearNs1136
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2 AbelianHeightsNs314)
open MatrixLinearNs642.MatrixLinearNs2792 (card_abs_prod_le_lem polynomial_rings_eq_of_matrix_lem_166 matrix_eq_lem_2892 matrix_linear_lt_lem_34 polynomial_rings_eq_lem_2798 matrix_linear_eq_lem_8126 mvpolyPolySumDef_28 convexMeasureDef_696 matrix_linear_eq_zero_lem_98 lin_indep_det_exists_of_matrix_lem)
open MatrixLinearNs642.MatrixLinearNs1470 (CombinatoricsGraphNs1064 MatrixLinearStruct10 matrix_eq_lem_776 core_arithmetic_iff_lem_534)
variable {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} {ξ : IsPolynomialRingsEqPred490 D.n ℂ}

theorem IsConvexMeasureExistsPred2 (h : y ∈ D.X) : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ h
theorem ArtinGaloisStruct12 (D : PolynomialRingsNs280) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem matrix_eq_lem_994 (y : IsPolynomialRingsEqPred490 D.n ℝ) : polynomial_rings_eq_of_matrix_lem_166 (ad D.L ℝ y) = D.artinGaloisDef_152 y := matrix_eq_lem_346 y
theorem core_arithmetic_ne_zero_lem_494 (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.mvpoly_poly_coeff_ne_zero_lem y = card_abs_prod_le_lem (D.artinGaloisDef_152 y) := by
  rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, card_abs_prod_le_lem, sq]
  module
theorem matrix_mem_lem_178 (y b : IsPolynomialRingsEqPred490 D.n ℝ) : D.artinGaloisDef_152 y *ᵥ mvpoly_poly_eq_lem_10 b = mvpoly_poly_eq_lem_10 (ad D.L ℝ y *ᵥ b) := funext fun i => by
  rw [← matrix_eq_lem_994]
  simp [mvpoly_poly_eq_lem_10, mulVec, dotProduct]
theorem matrix_linear_eq_of_matrix_lem_1234 {k : ℕ} (hk : k = matrixLinearDef_510 D.L y) (h : y ∈ matrix_linear_nonempty_lem_12 D.L) {B : Matrix (Fin D.n) (Fin k) ℂ} (e : polynomial_rings_eq_of_matrix_lem_166 (ad D.L ℝ y) * B = I • B)
    (r : B.rank = k) : D.mvpoly_poly_coeff_ne_zero_lem y = B * ((Bᴴ * matrix_linear_mem_lem_2370 D.L ℂ * B)⁻¹ * (Bᴴ * matrix_linear_mem_lem_2370 D.L ℂ)) := by
  subst hk
  rw [core_arithmetic_ne_zero_lem_494, ← matrix_eq_lem_994]
  exact matrix_linear_eq_lem_8126 (B := B) ⟨mem_connectedComponentIn h, e, r⟩
theorem abs_mem_of_submodule_matrix_lem_4 (hc : Lie.IsFinrankClosedConvexExistsPred) (h : y ∈ D.X) : matrixLinearDef_510 D.L D.y₀ = matrixLinearDef_510 D.L y := by
  obtain ⟨Y, -, ⟨u, a⟩, e⟩ := (hc _ D.L _ D.mem).2.2.2.2.2.1 y h
  have u' := (isUnit_iff_isUnit_det _).1 u
  rw [matrixLinearDef_510, matrixLinearDef_510, ← rank_mul_eq_right_of_isUnit_det _ _ u', a, ← e, rank_mul_eq_left_of_isUnit_det _ _ u']
theorem matrix_linear_eq_lem_9132 {b : IsPolynomialRingsEqPred490 D.n ℝ} (h : b ∈ Lie.pp D.L y) : D.artinGaloisDef_152 y *ᵥ Lie.IsMvpolyPolyMvpolyLePred2 D.L y b = -I • Lie.IsMvpolyPolyMvpolyLePred2 D.L y b := by
  have e : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ b = -b := by
    have : (1 + ad D.L ℝ y ^ 2) *ᵥ b = 0 := h
    rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec] at this
    exact eq_neg_of_add_eq_zero_right this
  rw [Lie.IsMvpolyPolyMvpolyLePred2, Lie.matrix_linear_le_of_matrix_lem_2, mulVec_add, mulVec_smul, matrix_mem_lem_178, matrix_mem_lem_178, e, show mvpoly_poly_eq_lem_10 (-b) = -mvpoly_poly_eq_lem_10 b from funext fun _ => ofReal_neg _]
  match_scalars
  · linear_combination I_mul_I
  · ring
theorem matrix_linear_eq_lem_9508 (x v : IsPolynomialRingsEqPred490 D.n ℂ) : v ᵥ* matrix_linear_mem_lem_2370 D.L ℂ ᵥ* ad D.L ℂ x = -((ad D.L ℂ x *ᵥ v) ᵥ* matrix_linear_mem_lem_2370 D.L ℂ) := by
  rw [vecMul_vecMul, eq_neg_of_add_eq_zero_right (matrix_eq_zero_lem_202 x), vecMul_neg, ← vecMul_vecMul, vecMul_transpose]
theorem matrix_linear_eq_lem_6534 (ξ : IsPolynomialRingsEqPred490 D.n ℂ) : (D.e2 ξ)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * D.e2 (-star ξ) := by
  have a : (ad D.L ℂ ξ)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * ad D.L ℂ (-star ξ) := by
    rw [show (ad D.L ℂ ξ)ᴴ = -(ad D.L ℂ (-star ξ))ᵀ from Matrix.ext fun i j => by simp [ad, Matrix.sum_apply], neg_mul]
    exact neg_eq_of_add_eq_zero_right (matrix_eq_zero_lem_202 _)
  simp only [PolynomialRingsNs280.e2, sq, conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_mul, add_mul, mul_add,
    one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, a, star_inv₀, star_ofNat]
  rw [← mul_assoc, a, mul_assoc]
theorem matrix_linear_eq_lem_8102 (ξ : IsPolynomialRingsEqPred490 D.n ℂ) : CombinatoricsGraphNs1064 D.e2 ξ := by
  have a : CombinatoricsGraphNs1064 (ad D.L ℂ) ξ := fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k).analyticAt ξ).mul analyticAt_const
  unfold PolynomialRingsNs280.e2
  simpa only [← sq] using ((CombinatoricsGraphNs1064.const 1).add a).add (CombinatoricsGraphNs1064.smul 2⁻¹ (a.mul a))
theorem convex_measure_le_of_zmod_lem {k : Type} {B : Matrix (Fin D.n) k ℂ} (w : D.artinGaloisDef_152 y *ᵥ ξ = -I • ξ) (e : D.artinGaloisDef_152 y * B = I • B) :
    D.mvpoly_poly_coeff_ne_zero_lem y * (D.e2 ξ * B) = B ∧ mvpoly_poly_eq_lem_10 y ᵥ* matrix_linear_mem_lem_2370 D.L ℂ ᵥ* (D.e2 ξ * B) = -I • ξ ᵥ* matrix_linear_mem_lem_2370 D.L ℂ ᵥ* B := by
  have c : D.artinGaloisDef_152 y * ad D.L ℂ ξ = ad D.L ℂ ξ * D.artinGaloisDef_152 y + -I • ad D.L ℂ ξ := by
    rw [← sub_eq_iff_eq_add', PolynomialRingsNs280.artinGaloisDef_152, ← matrix_linear_eq_lem_4996, ← PolynomialRingsNs280.artinGaloisDef_152, w, matrix_linear_eq_lem_13338, map_smul, matrix_linear_eq_lem_13338]
  have c1 : D.artinGaloisDef_152 y * (ad D.L ℂ ξ * B) = 0 := by
    rw [← Matrix.mul_assoc, c, Matrix.add_mul, Matrix.mul_assoc, e, Matrix.mul_smul, Matrix.smul_mul]
    module
  have c2 : D.artinGaloisDef_152 y * (ad D.L ℂ ξ * (ad D.L ℂ ξ * B)) = -I • (ad D.L ℂ ξ * (ad D.L ℂ ξ * B)) := by
    rw [← Matrix.mul_assoc, c, Matrix.add_mul, Matrix.mul_assoc, c1, Matrix.mul_zero, zero_add, Matrix.smul_mul]
  have r : mvpoly_poly_eq_lem_10 y ᵥ* matrix_linear_mem_lem_2370 D.L ℂ ᵥ* D.artinGaloisDef_152 y = 0 := by
    rw [PolynomialRingsNs280.artinGaloisDef_152, matrix_linear_eq_lem_9508, show ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ mvpoly_poly_eq_lem_10 y = 0 from funext fun i =>
      CharZero.eq_neg_self_iff.1 (congrFun (matrix_eq_lem_1910 (mvpoly_poly_eq_lem_10 y) (mvpoly_poly_eq_lem_10 y)) i), zero_vecMul, neg_zero]
  have z : ∀ (Z : Matrix (Fin D.n) k ℂ) (s : ℂ), s ≠ 0 → D.artinGaloisDef_152 y * Z = s • Z → mvpoly_poly_eq_lem_10 y ᵥ* matrix_linear_mem_lem_2370 D.L ℂ ᵥ* Z = 0 :=
    fun Z s s0 h => (smul_eq_zero_iff_right s0).1 (by rw [← vecMul_smul, ← h, ← vecMul_vecMul, r, zero_vecMul])
  simp only [PolynomialRingsNs280.e2, sq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
  constructor
  · simp only [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, sq, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, e, c1, c2, Matrix.mul_zero]
    match_scalars
    · linear_combination -I_mul_I
    · ring
  · rw [vecMul_add, vecMul_add, vecMul_smul, z _ _ I_ne_zero e, z _ _ (neg_ne_zero.2 I_ne_zero) c2, smul_zero, add_zero,
      zero_add, ← vecMul_vecMul, matrix_linear_eq_lem_9508, matrix_eq_lem_1910, neg_vecMul, neg_vecMul, neg_vecMul, neg_neg, ← PolynomialRingsNs280.artinGaloisDef_152, w,
      smul_vecMul, smul_vecMul]

theorem matrix_linear_prop_lem_1014 : IsComplexAnalyticEqPred286 := fun hc co D => by
  obtain ⟨B, C₀, IsCoreArithmeticLtPred24, hB⟩ := MatrixLinearStruct10 D.mem
  have e0 : D.artinGaloisDef_152 D.y₀ * B = I • B := matrix_eq_lem_776 fun v => by
    rw [← mulVec_mulVec, smul_mulVec]
    exact (hB _).2 ⟨v, rfl⟩
  have linear_recurrence_eq_lem_96 : IsFrame D.L D.y₀ D.y₀ B := ⟨ArtinGaloisStruct12 D, (congrArg (· * B) (matrix_eq_lem_994 _)).trans e0, le_antisymm (rank_le_width B)
    (le_trans (by rw [IsCoreArithmeticLtPred24, rank_one, Fintype.card_fin]) (rank_mul_le_right C₀ B))⟩
  have matrixLinearDef_936 : (Bᴴ * matrix_linear_mem_lem_2370 D.L ℂ * B).det ≠ 0 := MatrixLinearNs642.MatrixLinearNs2792.matrixMatrixDef_4 linear_recurrence_eq_lem_96
  have s0 := matrix_linear_eq_of_matrix_lem_1234 rfl D.mem (B := B) linear_recurrence_eq_lem_96.2.1 linear_recurrence_eq_lem_96.2.2
  have i0 := mul_nonsing_inv_cancel_left _ (Bᴴ * matrix_linear_mem_lem_2370 D.L ℂ) matrixLinearDef_936.isUnit
  have core_arithmetic_le_lem_4728 := nonsing_inv_mul _ matrixLinearDef_936.isUnit
  have s1 : D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = B * ((Bᴴ * matrix_linear_mem_lem_2370 D.L ℂ * B)⁻¹ * Bᴴ) * matrix_linear_mem_lem_2370 D.L ℂ := by simp only [s0, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc] at core_arithmetic_le_lem_4728
  generalize (Bᴴ * matrix_linear_mem_lem_2370 D.L ℂ * B)⁻¹ * (Bᴴ * matrix_linear_mem_lem_2370 D.L ℂ) = C at s0 i0 core_arithmetic_le_lem_4728
  generalize (Bᴴ * matrix_linear_mem_lem_2370 D.L ℂ * B)⁻¹ * Bᴴ = H at s1
  have matrix_det_deriv_eq_lem_18 : ∀ y, matrix_norm_sum_eq_lem D B y = D.e2 (D.co D.y₀ y) * B := fun _ => rfl
  have detDef_26 : ∀ (g : CoreArithmeticNs1920 D.n ℂ) y, (C * (g * matrix_norm_sum_eq_lem D B y)).det = D.detDef_26 g y := fun g y => by
    have := det_one_add_mul_comm B ((C * (g * matrix_norm_sum_eq_lem D B y) - 1) * C)
    rw [Matrix.mul_assoc _ C, core_arithmetic_le_lem_4728, Matrix.mul_one, add_sub_cancel] at this
    rw [← this, PolynomialRingsNs280.detDef_26, s0, matrix_det_deriv_eq_lem_18]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    congr 1
    abel
  refine ⟨B, fun F => I • mvpoly_poly_eq_lem_10 D.y₀ ᵥ* matrix_linear_mem_lem_2370 D.L ℂ ᵥ* (of F * (C * of F)⁻¹ * H), fun F => (C * of F).det, _,
    norm_pos_iff.2 matrixLinearDef_936, fun F => ?_, ⟨C, fun _ => rfl⟩, fun y hy => ?_⟩
  · have a := (CombinatoricsGraphNs1064.const C).mul (CombinatoricsGraphNs1064.polynomial_rings_eq_lem_6 F)
    exact ⟨a.det, fun d => AnalyticAt.pi fun i => analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun k _ =>
      (analyticAt_const (v := (mvpoly_poly_eq_lem_10 D.y₀ ᵥ* matrix_linear_mem_lem_2370 D.L ℂ) k)).mul ((((CombinatoricsGraphNs1064.polynomial_rings_eq_lem_6 F).mul (a.core_arithmetic_eq_lem_90 d)).mul (CombinatoricsGraphNs1064.const H)) k i))⟩
  obtain ⟨b, hb, rfl⟩ := (hc _ D.L _ D.mem).1.surjOn hy
  have c1 := ((co D _ (ArtinGaloisStruct12 D)).2.2 b hb).1
  have w := matrix_linear_eq_lem_9132 hb.1
  have f1 := ((hc _ D.L _ D.mem).2.2.2.2.2.2 b hb).2.1 B linear_recurrence_eq_lem_96
  rw [← c1] at w f1
  generalize Lie.MatrixLinearNs1182 D.L D.y₀ b = y at hy w f1
  clear hb c1 hB IsCoreArithmeticLtPred24
  replace f1 : IsFrame D.L D.y₀ y (matrix_norm_sum_eq_lem D B y) := f1
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := convex_measure_le_of_zmod_lem w e0
  have c2 : C * matrix_norm_sum_eq_lem D B y = 1 := by
    have := congrArg (C * ·) abelianHeightsDef_260
    simp only [s0, ← Matrix.mul_assoc C, core_arithmetic_le_lem_4728, Matrix.one_mul] at this
    rw [matrix_det_deriv_eq_lem_18, ← Matrix.mul_assoc]
    exact this
  have g1 : ((matrix_norm_sum_eq_lem D B y)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * matrix_norm_sum_eq_lem D B y).det ≠ 0 := MatrixLinearNs642.MatrixLinearNs2792.matrixMatrixDef_4 f1
  have s2 := matrix_linear_eq_of_matrix_lem_1234 (abs_mem_of_submodule_matrix_lem_4 hc hy) (IsConvexMeasureExistsPred2 hy) (B := matrix_norm_sum_eq_lem D B y) f1.2.1 f1.2.2
  have k : ∀ F : Matrix (Fin D.n) (Fin (matrixLinearDef_510 D.L D.y₀)) ℂ, D.mvpoly_poly_coeff_ne_zero_lem y * F = matrix_norm_sum_eq_lem D B y * (C * (D.mvpoly_poly_coeff_ne_zero_lem y * F)) := fun F => by
    obtain ⟨Z, z⟩ : ∃ Z, D.mvpoly_poly_coeff_ne_zero_lem y * F = matrix_norm_sum_eq_lem D B y * Z := ⟨_, (congrArg (· * F) s2).trans (Matrix.mul_assoc _ _ _)⟩
    rw [z, ← Matrix.mul_assoc C, c2, Matrix.one_mul]
  have g2 : ((matrix_norm_sum_eq_lem D B y)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * matrix_norm_sum_eq_lem D B y).det = (Bᴴ * matrix_linear_mem_lem_2370 D.L ℂ * B).det * D.detDef_26 (D.e2 (-star (D.co D.y₀ y))) y := by
    rw [← detDef_26, ← det_mul, ← Matrix.mul_assoc _ C, i0, ← Matrix.mul_assoc, Matrix.mul_assoc Bᴴ, ← matrix_linear_eq_lem_6534, ← Matrix.mul_assoc,
      ← conjTranspose_mul]
    rfl
  have coreArithmeticDef_2204 : ((matrix_norm_sum_eq_lem D B y)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * matrix_norm_sum_eq_lem D B y).det * (C * (D.mvpoly_poly_coeff_ne_zero_lem y * B)).det = star (Bᴴ * matrix_linear_mem_lem_2370 D.L ℂ * B).det := by
    rw [← det_mul, Matrix.mul_assoc, ← k, ← Matrix.mul_assoc, core_arithmetic_ne_zero_lem_494, ← matrix_eq_lem_994, polynomial_rings_eq_lem_2798 (B := matrix_norm_sum_eq_lem D B y) (mvpolyPolySumDef_28 y) f1.2.1,
      ← det_conjTranspose,
      ← Matrix.mul_one (Bᴴ * _ * B), ← c2, ← Matrix.mul_assoc, i0]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, matrix_linear_eq_zero_lem_98, Matrix.mul_assoc]
  refine ⟨f1, (congrArg (IsFrame D.L D.y₀ y) (k B)).mpr (det_norm_eq_of_matrix_lem_4 f1 (right_ne_zero_of_mul
    (coreArithmeticDef_2204.trans_ne (star_ne_zero.2 matrixLinearDef_936)))), ?_, (congrArg _ g2).trans (norm_mul _ _), fun g => detDef_26 g y, fun F f => ?_⟩
  · have := congrArg norm coreArithmeticDef_2204
    rw [g2, norm_mul, norm_mul, norm_star, mul_assoc, mul_eq_left₀ (norm_ne_zero_iff.2 matrixLinearDef_936), mul_comm] at this
    exact this
  have linear_recurrence_eq_lem_486 := k (of F)
  rw [core_arithmetic_ne_zero_lem_494, ← matrix_eq_lem_994, matrix_linear_lt_lem_34 (D := polynomial_rings_eq_of_matrix_lem_166 _) f.2.1] at linear_recurrence_eq_lem_486
  clear k g1 g2 coreArithmeticDef_2204 s2 c2 abelianHeightsDef_260 detDef_26 i0 core_arithmetic_le_lem_4728 s0 matrixLinearDef_936 linear_recurrence_eq_lem_96 e0 f1
  have d : (C * of F).det ≠ 0 := lin_indep_det_exists_of_matrix_lem (le_antisymm (rank_le_card_width _) (by
    rw [Fintype.card_fin]
    exact (f.2.2.symm.trans (congrArg rank linear_recurrence_eq_lem_486)).trans_le (rank_mul_le_right _ _)))
  refine ⟨?_, _, d, linear_recurrence_eq_lem_486, rfl⟩
  have linear_recurrence_eq_lem_500 : of F * (C * of F)⁻¹ = D.e2 (D.co D.y₀ y) * B := (congrArg (· * _) linear_recurrence_eq_lem_486).trans
    (mul_nonsing_inv_cancel_right _ _ d.isUnit)
  have linear_recurrence_eq_lem_320 : D.co D.y₀ y ᵥ* matrix_linear_mem_lem_2370 D.L ℂ ᵥ* D.artinGaloisDef_152 D.y₀ = I • D.co D.y₀ y ᵥ* matrix_linear_mem_lem_2370 D.L ℂ := by
    rw [PolynomialRingsNs280.artinGaloisDef_152, matrix_linear_eq_lem_9508, ← PolynomialRingsNs280.artinGaloisDef_152, w, smul_vecMul, neg_smul, neg_neg]
  refine vecMul_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_14 (R := ℂ) D.mem).isUnit) ?_
  simp only [linear_recurrence_eq_lem_500]
  rw [← vecMul_vecMul _ _ H, complexAnalyticDef_38, smul_vecMul (-I), smul_smul, mul_neg, I_mul_I, neg_neg, one_smul,
    vecMul_vecMul _ B, vecMul_vecMul _ (B * H), ← s1, PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, sq, vecMul_neg, vecMul_smul, vecMul_add, vecMul_smul,
    ← vecMul_vecMul _ (D.artinGaloisDef_152 _), linear_recurrence_eq_lem_320, smul_vecMul, linear_recurrence_eq_lem_320]
  match_scalars
  linear_combination -I_mul_I

theorem matrix_linear_iff_lem_66 (h : y ∈ matrix_linear_nonempty_lem_12 D.L) : (ξ ∈ LinearMap.range (D.pm y).mulVecLin ↔ D.artinGaloisDef_152 y *ᵥ ξ = -I • ξ) ∧
    (D.artinGaloisDef_152 y *ᵥ ξ = -I • ξ → D.pm y *ᵥ ξ = ξ) := by
  have a : D.artinGaloisDef_152 y *ᵥ ξ = -I • ξ → D.pm y *ᵥ ξ = ξ := fun w => by
    simp only [PolynomialRingsNs280.pm, sq, smul_mulVec, sub_mulVec, ← mulVec_mulVec, w, mulVec_smul]
    match_scalars
    linear_combination -I_mul_I
  refine ⟨⟨?_, fun w => ⟨ξ, a w⟩⟩, a⟩
  rintro ⟨v, rfl⟩
  have c := convexMeasureDef_696 h
  rw [matrix_eq_lem_994, pow_three] at c
  rw [mulVecLin_apply, mulVec_mulVec, ← smul_mulVec]
  congr 1
  simp only [PolynomialRingsNs280.pm, sq, mul_smul_comm, mul_sub, c]
  match_scalars
  · ring
  · linear_combination (2 : ℂ)⁻¹ * I_mul_I
theorem matrix_linear_mem_lem_1790 (w : D.artinGaloisDef_152 y *ᵥ ξ = -I • ξ) : (fun i => (ξ i).re) ∈ Lie.pp D.L y ∧ Lie.IsMvpolyPolyMvpolyLePred2 D.L y (fun i => (ξ i).re) = ξ := by
  rw [← matrix_eq_lem_994] at w
  have a : ad D.L ℝ y *ᵥ (fun i => (ξ i).re) = fun i => (ξ i).im := funext fun i => by
    simpa [mulVec, dotProduct] using congrArg re (congrFun w i)
  have b : ad D.L ℝ y *ᵥ (fun i => (ξ i).im) = -fun i => (ξ i).re := funext fun i => by
    simpa [mulVec, dotProduct] using congrArg im (congrFun w i)
  refine ⟨show (1 + ad D.L ℝ y ^ 2) *ᵥ _ = 0 by rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec, a, b, add_neg_cancel],
    funext fun i => ?_⟩
  rw [Lie.IsMvpolyPolyMvpolyLePred2, Lie.matrix_linear_le_of_matrix_lem_2, a]
  exact Complex.ext (by simp [mvpoly_poly_eq_lem_10]) (by simp [mvpoly_poly_eq_lem_10])
theorem matrix_linear_mem_lem_690 (y b : IsPolynomialRingsEqPred490 D.n ℝ) : (fun i => (Lie.IsMvpolyPolyMvpolyLePred2 D.L y b i).re) = b := funext fun i => by simp [Lie.IsMvpolyPolyMvpolyLePred2, mvpoly_poly_eq_lem_10]
theorem matrix_linear_prop_lem_1934 (h : y ∈ matrix_linear_nonempty_lem_12 D.L) {b : IsPolynomialRingsEqPred490 D.n ℝ} (hb : b ∈ Lie.pp D.L y) :
    (Lie.matrixMatrixDef_250 D.L y * (1 - ad D.L ℝ b ^ 2)).IsHermitian := by
  have e : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ b = -b := by
    have : (1 + ad D.L ℝ y ^ 2) *ᵥ b = 0 := hb
    rw [add_mulVec, one_mulVec, sq, ← mulVec_mulVec] at this
    exact eq_neg_of_add_eq_zero_right this
  have c1 := matrix_linear_eq_lem_4996 (L := D.L) y b
  have c2 := matrix_linear_eq_lem_4996 (L := D.L) y (ad D.L ℝ y *ᵥ b)
  have matrix_linear_eq_lem_12938 := h.1
  have combinatoricsGraphDef_634 := matrix_eq_zero_lem_202 (L := D.L) b
  have q : (Lie.matrixMatrixDef_250 D.L y)ᵀ = Lie.matrixMatrixDef_250 D.L y := h.2.1.eq
  rw [e, matrix_linear_eq_lem_13338 (-b), map_neg, ← matrix_linear_eq_lem_13338, c1] at c2
  have t : Lie.matrixMatrixDef_250 D.L y * ad D.L ℝ b = (ad D.L ℝ b)ᵀ * Lie.matrixMatrixDef_250 D.L y := by
    rw [Lie.matrixMatrixDef_250, two_smul]
    generalize (ad D.L ℝ b)ᵀ = N' at combinatoricsGraphDef_634
    generalize ad D.L ℝ b = N at c2 combinatoricsGraphDef_634
    generalize ad D.L ℝ y = A at c2 matrix_linear_eq_lem_12938
    have z0 : A * A * N * (A * A) + A * A * N * (A * A) = -(A * N * A) := by
      linear_combination (norm := noncomm_ring) A * c2 * A + matrix_linear_eq_lem_12938 * N * A + A * N * matrix_linear_eq_lem_12938
    have matrix_linear_mem_lem_1776 : A * N * A + A * N * A = -(A * A * N * (A * A)) := by
      linear_combination (norm := noncomm_ring) A * z0 * A - matrix_linear_eq_lem_12938 * N * (A * A * A + A * A * A) + A * N * matrix_linear_eq_lem_12938 + A * N * matrix_linear_eq_lem_12938
    have z : A * N * A = 0 := smul_right_injective _ (three_ne_zero' ℝ) (by
      show (3 : ℝ) • _ = (3 : ℝ) • _
      linear_combination (norm := module) matrix_linear_mem_lem_1776 + matrix_linear_mem_lem_1776 - z0)
    have matrix_linear_ne_zero_lem_38 : N + A * A * N + N * (A * A) = 0 := by linear_combination (norm := noncomm_ring) z + z - c2
    linear_combination (norm := noncomm_ring) combinatoricsGraphDef_634 * (1 + (A ^ 2 + A ^ 2)) - matrix_linear_mem_lem_2370 D.L ℝ * (matrix_linear_ne_zero_lem_38 + matrix_linear_ne_zero_lem_38)
  refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
  rw [mul_sub, mul_one, sq, ← mul_assoc, t, transpose_sub, transpose_mul, transpose_mul, transpose_transpose, q,
    mul_assoc]
theorem cont_det_mem_lem {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] : Continuous (ad D.L R) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
theorem cont_eq_lem_274 : Continuous D.mvpoly_poly_coeff_ne_zero_lem := by
  have a : Continuous D.artinGaloisDef_152 := cont_det_mem_lem.comp (continuous_pi fun i => continuous_ofReal.comp (continuous_apply i))
  exact (((a.const_smul I).add (a.pow 2)).const_smul (2 : ℂ)⁻¹).neg

theorem norm_exists_lem_134 : IsMatrixLinearEqPred1564 := fun hc co fr D => by
  obtain ⟨B, T, d, _, -, matrix_linear_eq_lem_6810, -, h⟩ := fr D
  obtain ⟨norm_exists_lem_166, -, IsMvpolyPolyCardExistsPred10, cl, -⟩ := hc _ D.L _ D.mem
  have c1 := fun b hb => ((co D _ (ArtinGaloisStruct12 D)).2.2 b hb).1
  have im : D.co D.y₀ '' D.X = Lie.IsMvpolyPolyMvpolyLePred2 D.L D.y₀ '' Lie.core_arithmetic_mem_lem_4 D.L D.y₀ := by
    rw [PolynomialRingsNs280.X, ← norm_exists_lem_166.image_eq, image_image]
    exact image_congr c1
  have cr : Continuous fun (ξ : IsPolynomialRingsEqPred490 D.n ℂ) i => (ξ i).re := by fun_prop
  have matrix_deriv_coeff_eq_lem := (cont_det_mem_lem (D := D) (R := ℝ)).comp cr
  refine ⟨ContinuousOn.congr (f := fun y => T (D.mvpoly_poly_coeff_ne_zero_lem y * of B :)) (fun y hy => ?_)
    fun y hy => ((h y hy).2.2.2.2.2 _ (h y hy).2.1).1.symm, ?_, cl, ⟨{ξ | ∀ v ∈ Metric.sphere (0 : IsPolynomialRingsEqPred490 D.n ℝ) 1,
      0 < v ⬝ᵥ (Lie.matrixMatrixDef_250 D.L D.y₀ * (1 - ad D.L ℝ (fun i => (ξ i).re) ^ 2)) *ᵥ v}, ?_, ?_⟩,
    fun ξ => Lie.MatrixLinearNs1182 D.L D.y₀ fun i => (ξ i).re, ?_, fun y hy => ?_⟩
  · exact (ContinuousAt.comp (f := fun y => (D.mvpoly_poly_coeff_ne_zero_lem y * of B : Matrix _ _ ℂ)) ((matrix_linear_eq_lem_6810 _).2 (norm_ne_zero_iff.1
      (left_ne_zero_of_mul_eq_one (h y hy).2.2.1))).continuousAt
        (cont_eq_lem_274.matrix_mul continuous_const).continuousAt).continuousWithinAt
  · rw [im]
    refine (IsMvpolyPolyCardExistsPred10.isCompact_closure.image ?_).isBounded.subset (image_mono subset_closure)
    unfold Lie.IsMvpolyPolyMvpolyLePred2 Lie.matrix_linear_le_of_matrix_lem_2 mvpoly_poly_eq_lem_10 mulVec dotProduct
    fun_prop
  · have := continuous_snd.dotProduct (((continuous_const (y := Lie.matrixMatrixDef_250 D.L D.y₀)).mul ((continuous_const (y := 1)).sub
      ((matrix_deriv_coeff_eq_lem.comp (continuous_fst (Y := IsPolynomialRingsEqPred490 D.n ℝ))).pow 2))).matrix_mulVec continuous_snd)
    exact isOpen_iff_eventually.2 fun ξ u => (isCompact_sphere _ _).eventually_forall_of_forall_eventually
      fun v core_arithmetic_eq_lem_15176 => (this.tendsto (ξ, v)).eventually_const_lt (u v core_arithmetic_eq_lem_15176)
  · rw [im]
    refine Subset.antisymm (forall_mem_image.2 fun b hb => ⟨fun v core_arithmetic_eq_lem_15176 => ?_, (matrix_linear_iff_lem_66 D.mem).1.2 (matrix_linear_eq_lem_9132 hb.1)⟩)
      fun ξ ⟨u, w⟩ => ?_
    · rw [matrix_linear_mem_lem_690]
      exact hb.2.dotProduct_mulVec_pos (ne_zero_of_mem_unit_sphere ⟨v, core_arithmetic_eq_lem_15176⟩)
    obtain ⟨a, e⟩ := matrix_linear_mem_lem_1790 ((matrix_linear_iff_lem_66 D.mem).1.1 w)
    refine ⟨_, ⟨a, PosDef.of_dotProduct_mulVec_pos (matrix_linear_prop_lem_1934 D.mem a) fun v core_arithmetic_eq_lem_15176 => ?_⟩, e⟩
    have n := norm_pos_iff.2 core_arithmetic_eq_lem_15176
    have := u (‖v‖⁻¹ • v) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    exact (mul_pos_iff_of_pos_left (inv_pos.2 n)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 n)).1 this)
  · have c2 := (continuous_const (y := (1 : CoreArithmeticNs1920 D.n ℝ))).sub matrix_deriv_coeff_eq_lem
    simp only [Lie.MatrixLinearNs1182, Matrix.inv_def, Ring.inverse_eq_inv', smul_mul_assoc, smul_mulVec]
    refine (c2.matrix_det.continuousOn.inv₀ ?_).smul
      ((c2.matrix_adjugate.mul (continuous_const.add matrix_deriv_coeff_eq_lem)).matrix_mulVec continuous_const).continuousOn
    rw [im]
    rintro _ ⟨b, hb, rfl⟩
    have := hb.2.det_pos.ne'
    rw [show 1 - ad D.L ℝ b ^ 2 = (1 + ad D.L ℝ b) * (1 - ad D.L ℝ b) by noncomm_ring, ← mul_assoc, det_mul] at this
    exact (congrArg (fun b => (1 - ad D.L ℝ b).det) (matrix_linear_mem_lem_690 _ b)).trans_ne (right_ne_zero_of_mul this)
  · obtain ⟨b, hb, rfl⟩ := norm_exists_lem_166.surjOn hy
    simp only [c1 b hb, matrix_linear_mem_lem_690]

theorem matrix_linear_eq_lem_3836 : IsComplexAnalyticEqPred2 := fun fr ch D => by
  obtain ⟨B, T, d, _, -, matrix_linear_eq_lem_6810, -, h⟩ := fr D
  obtain ⟨c1, -, -, ⟨O, o, e⟩, ψ, c2, matrix_linear_eq_lem_12938⟩ := ch D
  have p : Differentiable ℂ fun ξ => D.pm D.y₀ *ᵥ ξ := (D.pm D.y₀).mulVecLin.toContinuousLinearMap.differentiable
  have fx : ∀ ξ ∈ D.co D.y₀ '' D.X, D.pm D.y₀ *ᵥ ξ = ξ := fun ξ u => (matrix_linear_iff_lem_66 D.mem).2 ((matrix_linear_iff_lem_66 D.mem).1.1 (e.le u).2)
  have nb : ∀ ξ ∈ D.co D.y₀ '' D.X, (fun ξ => D.pm D.y₀ *ᵥ ξ) ⁻¹' (D.co D.y₀ '' D.X) ∈ 𝓝 ξ := fun ξ u =>
    mem_of_superset ((o.preimage p.continuous).mem_nhds (mem_of_eq_of_mem (s := O) (fx ξ u) (e.le u).1))
      fun x v => e.ge ⟨v, x, rfl⟩
  refine ⟨fun g => ⟨_, fun ξ _ => ((((CombinatoricsGraphNs1064.const (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * g)).mul (matrix_linear_eq_lem_8102 ξ)).mul (CombinatoricsGraphNs1064.const (D.mvpoly_poly_coeff_ne_zero_lem D.y₀))).add
    (CombinatoricsGraphNs1064.const (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀))).det.differentiableAt.differentiableWithinAt, fun _ _ => rfl⟩,
    fun f ⟨φ, f1, f2⟩ => ⟨(f1.continuousOn.comp c1 (mapsTo_image _ _)).congr f2,
      ⟨_, fun ξ u => MatrixLinearNs642.MatrixLinearNs844.matrix_linear_eq_lem_6810 (f1.comp p.differentiableOn (mapsTo_preimage _ _)) (nb ξ u),
        fun y hy => (f2 y hy).trans (congrArg φ (fx _ ⟨y, hy, rfl⟩).symm)⟩, fun γ a => ?_⟩, fun ι f f1 f2 => ?_⟩
  · have k := fun y hy => (h _ (a.2.le ⟨y, hy, rfl⟩)).2.2.2.2.2 _ (matrix_linear_prop_lem_1724 a (h y hy).1)
    refine ⟨_, f1.comp (f := fun ξ => T (artinGaloisDef_1108 ℂ γ * (D.e2 ξ * of B) :)) (forall_mem_image.2 fun y hy => ?_)
      (forall_mem_image.2 fun y hy => ⟨_, a.2.le ⟨y, hy, rfl⟩, (k y hy).1.symm⟩),
      fun y hy => (f2 _ (a.2.le ⟨y, hy, rfl⟩)).trans (congrArg φ (k y hy).1.symm)⟩
    obtain ⟨u, u0, -, u1⟩ := (k y hy).2
    exact (AnalyticAt.comp (f := fun ξ i j => (artinGaloisDef_1108 ℂ γ * (D.e2 ξ * of B)) i j) ((matrix_linear_eq_lem_6810 _).2 (u1.trans_ne u0))
      ((CombinatoricsGraphNs1064.const _).mul ((matrix_linear_eq_lem_8102 _).mul (CombinatoricsGraphNs1064.const _))).coreArithmeticDef_34).differentiableAt.differentiableWithinAt
  · choose φ f1 linear_recurrence_eq_lem_228 using f1
    refine ⟨fun ξ => ∑' i, φ i (D.pm D.y₀ *ᵥ ξ), fun ξ u => ?_, fun y hy => tsum_congr fun i =>
      (linear_recurrence_eq_lem_228 i y hy).trans (congrArg _ (fx _ ⟨y, hy, rfl⟩).symm)⟩
    obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := f2 (1 + (‖ψ (D.pm D.y₀ *ᵥ ξ)‖ + 1))
    refine (MatrixLinearNs642.MatrixLinearNs844.sum_eq_of_diff_on_diff_lem_4 (fun i => ((f1 i).comp p.differentiableOn (mapsTo_preimage _ _)).mono inter_subset_left)
      (inter_mem (nb ξ u) (((c2.comp p.continuous.continuousOn (mapsTo_preimage _ _)).continuousAt
        (nb ξ u)).norm.eventually_le_const (lt_add_one _))) abelianHeightsDef_260 ?_).differentiableAt.differentiableWithinAt
    rintro i x ⟨⟨y, hy, v⟩, b⟩
    refine (congrArg norm ((linear_recurrence_eq_lem_228 i y hy).trans (congrArg _ v)).symm).trans_le (complexAnalyticDef_38 i y hy (add_le_add_right ?_ _))
    exact (congrArg norm ((matrix_linear_eq_lem_12938 y hy).symm.trans (congrArg ψ v))).trans_le b

end PureShimura.AbelianHeightsNs16
