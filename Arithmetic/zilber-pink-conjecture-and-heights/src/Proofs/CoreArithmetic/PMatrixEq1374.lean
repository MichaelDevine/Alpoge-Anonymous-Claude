import Proofs.TensorLiouville.CombinatoricsGraphNs1064AbsPred2
import Proofs.TensorLiouville.NMatrixLinearLe
import Proofs.MatrixLinear.MatrixLinearNs2792LinearRecurrenceNat

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.P
open Matrix Complex MatrixLinearNs642.B MatrixLinearNs642.MatrixLinearNs2792
open PureShimura.N (MatrixLinearNs34 IsTensorLiouvilleMemPred2 PolynomialRingsMapsNs IsArtinGaloisExistsPred448)

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {P Q M N A W g g' : Matrix κ κ ℂ}
theorem matrix_eq_lem_1374 (h : A * P = Q) (X : Matrix κ κ ℂ) : A * (P * X) = Q * X := by rw [← mul_assoc, h]
def computable_eq_lem_48 (P M : Matrix κ κ ℂ) : Matrix κ κ ℂ := P * M * P + (1 - P)
theorem matrix_linear_eq_lem_13306 (h : P * P = P) (M N : Matrix κ κ ℂ) : computable_eq_lem_48 P (M * P * N) = computable_eq_lem_48 P M * computable_eq_lem_48 P N := by
  simp only [computable_eq_lem_48, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, h, matrix_eq_lem_1374 h, mul_one, one_mul]
  abel
theorem core_arithmetic_eq_lem_5366 (h : P * M * P = P * N * P) : computable_eq_lem_48 P M = computable_eq_lem_48 P N := by rw [computable_eq_lem_48, h, computable_eq_lem_48]
theorem core_arithmetic_eq_zero_lem_1030 (h : P * M * P = P) : computable_eq_lem_48 P M = 1 := by rw [computable_eq_lem_48, h, add_sub_cancel]
theorem matrix_linear_eq_zero_of_det_lem (h : A ^ 3 = -A) (e : A * W = (2 * I) • W ∨ W * A = (2 * I) • W) : W = 0 := by
  have : (2 * I) • (2 * I) • (2 * I) • W = -((2 * I) • W) := by
    rcases e with e | e
    · simpa only [pow_three, mul_assoc, e, Matrix.mul_smul, neg_mul] using congrArg (· * W) h
    · simpa only [pow_three, ← mul_assoc, e, Matrix.smul_mul, mul_neg] using congrArg (W * ·) h
  rw [smul_smul, smul_smul, eq_neg_iff_add_eq_zero, ← add_smul,
    show 2 * I * (2 * I) * (2 * I) + 2 * I = -6 * I by linear_combination 8 * I * I_mul_I] at this
  exact (smul_eq_zero.1 this).resolve_left (mul_ne_zero (by norm_num) I_ne_zero)
structure CombinatoricsGraphNs820 (P Q g : Matrix κ κ ℂ) : Prop where
  u : IsUnit g.det
  p : P * P = P
  q : Q * Q = Q
  a : Q * (g * P) = g * P
  b : P * (g⁻¹ * Q) = g⁻¹ * Q
theorem CombinatoricsGraphNs820.det (h : CombinatoricsGraphNs820 P Q g) (e : P * g' * Q = P * g') (M : Matrix κ κ ℂ) :
    (computable_eq_lem_48 P (g' * M * g)).det = (computable_eq_lem_48 P (g' * g)).det * (computable_eq_lem_48 Q M).det := by
  have i := mul_nonsing_inv_cancel_left _ Q h.u
  have e1 : computable_eq_lem_48 P (g⁻¹ * Q * M * g) = 1 + g⁻¹ * Q * (Q * (M - 1) * (g * P)) := by
    simp only [computable_eq_lem_48, mul_sub, sub_mul, ← mul_assoc, mul_one]
    rw [mul_assoc P g⁻¹, h.b, mul_assoc g⁻¹ Q Q, h.q, mul_assoc (g⁻¹ * Q) g P, mul_assoc g⁻¹ Q (g * P), h.a,
      nonsing_inv_mul_cancel_left _ _ h.u]
    abel
  have e2 : computable_eq_lem_48 Q M = 1 + Q * (M - 1) * (g * P) * (g⁻¹ * Q) := by
    rw [mul_assoc, mul_assoc g, h.b, i, computable_eq_lem_48, mul_sub, sub_mul, mul_one, h.q]
    abel
  rw [e2, det_one_add_mul_comm, ← e1, ← det_mul, ← matrix_linear_eq_lem_13306 h.p]
  refine congrArg _ (core_arithmetic_eq_lem_5366 ?_)
  rw [← mul_assoc (g' * g * P), ← mul_assoc (g' * g * P), mul_assoc (g' * g), h.b, mul_assoc g' g, i]
  simp only [← mul_assoc, e]
theorem CombinatoricsGraphNs820.core_arithmetic_eq_lem_90 (h : CombinatoricsGraphNs820 P Q g) (e : P * g' * Q = P * g') : computable_eq_lem_48 P (g' * g) * (g⁻¹ * Q) = P * g' := by
  rw [computable_eq_lem_48, add_mul, sub_mul, mul_assoc, h.b, one_mul, sub_self, add_zero, mul_assoc, mul_assoc,
    mul_nonsing_inv_cancel_left _ Q h.u, ← mul_assoc, e]
theorem CombinatoricsGraphNs820.matrix_linear_eventually_lem_2 (h : CombinatoricsGraphNs820 P Q g) (e : P * g' * Q = P * g') :
    (computable_eq_lem_48 P (g' * g)).det • Q = g * (adjugate (computable_eq_lem_48 P (g' * g)) * (P * g')) := by
  have := h.core_arithmetic_eq_lem_90 e
  generalize computable_eq_lem_48 P (g' * g) = G at this ⊢
  rw [← this, ← mul_assoc G.adjugate, adjugate_mul, Matrix.smul_mul, one_mul, Matrix.mul_smul,
    mul_nonsing_inv_cancel_left _ Q h.u]
end

variable {D : PolynomialRingsNs280} {x y y' : IsPolynomialRingsEqPred490 D.n ℝ} {g g' : CoreArithmeticNs1920 D.n ℂ}

theorem matrix_eq_lem_994 (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.artinGaloisDef_152 y = polynomial_rings_eq_of_matrix_lem_166 (ad D.L ℝ y) := by
  ext p q; simp [PolynomialRingsNs280.artinGaloisDef_152, mvpoly_poly_eq_lem_10, ad, Matrix.sum_apply]
theorem core_arithmetic_ne_zero_lem_494 (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.mvpoly_poly_coeff_ne_zero_lem y = card_abs_prod_le_lem (D.artinGaloisDef_152 y) := by rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, card_abs_prod_le_lem, sq]; module
theorem IsConvexMeasureExistsPred2 (h : y ∈ D.X) : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ h
theorem mvpoly_poly_coeff_le_lem_62 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem IsCoreArithmeticLtPred24 (h : y ∈ D.X) : D.artinGaloisDef_152 y ^ 3 = -D.artinGaloisDef_152 y := by rw [matrix_eq_lem_994]; exact convexMeasureDef_696 (IsConvexMeasureExistsPred2 h)
theorem core_arithmetic_mem_lem_558 (h : y ∈ D.X) : D.artinGaloisDef_152 y * D.mvpoly_poly_coeff_ne_zero_lem y = I • D.mvpoly_poly_coeff_ne_zero_lem y := by rw [core_arithmetic_ne_zero_lem_494]; exact matrix_eq_lem_2892 (IsCoreArithmeticLtPred24 h)
theorem matrix_eq_lem_360 (h : y ∈ D.X) : D.mvpoly_poly_coeff_ne_zero_lem y * D.artinGaloisDef_152 y = I • D.mvpoly_poly_coeff_ne_zero_lem y := by
  rw [← core_arithmetic_mem_lem_558 h, core_arithmetic_ne_zero_lem_494, card_abs_prod_le_lem]
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, mul_neg, neg_mul, mul_assoc]
theorem core_arithmetic_mem_lem_670 {W : CoreArithmeticNs1920 D.n ℂ} (e : D.artinGaloisDef_152 y * W = I • W) : D.mvpoly_poly_coeff_ne_zero_lem y * W = W := by rw [core_arithmetic_ne_zero_lem_494]; exact matrix_linear_lt_lem_34 e
theorem matrix_linear_eq_lem_7698 (h : y ∈ D.X) : D.mvpoly_poly_coeff_ne_zero_lem y * D.mvpoly_poly_coeff_ne_zero_lem y = D.mvpoly_poly_coeff_ne_zero_lem y := core_arithmetic_mem_lem_670 (core_arithmetic_mem_lem_558 h)
theorem matrixLinearDef_184 (h : y ∈ D.X) {w : IsPolynomialRingsEqPred490 D.n ℂ} (e : D.artinGaloisDef_152 y *ᵥ w = I • w) : ad D.L ℂ w * D.mvpoly_poly_coeff_ne_zero_lem y = 0 := matrix_linear_eq_zero_of_det_lem (IsCoreArithmeticLtPred24 h) (Or.inl (by
  have := matrix_linear_eq_lem_4996 (L := D.L) (mvpoly_poly_eq_lem_10 y) w
  rw [← PolynomialRingsNs280.artinGaloisDef_152, e, matrix_linear_eq_lem_13338, map_smul, ← matrix_linear_eq_lem_13338] at this
  rw [← mul_assoc, eq_add_of_sub_eq this.symm, add_mul, mul_assoc, core_arithmetic_mem_lem_558 h, Matrix.mul_smul, Matrix.smul_mul]
  module))
theorem poly_prop_of_coeff_lem_4 (h : y ∈ D.X) {w : IsPolynomialRingsEqPred490 D.n ℂ} (e : D.pm y *ᵥ w = w) : D.mvpoly_poly_coeff_ne_zero_lem y * D.e2 w = D.mvpoly_poly_coeff_ne_zero_lem y := by
  have c := IsCoreArithmeticLtPred24 h
  rw [pow_three] at c
  have a : D.artinGaloisDef_152 y * D.pm y = -I • D.pm y := by
    simp only [PolynomialRingsNs280.pm, sq, Matrix.mul_smul, mul_sub, c]
    match_scalars
    · ring
    · linear_combination (2 : ℂ)⁻¹ * I_mul_I
  have := matrix_linear_eq_lem_4996 (L := D.L) (mvpoly_poly_eq_lem_10 y) w
  rw [← PolynomialRingsNs280.artinGaloisDef_152, show D.artinGaloisDef_152 y *ᵥ w = -I • w by rw [← e, mulVec_mulVec, a, smul_mulVec], matrix_linear_eq_lem_13338, map_smul, ← matrix_linear_eq_lem_13338] at this
  have z : D.mvpoly_poly_coeff_ne_zero_lem y * ad D.L ℂ w = 0 := matrix_linear_eq_zero_of_det_lem (IsCoreArithmeticLtPred24 h) (Or.inr (by
    rw [mul_assoc, eq_sub_of_add_eq' (eq_sub_iff_add_eq.1 this), mul_sub, ← mul_assoc, matrix_eq_lem_360 h, Matrix.mul_smul,
      Matrix.smul_mul]
    module))
  rw [PolynomialRingsNs280.e2, mul_add, mul_add, mul_one, sq, Matrix.mul_smul, ← mul_assoc, z, zero_mul, smul_zero, add_zero, add_zero]

theorem matrix_linear_eq_lem_120 (hx : x ∈ D.X) (a : MatrixLinearNs34 D g) (t : IsTensorLiouvilleMemPred2 D g x y) : CombinatoricsGraphNs820 (D.mvpoly_poly_coeff_ne_zero_lem x) (D.mvpoly_poly_coeff_ne_zero_lem y) g := by
  obtain ⟨hy, e⟩ := t
  have s : D.artinGaloisDef_152 y = ad D.L ℂ (mvpoly_poly_eq_lem_10 y - g *ᵥ mvpoly_poly_eq_lem_10 x) + ad D.L ℂ (g *ᵥ mvpoly_poly_eq_lem_10 x) := by
    rw [matrix_linear_eq_lem_13338, matrix_linear_eq_lem_13338, ← map_add, sub_add_cancel]; rfl
  generalize mvpoly_poly_eq_lem_10 y - g *ᵥ mvpoly_poly_eq_lem_10 x = w at e s
  have z := matrixLinearDef_184 hy (w := w) (by rw [← e, mulVec_mulVec, core_arithmetic_mem_lem_558 hy, smul_mulVec])
  have b : D.artinGaloisDef_152 x * (g⁻¹ * D.mvpoly_poly_coeff_ne_zero_lem y) = I • (g⁻¹ * D.mvpoly_poly_coeff_ne_zero_lem y) := by
    rw [← Matrix.mul_smul, ← core_arithmetic_mem_lem_558 hy, s, add_mul, z, zero_add, ← nonsing_inv_mul_cancel_left g (D.artinGaloisDef_152 x * _) a.1,
      ← mul_assoc g, PolynomialRingsNs280.artinGaloisDef_152, a.2, mul_assoc, mul_nonsing_inv_cancel_left _ _ a.1]
  have z' := matrixLinearDef_184 hx (w := g⁻¹ *ᵥ w) (by rw [← e, mulVec_mulVec w g⁻¹, mulVec_mulVec, b, smul_mulVec])
  have c := a.2 (g⁻¹ *ᵥ w)
  rw [mulVec_mulVec, mul_nonsing_inv _ a.1, one_mulVec] at c
  refine ⟨a.1, matrix_linear_eq_lem_7698 hx, matrix_linear_eq_lem_7698 hy, core_arithmetic_mem_lem_670 ?_, core_arithmetic_mem_lem_670 b⟩
  rw [← mul_assoc, s, add_mul, ← c, ← a.2, add_mul, mul_assoc, z', mul_zero, zero_add, mul_assoc, ← PolynomialRingsNs280.artinGaloisDef_152, core_arithmetic_mem_lem_558 hx,
    Matrix.mul_smul]

variable (D) in
def matrix_linear_le_lem_12 (M : CoreArithmeticNs1920 D.n ℂ) : CoreArithmeticNs1920 D.n ℂ := (matrix_linear_mem_lem_2370 D.L ℂ)⁻¹ * (Mᴴ * matrix_linear_mem_lem_2370 D.L ℂ)
theorem det_eq_lem_170 : IsUnit (matrix_linear_mem_lem_2370 D.L ℂ).det := (det_ne_zero_lem_14 D.mem).isUnit
theorem zmod_eq_lem_358 (M N : CoreArithmeticNs1920 D.n ℂ) : matrix_linear_le_lem_12 D (M * N) = matrix_linear_le_lem_12 D N * matrix_linear_le_lem_12 D M := by
  simp only [matrix_linear_le_lem_12, conjTranspose_mul, mul_assoc, mul_nonsing_inv_cancel_left _ _ det_eq_lem_170]
theorem integral_lt_lem_6 (M N : CoreArithmeticNs1920 D.n ℂ) : matrix_linear_le_lem_12 D (M + N) = matrix_linear_le_lem_12 D M + matrix_linear_le_lem_12 D N := by simp only [matrix_linear_le_lem_12, conjTranspose_add, mul_add, add_mul]
theorem convex_measure_eq_lem_3852 (c : ℂ) (M : CoreArithmeticNs1920 D.n ℂ) : matrix_linear_le_lem_12 D (c • M) = star c • matrix_linear_le_lem_12 D M := by
  simp only [matrix_linear_le_lem_12, conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]
theorem core_arithmetic_eq_lem_4198 (M : CoreArithmeticNs1920 D.n ℂ) : matrix_linear_le_lem_12 D (-M) = -matrix_linear_le_lem_12 D M := by simp only [matrix_linear_le_lem_12, conjTranspose_neg, mul_neg, neg_mul]
theorem polynomial_rings_lt_lem_178 : matrix_linear_le_lem_12 D 1 = 1 := by rw [matrix_linear_le_lem_12, conjTranspose_one, one_mul, nonsing_inv_mul _ det_eq_lem_170]
theorem det_tot_deg_le_of_mvpoly_poly_lem_2 (M : CoreArithmeticNs1920 D.n ℂ) : ‖(matrix_linear_le_lem_12 D M).det‖ = ‖M.det‖ := by
  rw [matrix_linear_le_lem_12, det_mul, det_mul, mul_left_comm, det_nonsing_inv_mul_det _ det_eq_lem_170, mul_one, det_conjTranspose, norm_star]
theorem core_arithmetic_eq_lem_15402 (Z : IsPolynomialRingsEqPred490 D.n ℂ) : matrix_linear_le_lem_12 D (ad D.L ℂ Z) = ad D.L ℂ (-star Z) := by
  have e : (ad D.L ℂ Z)ᴴ = (ad D.L ℂ (star Z))ᵀ := by ext p q; simp [ad, Matrix.sum_apply]
  rw [matrix_linear_le_lem_12, e, eq_neg_of_add_eq_zero_left (matrix_eq_zero_lem_202 (L := D.L) (star Z)), mul_neg, nonsing_inv_mul_cancel_left _ _ det_eq_lem_170, matrix_linear_eq_lem_13338, matrix_linear_eq_lem_13338, map_neg]
theorem core_arithmetic_eq_lem_590 (y : IsPolynomialRingsEqPred490 D.n ℝ) : star (mvpoly_poly_eq_lem_10 y) = mvpoly_poly_eq_lem_10 y := funext fun _ => conj_ofReal _
theorem core_arithmetic_eq_lem_25490 (y : IsPolynomialRingsEqPred490 D.n ℝ) : matrix_linear_le_lem_12 D (D.mvpoly_poly_coeff_ne_zero_lem y) = D.mvpoly_poly_coeff_ne_zero_lem y := by
  have e : matrix_linear_le_lem_12 D (D.artinGaloisDef_152 y) = -D.artinGaloisDef_152 y := by rw [PolynomialRingsNs280.artinGaloisDef_152, core_arithmetic_eq_lem_15402, core_arithmetic_eq_lem_590, matrix_linear_eq_lem_13338, map_neg, matrix_linear_eq_lem_13338]
  simp [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, sq, core_arithmetic_eq_lem_4198, convex_measure_eq_lem_3852, integral_lt_lem_6, zmod_eq_lem_358, e]
theorem det_norm_eq_lem_4 (Z : IsPolynomialRingsEqPred490 D.n ℂ) : matrix_linear_le_lem_12 D (D.e2 Z) = D.e2 (-star Z) := by
  simp only [PolynomialRingsNs280.e2, sq, integral_lt_lem_6, convex_measure_eq_lem_3852, zmod_eq_lem_358, polynomial_rings_lt_lem_178, core_arithmetic_eq_lem_15402, star_inv₀, star_ofNat]
theorem det_norm_eq_lem_24 (y : IsPolynomialRingsEqPred490 D.n ℝ) (M : CoreArithmeticNs1920 D.n ℂ) : ‖(computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem y) (matrix_linear_le_lem_12 D M)).det‖ = ‖(computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem y) M).det‖ := by
  rw [← det_tot_deg_le_of_mvpoly_poly_lem_2 (computable_eq_lem_48 _ M)]
  simp only [computable_eq_lem_48, sub_eq_add_neg, integral_lt_lem_6, zmod_eq_lem_358, core_arithmetic_eq_lem_4198, polynomial_rings_lt_lem_178, core_arithmetic_eq_lem_25490, mul_assoc]
theorem CombinatoricsGraphNs820.matrix_linear_le_lem_12 (h : CombinatoricsGraphNs820 (D.mvpoly_poly_coeff_ne_zero_lem x) (D.mvpoly_poly_coeff_ne_zero_lem y) g) : D.mvpoly_poly_coeff_ne_zero_lem x * matrix_linear_le_lem_12 D g * D.mvpoly_poly_coeff_ne_zero_lem y = D.mvpoly_poly_coeff_ne_zero_lem x * matrix_linear_le_lem_12 D g := by
  simpa only [zmod_eq_lem_358, core_arithmetic_eq_lem_25490] using congrArg (P.matrix_linear_le_lem_12 D) h.a

variable (D) in
abbrev E (y : IsPolynomialRingsEqPred490 D.n ℝ) : CoreArithmeticNs1920 D.n ℂ := D.e2 (D.co D.y₀ y)
theorem det_norm_eq_lem_22 (g : CoreArithmeticNs1920 D.n ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.detDef_26 g y = (computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) (g * E D y)).det := by
  rw [computable_eq_lem_48, ← mul_assoc]; rfl
theorem core_arithmetic_eq_lem_4392 (y : IsPolynomialRingsEqPred490 D.n ℝ) : matrixMatrixDef_4 D y = ‖(computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) (matrix_linear_le_lem_12 D (E D y) * E D y)).det‖ := by
  rw [← det_norm_eq_lem_22, det_norm_eq_lem_4]; rfl
theorem core_arithmetic_mem_lem_812 {γ : matrixLinearDef_768 D.n} (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) : MatrixLinearNs34 D (IsAbsPropPred2 D γ) ∧ matrix_linear_le_lem_12 D (IsAbsPropPred2 D γ) * IsAbsPropPred2 D γ = 1 ∧
    ∀ y ∈ D.X, IsTensorLiouvilleMemPred2 D (IsAbsPropPred2 D γ) y (arithmeticAction γ y) := by
  refine ⟨⟨isUnit_det_of_right_inverse (matrix_linear_eq_lem_8980 γ).1, matrix_linear_eq_lem_11240 h⟩, ?_, fun y hy => ⟨h.2.subset ⟨y, hy, rfl⟩, ?_⟩⟩
  · rw [matrix_linear_le_lem_12, show (IsAbsPropPred2 D γ)ᴴ = (artinGaloisDef_1108 ℂ γ)ᵀ from Matrix.ext fun _ _ => star_intCast _, mul_assoc]
    exact (congrArg _ (det_ne_zero_lem_166 h)).trans (nonsing_inv_mul _ det_eq_lem_170)
  · rw [show mvpoly_poly_eq_lem_10 (arithmeticAction γ y) = IsAbsPropPred2 D γ *ᵥ mvpoly_poly_eq_lem_10 y from funext fun i => by simp [mvpoly_poly_eq_lem_10, arithmeticAction, IsAbsPropPred2, mulVec, dotProduct], sub_self,
      mulVec_zero]

variable (ch : PolynomialRingsMapsNs) (artinGaloisDef_260 : IsArtinGaloisExistsPred448)
include ch artinGaloisDef_260
theorem artin_galois_eq_lem_7100 (hy : y ∈ D.X) : MatrixLinearNs34 D (E D y) ∧ IsTensorLiouvilleMemPred2 D (E D y) D.y₀ y ∧ D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * E D y = D.mvpoly_poly_coeff_ne_zero_lem D.y₀ :=
  have h := ((ch D).1 _ mvpoly_poly_coeff_le_lem_62).2 y hy
  ⟨(artinGaloisDef_260 D).1 _ (((artinGaloisDef_260 D).2.2 _ mvpoly_poly_coeff_le_lem_62).2.1 _ h.1), h.2.1, poly_prop_of_coeff_lem_4 mvpoly_poly_coeff_le_lem_62 h.1⟩
theorem core_arithmetic_mem_lem_278 (hy : y ∈ D.X) : CombinatoricsGraphNs820 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) (D.mvpoly_poly_coeff_ne_zero_lem y) (E D y) := matrix_linear_eq_lem_120 mvpoly_poly_coeff_le_lem_62 (artin_galois_eq_lem_7100 ch artinGaloisDef_260 hy).1 (artin_galois_eq_lem_7100 ch artinGaloisDef_260 hy).2.1
theorem polynomialRingsDef_1072 (hy : y ∈ D.X) : D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * D.mvpoly_poly_coeff_ne_zero_lem y = (E D y)⁻¹ * D.mvpoly_poly_coeff_ne_zero_lem y := by
  rw [← (core_arithmetic_mem_lem_278 ch artinGaloisDef_260 hy).b, ← matrix_eq_lem_1374 (artin_galois_eq_lem_7100 ch artinGaloisDef_260 hy).2.2 (_ * _), mul_nonsing_inv_cancel_left _ _ (core_arithmetic_mem_lem_278 ch artinGaloisDef_260 hy).u]
theorem core_arithmetic_eq_lem_1748 (hy : y ∈ D.X) (a : MatrixLinearNs34 D g) (t : IsTensorLiouvilleMemPred2 D g y y') :
    g * E D y * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ = E D y' * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * (g * E D y) * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ := by
  have e : D.mvpoly_poly_coeff_ne_zero_lem y' * (g * E D y * D.mvpoly_poly_coeff_ne_zero_lem D.y₀) = g * E D y * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ := by
    rw [mul_assoc, ← (core_arithmetic_mem_lem_278 ch artinGaloisDef_260 hy).a, ← mul_assoc g, matrix_eq_lem_1374 (matrix_linear_eq_lem_120 hy a t).a]
  rw [mul_assoc _ (g * E D y), ← e, ← mul_assoc (_ * D.mvpoly_poly_coeff_ne_zero_lem D.y₀), mul_assoc (E D y'), polynomialRingsDef_1072 ch artinGaloisDef_260 t.1,
    mul_nonsing_inv_cancel_left _ _ (core_arithmetic_mem_lem_278 ch artinGaloisDef_260 t.1).u]
theorem core_arithmetic_eq_lem_25450 (hy : y ∈ D.X) (a : MatrixLinearNs34 D g) (t : IsTensorLiouvilleMemPred2 D g y y') (g' : CoreArithmeticNs1920 D.n ℂ) :
    D.detDef_26 (g' * g) y = D.detDef_26 g' y' * D.detDef_26 g y := by
  rw [det_norm_eq_lem_22, det_norm_eq_lem_22, det_norm_eq_lem_22, ← det_mul, ← matrix_linear_eq_lem_13306 (matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62)]
  refine congrArg _ (core_arithmetic_eq_lem_5366 ?_)
  simpa only [mul_assoc] using congrArg (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * g' * ·) (core_arithmetic_eq_lem_1748 ch artinGaloisDef_260 hy a t)
theorem norm_eq_lem_318 (hy : y ∈ D.X) (a : MatrixLinearNs34 D g) (t : IsTensorLiouvilleMemPred2 D g y y') :
    ‖D.detDef_26 (matrix_linear_le_lem_12 D (E D y) * matrix_linear_le_lem_12 D g * g) y‖ = matrixMatrixDef_4 D y' * ‖D.detDef_26 g y‖ ^ 2 := by
  have e := congrArg (matrix_linear_le_lem_12 D) (core_arithmetic_eq_lem_1748 ch artinGaloisDef_260 hy a t)
  rw [zmod_eq_lem_358 _ (D.mvpoly_poly_coeff_ne_zero_lem _), zmod_eq_lem_358 _ (D.mvpoly_poly_coeff_ne_zero_lem _), zmod_eq_lem_358 (_ * D.mvpoly_poly_coeff_ne_zero_lem _), zmod_eq_lem_358 _ (D.mvpoly_poly_coeff_ne_zero_lem _), core_arithmetic_eq_lem_25490] at e
  rw [core_arithmetic_eq_lem_25450 ch artinGaloisDef_260 hy a t, norm_mul, sq, ← mul_assoc, core_arithmetic_eq_lem_4392, det_norm_eq_lem_22 g y, det_norm_eq_lem_22, ← zmod_eq_lem_358]
  congr 1
  rw [← det_norm_eq_lem_24 _ (g * E D y), mul_comm, ← norm_mul, ← det_mul, ← matrix_linear_eq_lem_13306 (matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62)]
  refine congrArg _ (congrArg _ (core_arithmetic_eq_lem_5366 ?_))
  simpa only [mul_assoc] using congrArg (· * E D y' * D.mvpoly_poly_coeff_ne_zero_lem D.y₀) e
theorem det_norm_eq_lem_18 (hy : y ∈ D.X) : matrixMatrixDef_4 D y * ‖(computable_eq_lem_48 (D.mvpoly_poly_coeff_ne_zero_lem D.y₀) (D.mvpoly_poly_coeff_ne_zero_lem y)).det‖ = 1 := by
  have e := congrArg (matrix_linear_le_lem_12 D) (artin_galois_eq_lem_7100 ch artinGaloisDef_260 hy).2.2
  have i := (core_arithmetic_mem_lem_278 ch artinGaloisDef_260 hy).core_arithmetic_eq_lem_90 (core_arithmetic_mem_lem_278 ch artinGaloisDef_260 hy).matrix_linear_le_lem_12
  rw [zmod_eq_lem_358, core_arithmetic_eq_lem_25490] at e
  rw [← polynomialRingsDef_1072 ch artinGaloisDef_260 hy, computable_eq_lem_48, add_mul, sub_mul, matrix_eq_lem_1374 (matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62), one_mul, sub_self, add_zero, mul_assoc, matrix_eq_lem_1374 (matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62)] at i
  rw [core_arithmetic_eq_lem_4392, ← norm_mul, ← det_mul, ← matrix_linear_eq_lem_13306 (matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62), core_arithmetic_eq_zero_lem_1030, det_one, norm_one]
  rw [mul_assoc (_ * E D y), ← mul_assoc (D.mvpoly_poly_coeff_ne_zero_lem _), i, mul_assoc, e, matrix_linear_eq_lem_7698 mvpoly_poly_coeff_le_lem_62]
theorem norm_lt_lem_84 (hy : y ∈ D.X) : 0 < matrixMatrixDef_4 D y :=
  (norm_nonneg _).lt_of_ne' (left_ne_zero_of_mul ((det_norm_eq_lem_18 ch artinGaloisDef_260 hy).trans_ne one_ne_zero))
theorem matrix_linear_eq_of_matrix_lem_1312 {γ : matrixLinearDef_768 D.n} (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (hy : y ∈ D.X) :
    matrixMatrixDef_4 D (arithmeticAction γ y) * ‖D.detDef_26 (IsAbsPropPred2 D γ) y‖ ^ 2 = matrixMatrixDef_4 D y := by
  rw [← norm_eq_lem_318 ch artinGaloisDef_260 hy (core_arithmetic_mem_lem_812 h).1 ((core_arithmetic_mem_lem_812 h).2.2 y hy), mul_assoc, (core_arithmetic_mem_lem_812 h).2.1, mul_one, det_norm_eq_lem_22, core_arithmetic_eq_lem_4392]

end PureShimura.CombinatoricsGraphNs1064.P
