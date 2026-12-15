import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428MvpolyPolyStruct162
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428.MatrixLinearNs898
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
variable {G g r : ℕ}

def primeDef_258 (i j : Fin G) : complexAnalyticDef_106 G := if h : i ≤ j then ⟨(i, j), h⟩ else ⟨(j, i), le_of_not_ge h⟩
theorem matrix_linear_lt_lem_224 (v : complexAnalyticDef_90 G) (i j : Fin G) : sym v i j = v (primeDef_258 i j) := by
  unfold sym primeDef_258; rw [of_apply]; split_ifs <;> rfl
theorem core_arithmetic_eq_lem_4058 (v : complexAnalyticDef_90 G) : (sym v).IsSymm := by
  ext i j
  rw [transpose_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [sym, h.le, not_le.2 h]
  · rfl
  · simp [sym, h.le, not_le.2 h]
theorem matrix_eq_lem_2478 {τ : ArtinGaloisNs1088 G} (h : τ.IsSymm) : sym (mvpolyPolySuppDef_10 τ) = τ := by
  ext i j
  unfold sym; rw [of_apply]; split_ifs
  · rfl
  · exact h.apply i j
theorem matrix_lt_lem_146 (v w : complexAnalyticDef_90 G) (c : ℂ) : sym (v + c • w) = sym v + c • sym w := by
  ext i j; simp [matrix_linear_lt_lem_224]

section abelian_heights_prop_lem_146
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l m n : Type} {x : E}
def MatrixLinearNs78 (f : E → Matrix m n ℝ) (x : E) (f' : E → Matrix m n ℝ) : Prop := IsAnalyticMatrixMatrixEqPred ℝ f {x} ∧ ∀ z, convexMeasureDef_96 ℝ f x z = f' z
theorem MatrixLinearNs78.mk' {f f' : E → Matrix m n ℝ} (h : ∀ i j, AnalyticAt ℝ (fun y => f y i j) x ∧
    ∀ z, fderiv ℝ (fun y => f y i j) x z = f' z i j) : MatrixLinearNs78 f x f' :=
  ⟨fun i j _ hy => hy ▸ (h i j).1, fun z => by ext i j; exact (h i j).2 z⟩
theorem MatrixLinearNs78.linearRecurrenceDef {f f' : E → Matrix m n ℝ} (h : MatrixLinearNs78 f x f') (i j) : AnalyticAt ℝ (fun y => f y i j) x ∧
    ∀ z, fderiv ℝ (fun y => f y i j) x z = f' z i j := ⟨h.1 i j x rfl, fun z => congrFun₂ (h.2 z) i j⟩
theorem MatrixLinearNs78.add {f f' k k' : E → Matrix m n ℝ} (h : MatrixLinearNs78 f x f') (h' : MatrixLinearNs78 k x k') :
    MatrixLinearNs78 (fun y => f y + k y) x fun z => f' z + k' z := MatrixLinearNs78.mk' fun i j =>
  ⟨(h.linearRecurrenceDef i j).1.add (h'.linearRecurrenceDef i j).1, fun z => by
    rw [Matrix.add_apply, ← (h.linearRecurrenceDef i j).2, ← (h'.linearRecurrenceDef i j).2]
    exact congrArg (· z) (fderiv_fun_add (h.linearRecurrenceDef i j).1.differentiableAt (h'.linearRecurrenceDef i j).1.differentiableAt)⟩
theorem MatrixLinearNs78.smul {f f' : E → Matrix m n ℝ} (h : MatrixLinearNs78 f x f') (c : ℝ) : MatrixLinearNs78 (fun y => c • f y) x fun z => c • f' z :=
  MatrixLinearNs78.mk' fun i j => ⟨(analyticAt_const (v := c)).mul (h.linearRecurrenceDef i j).1, fun z => by
    rw [Matrix.smul_apply, ← (h.linearRecurrenceDef i j).2]
    exact congrArg (· z) (fderiv_fun_const_smul (h.linearRecurrenceDef i j).1.differentiableAt c)⟩
theorem MatrixLinearNs78.mvpoly_poly_eq_lem_14 {f f' : E → Matrix m n ℝ} (h : MatrixLinearNs78 f x f') : MatrixLinearNs78 (fun y => -f y) x fun z => -f' z := by
  simpa using h.smul (-1)
theorem MatrixLinearNs78.core_arithmetic_prop_lem_12 {f f' k k' : E → Matrix m n ℝ} (h : MatrixLinearNs78 f x f') (h' : MatrixLinearNs78 k x k') :
    MatrixLinearNs78 (fun y => f y - k y) x fun z => f' z - k' z := by simpa only [sub_eq_add_neg] using h.add h'.mvpoly_poly_eq_lem_14
theorem MatrixLinearNs78.mvpoly_poly_eq_lem_4 {f f' : E → Matrix m n ℝ} (h : MatrixLinearNs78 f x f') : MatrixLinearNs78 (fun y => (f y)ᵀ) x fun z => (f' z)ᵀ :=
  MatrixLinearNs78.mk' fun i j => h.linearRecurrenceDef j i
theorem MatrixLinearNs78.polynomial_rings_eq_lem_4394 {f f' : E → Matrix l n ℝ} {k k' : E → Matrix m n ℝ} (h : MatrixLinearNs78 f x f') (h' : MatrixLinearNs78 k x k') :
    MatrixLinearNs78 (fun y => fromRows (f y) (k y)) x fun z => fromRows (f' z) (k' z) := MatrixLinearNs78.mk' fun i j => by
  rcases i with i | i
  exacts [h.linearRecurrenceDef i j, h'.linearRecurrenceDef i j]
theorem MatrixLinearNs78.mul (u1 : PolynomialRingsNs994) [Fintype m] {f f' : E → Matrix l m ℝ} {k k' : E → Matrix m n ℝ} (h : MatrixLinearNs78 f x f') (h' : MatrixLinearNs78 k x k') :
    MatrixLinearNs78 (fun y => f y * k y) x fun z => f' z * k x + f x * k' z :=
  have a := (u1 ℝ E {x}).1 l m n f k h.1 h'.1
  ⟨a.1, fun z => by rw [a.2 x rfl, h.2, h'.2]⟩
theorem MatrixLinearNs78.core_arithmetic_eq_lem_90 (u1 : PolynomialRingsNs994) (core_arithmetic_eq_lem_20322 : PolynomialRingsNs2000) [Fintype n] [DecidableEq n] {f f' : E → Matrix n n ℝ} (h : MatrixLinearNs78 f x f')
    (h0 : (f x).det ≠ 0) : MatrixLinearNs78 (fun y => (f y)⁻¹) x fun z => -((f x)⁻¹ * f' z * (f x)⁻¹) :=
  ⟨((u1 ℝ E {x}).2.2 n f h.1).2.2 fun _ hy => hy ▸ h0, fun z => by rw [(core_arithmetic_eq_lem_20322 ℝ E n f x z h.1 h0).1, h.2]⟩
end abelian_heights_prop_lem_146

theorem matrix_linear_eq_lem_12338 {m n : Type} (a : m → Fin G) (b : n → Fin G) (φ : ℂ →L[ℝ] ℝ) (x : complexAnalyticDef_90 G) :
    MatrixLinearNs78 (fun y : complexAnalyticDef_90 G => ((sym y).submatrix a b).map φ) x fun y => ((sym y).submatrix a b).map φ := MatrixLinearNs78.mk' fun i j => by
  have e : (fun y : complexAnalyticDef_90 G => ((sym y).submatrix a b).map φ i j) =
      φ.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : complexAnalyticDef_106 G => ℂ) (primeDef_258 (a i) (b j))) :=
    funext fun y => congrArg φ (matrix_linear_lt_lem_224 y _ _)
  refine ⟨e ▸ ContinuousLinearMap.analyticAt _ x, fun z => ?_⟩
  rw [e, ContinuousLinearMap.fderiv]; exact (congrFun e z).symm
theorem matrix_linear_eq_lem_3730 {m n : Type} (a : m → Fin G) (b : n → Fin G) (z : complexAnalyticDef_90 G) :
    ((sym (I • z)).submatrix a b).map re = -((sym z).submatrix a b).map im ∧
      ((sym (I • z)).submatrix a b).map im = ((sym z).submatrix a b).map re := by
  constructor <;> ext i j <;> simp [matrix_linear_lt_lem_224]
theorem matrix_linear_eq_lem_9494 (T : ArtinGaloisNs1088 (g + r)) :
    (matrixLinearDef_1370 T).map re = (T.submatrix (Fin.natAdd g) (Fin.natAdd g)).map re + (2 : ℝ)⁻¹ •
      ((-(((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map im))ᵀ * (submoduleDef_176 T).map re +
        ((submoduleDef_176 T).map re)ᵀ * (-(((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map im))) ∧
    (matrixLinearDef_1370 T).map im = (T.submatrix (Fin.natAdd g) (Fin.natAdd g)).map im + (2 : ℝ)⁻¹ •
      ((-(((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map im))ᵀ * (submoduleDef_176 T).map im +
        ((submoduleDef_176 T).map im)ᵀ * (-(((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map im))) := by
  unfold matrixLinearDef_1370 polynomial_rings_eq_lem_2610
  rw [toRows₂_fromRows, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by simp]
  generalize -(((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map im) = u
  constructor <;> ext i j <;>
    simp only [map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, transpose_apply, matrixMatrixDef_14, smul_eq_mul, add_re, add_im, re_ofReal_mul,
      im_ofReal_mul, re_sum, im_sum, re_mul_ofReal, im_mul_ofReal]

theorem mvpoly_poly_exists_of_ideal_prime_lem {X Y h_matrix_hyp_28 X' Y' : Matrix (Fin g) (Fin g) ℝ} {A B A' B' : Matrix (Fin g) (Fin r) ℝ} (P' : MatrixLinearNs1734 r ℝ)
    (h : ∀ M : Matrix (Fin g) (Fin r) ℝ, Y * (h_matrix_hyp_28 * M) = M) (hX : Xᵀ = X) (hX' : X'ᵀ = X') (hY : h_matrix_hyp_28ᵀ = h_matrix_hyp_28) :
    fromRows (-B' - (-Y' * (h_matrix_hyp_28 * B) + X * (-(h_matrix_hyp_28 * X' * h_matrix_hyp_28) * B + h_matrix_hyp_28 * A'))) (-(-(h_matrix_hyp_28 * X' * h_matrix_hyp_28) * B + h_matrix_hyp_28 * A')) =
      -(fromBlocks (X * h_matrix_hyp_28) (-(Y + X * h_matrix_hyp_28 * X)) h_matrix_hyp_28 (-(h_matrix_hyp_28 * X)) *
        fromRows (A' - (X' * (h_matrix_hyp_28 * B) + X * (-(h_matrix_hyp_28 * Y' * h_matrix_hyp_28) * B + h_matrix_hyp_28 * B'))) (-(-(h_matrix_hyp_28 * Y' * h_matrix_hyp_28) * B + h_matrix_hyp_28 * B'))) ∧
    P' + (2 : ℝ)⁻¹ • ((-(-(h_matrix_hyp_28 * X' * h_matrix_hyp_28) * B + h_matrix_hyp_28 * A'))ᵀ * B + (-(h_matrix_hyp_28 * B))ᵀ * A' +
        (A'ᵀ * -(h_matrix_hyp_28 * B) + Bᵀ * -(-(h_matrix_hyp_28 * X' * h_matrix_hyp_28) * B + h_matrix_hyp_28 * A'))) =
      P' + (2 : ℝ)⁻¹ • ((-(-(h_matrix_hyp_28 * Y' * h_matrix_hyp_28) * B + h_matrix_hyp_28 * B'))ᵀ * A + (-(h_matrix_hyp_28 * B))ᵀ * A' +
        (A'ᵀ * -(h_matrix_hyp_28 * B) + Aᵀ * -(-(h_matrix_hyp_28 * Y' * h_matrix_hyp_28) * B + h_matrix_hyp_28 * B'))) - (2 : ℝ)⁻¹ • matrixLinearDef_962 (fromRows (A - X * (h_matrix_hyp_28 * B)) (-(h_matrix_hyp_28 * B)))
        (fromRows (A' - (X' * (h_matrix_hyp_28 * B) + X * (-(h_matrix_hyp_28 * Y' * h_matrix_hyp_28) * B + h_matrix_hyp_28 * B'))) (-(-(h_matrix_hyp_28 * Y' * h_matrix_hyp_28) * B + h_matrix_hyp_28 * B'))) := by
  constructor
  · rw [fromBlocks_mul_fromRows, fromRows_neg, fromRows_ext_iff]
    constructor <;>
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, h] <;> abel
  · generalize -(h_matrix_hyp_28 * Y' * h_matrix_hyp_28) * B + h_matrix_hyp_28 * B' = d
    rw [add_sub_assoc, ← smul_sub]
    refine congrArg (fun M => P' + (2 : ℝ)⁻¹ • M) ?_
    simp only [matrixLinearDef_962, Matrix.J, Matrix.mul_assoc, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows,
      Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_neg, transpose_neg, transpose_add, transpose_sub, transpose_mul, hX, hX', hY, neg_neg,
      neg_zero, Matrix.mul_zero]
    abel

theorem matrix_inj_lt_lem_2 (y : complexAnalyticDef_90 (g + r)) : (tau_2 (sym y)).IsSymm := (core_arithmetic_eq_lem_4058 y).submatrix _
theorem cont_eq_lem_54 (x : complexAnalyticDef_90 (g + r)) : AnalyticAt ℂ (fun y => mvpolyPolySuppDef_10 (tau_2 (sym y))) x := AnalyticAt.pi fun p => by
  simp only [mvpolyPolySuppDef_10, tau_2, submatrix_apply, matrix_linear_lt_lem_224]
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : complexAnalyticDef_106 (g + r) => ℂ) _).analyticAt x

theorem det_ne_zero_lem_66 : IsComplexAnalyticEqPred168 := by
  intro u1 core_arithmetic_eq_lem_20322 g r x hx
  have hd : ((tau_2 (sym x)).map im).det ≠ 0 := hx.2.2.det_pos.ne'
  have hX := matrix_linear_eq_lem_12338 (Fin.castAdd r) (Fin.castAdd r) reCLM x
  have hY := matrix_linear_eq_lem_12338 (Fin.castAdd r) (Fin.castAdd r) imCLM x
  have hA := matrix_linear_eq_lem_12338 (Fin.castAdd r) (Fin.natAdd g) reCLM x
  have hB := matrix_linear_eq_lem_12338 (Fin.castAdd r) (Fin.natAdd g) imCLM x
  have hP := matrix_linear_eq_lem_12338 (Fin.natAdd g) (Fin.natAdd g) reCLM x
  have hQ := matrix_linear_eq_lem_12338 (Fin.natAdd g) (Fin.natAdd g) imCLM x
  rw [show (⇑reCLM : ℂ → ℝ) = re from rfl] at hX hA hP
  rw [show (⇑imCLM : ℂ → ℝ) = im from rfl] at hY hB hQ
  have hu := (hY.core_arithmetic_eq_lem_90 u1 core_arithmetic_eq_lem_20322 hd).mul u1 hB
  have core_arithmetic_eq_lem_15176 : MatrixLinearNs78 (fun y => polynomial_rings_eq_lem_2610 (sym y)) x _ := (hA.core_arithmetic_prop_lem_12 (hX.mul u1 hu)).polynomial_rings_eq_lem_4394 hu.mvpoly_poly_eq_lem_14
  have h1 := hP.add (((hu.mvpoly_poly_eq_lem_14.mvpoly_poly_eq_lem_4.mul u1 hA).add (hA.mvpoly_poly_eq_lem_4.mul u1 hu.mvpoly_poly_eq_lem_14)).smul 2⁻¹)
  have h2 := hQ.add (((hu.mvpoly_poly_eq_lem_14.mvpoly_poly_eq_lem_4.mul u1 hB).add (hB.mvpoly_poly_eq_lem_4.mul u1 hu.mvpoly_poly_eq_lem_14)).smul 2⁻¹)
  rw [funext fun y => (matrix_linear_eq_lem_9494 (sym y)).1, funext fun y => (matrix_linear_eq_lem_9494 (sym y)).2]
  refine ⟨cont_eq_lem_54 x, core_arithmetic_eq_lem_15176.1, h1.1, h2.1, fun z => ?_⟩
  rw [core_arithmetic_eq_lem_15176.2, core_arithmetic_eq_lem_15176.2]
  erw [h1.2, h2.2]
  simp only [(matrix_linear_eq_lem_3730 _ _ z).1, (matrix_linear_eq_lem_3730 _ _ z).2]
  refine mvpoly_poly_exists_of_ideal_prime_lem _ (fun M => mul_nonsing_inv_cancel_left _ _ hd.isUnit) ((matrix_inj_lt_lem_2 x).map re) ((matrix_inj_lt_lem_2 z).map re) ?_
  rw [transpose_nonsing_inv]
  exact congrArg _ ((matrix_inj_lt_lem_2 x).map im)

theorem artin_galois_le_lem_1308 {Y : Matrix (Fin (g + r)) (Fin (g + r)) ℝ} (hY : Y.PosDef) (N : Matrix (Fin (g + r)) (Fin (g + r)) ℝ) :
    ((N.submatrix (Fin.castAdd r) (Fin.natAdd g))ᵀ * (Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ *
      N.submatrix (Fin.castAdd r) (Fin.natAdd g)).trace ≤ (Nᵀ * Y⁻¹ * N).trace := by
  have h0 : (Y.submatrix (Fin.castAdd r) (Fin.castAdd r)).PosDef := hY.submatrix (Fin.castAdd_injective g r)
  obtain ⟨E, e1⟩ : ∃ E : Matrix (Fin g) (Fin (g + r)) ℝ, ∀ {n : Type} (M : Matrix (Fin (g + r)) n ℝ),
      E * M = M.submatrix (Fin.castAdd r) id :=
    ⟨(1 : Matrix _ _ ℝ).submatrix (Fin.castAdd r) id, fun M => by ext i j; simp [Matrix.mul_apply, Matrix.one_apply]⟩
  have hs : Yᵀ = Y := hY.1
  have e2 : E * (Y * Eᵀ) = Y.submatrix (Fin.castAdd r) (Fin.castAdd r) := by
    conv_lhs => rw [← hs, ← transpose_mul, e1, e1]
    ext i j; exact congrFun₂ hs _ _
  have h1 := h0.inv
  have h2 : ∀ M : Matrix (Fin g) (Fin (g + r)) ℝ, E * (Y * (Eᵀ * ((Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ * M))) = M :=
    fun M => by rw [← Matrix.mul_assoc Y, ← Matrix.mul_assoc E, e2, mul_nonsing_inv_cancel_left _ _ h0.det_pos.ne'.isUnit]
  generalize (Y.submatrix (Fin.castAdd r) (Fin.castAdd r))⁻¹ = K at h1 h2
  have hK : Kᵀ = K := h1.1
  have hi : Y⁻¹ᵀ = Y⁻¹ := hY.inv.1
  have a1 := (hY.posSemidef.conjTranspose_mul_mul_same ((Y⁻¹ - Eᵀ * K * E) * N)).trace_nonneg
  have a2 := h1.posSemidef.conjTranspose_mul_mul_same (E * N)
  rw [conjTranspose_eq_transpose_of_trivial] at a1 a2
  rw [show ((Y⁻¹ - Eᵀ * K * E) * N)ᵀ * Y * ((Y⁻¹ - Eᵀ * K * E) * N) = Nᵀ * Y⁻¹ * N - (E * N)ᵀ * K * (E * N) by
    simp only [transpose_mul, transpose_sub, transpose_transpose, hK, hi, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h2,
      mul_nonsing_inv_cancel_left _ _ hY.det_pos.ne'.isUnit, nonsing_inv_mul_cancel_left _ _ hY.det_pos.ne'.isUnit]
    abel, trace_sub, sub_nonneg] at a1
  refine le_trans ?_ a1
  rw [trace, trace, Fin.sum_univ_add]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ => a2.diag_nonneg) (le_of_eq ?_)
  rw [e1]; rfl

theorem matrix_linear_eq_lem_13460 : IsComplexAnalyticLePred8 := by
  intro g r T hT
  have h0 : ((tau_2 T).map im).PosDef := hT.2.submatrix (Fin.castAdd_injective g r)
  have a1 := artin_galois_le_lem_1308 hT.2 (T.map re)
  have a2 := artin_galois_le_lem_1308 hT.2 (T.map im)
  rw [show (T.map re)ᵀ = T.map re from hT.1.map re] at a1
  rw [show (T.map im)ᵀ = T.map im from hT.1.map im, mul_nonsing_inv _ hT.2.det_pos.ne'.isUnit, Matrix.one_mul] at a2
  rw [artinGaloisDef_132, toBlocks_fromBlocks₁₂, trace_neg, neg_neg, trace_add]
  refine le_trans (le_of_eq ?_) (add_le_add a2 a1)
  rw [← trace_add]
  have hX : ((tau_2 T).map re)ᵀ = (tau_2 T).map re := (hT.1.submatrix _).map re
  have hK : ((tau_2 T).map im)⁻¹ᵀ = ((tau_2 T).map im)⁻¹ := h0.inv.1
  have h := fun M : Matrix (Fin g) (Fin r) ℝ => mul_nonsing_inv_cancel_left _ M h0.det_pos.ne'.isUnit
  refine congrArg trace (show _ = ((submoduleDef_176 T).map im)ᵀ * ((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map im +
    ((submoduleDef_176 T).map re)ᵀ * ((tau_2 T).map im)⁻¹ * (submoduleDef_176 T).map re from ?_)
  simp only [matrixMatrixDef_250, artinGaloisDef_132, polynomial_rings_eq_lem_2610, Matrix.J, Matrix.mul_assoc, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows,
    Matrix.zero_mul, Matrix.one_mul, zero_add, add_zero, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.neg_mul, Matrix.mul_neg, transpose_neg, transpose_sub, transpose_mul, hX, hK, h, neg_neg]
  abel

end OptimalSubvarieties.MatrixLinearNs1428.MatrixLinearNs898
