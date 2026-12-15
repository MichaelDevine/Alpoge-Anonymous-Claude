import Proofs.MatrixLinear.PolynomialRingsNs8TendstoSumEq
import Proofs.MatrixLinear.SMatrixLinearEqPart3

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.PolynomialRingsNs8
open Matrix Complex PureShimura PureShimura.L MixedShimura.S Set Filter Topology
open OptimalSubvarieties (complexAnalyticDef_42 matrixMatrixDef_14)
variable {n : ℕ} {D : SchemesCurvesNs262 n} {J χ : IsPolynomialRingsEqPred490 n ℝ} {x y z s : IsPolynomialRingsEqPred490 n ℂ} {a b : CoreArithmeticNs1920 n ℝ} {k : ℕ}

def linearRecurrenceDef_108 (D : SchemesCurvesNs262 n) (J : IsPolynomialRingsEqPred490 n ℝ) : IsPolynomialRingsEqPred490 n ℂ := -I • mvpoly_poly_eq_lem_10 J - (2 : ℂ)⁻¹ • matrix_det_eq_lem_2 ℂ D.w
def LinearRecurrenceNs162 (D : SchemesCurvesNs262 n) (J : IsPolynomialRingsEqPred490 n ℝ) (x : IsPolynomialRingsEqPred490 n ℂ) : Prop := x ∈ G D ℂ 1 ∧ ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x = -x
def LinearRecurrenceNs96 (D : SchemesCurvesNs262 n) (J : IsPolynomialRingsEqPred490 n ℝ) (x : IsPolynomialRingsEqPred490 n ℂ) : Prop := x ∈ G D ℂ 1 ∧ ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x = 0
def IsDiffOnDiffNormMemPred (D : SchemesCurvesNs262 n) (χ : IsPolynomialRingsEqPred490 n ℝ) (x : IsPolynomialRingsEqPred490 n ℂ) : ℝ := (mvpoly_poly_eq_lem_10 χ ⬝ᵥ ad D.L ℂ x *ᵥ star x).im
structure LinearRecurrenceNs94 (D : SchemesCurvesNs262 n) (a : CoreArithmeticNs1920 n ℝ) : Prop where
  hm : MatrixLinearNs2814 D.L a
  fix : ∀ s ∈ G D ℂ 2, matrixMatrixDef_14 a *ᵥ s = s
  w : CoreArithmeticNs20 D ℂ *ᵥ matrixMatrixDef_14 a *ᵥ matrix_det_eq_lem_2 ℂ D.w = matrix_det_eq_lem_2 ℂ D.w
theorem linear_recurrence_mem_lem_148 {R : Type} [Field R] [CharZero R] {x y : IsPolynomialRingsEqPred490 n R} (h : x ∈ G D R 0) (h' : y ∈ G D R k) : ad D.L R x *ᵥ y ∈ G D R k := by
  simpa using matrix_linear_eq_zero_lem_640 h h'
theorem matrix_mem_lem_172 (h : x ∈ G D ℂ 1) (h' : y ∈ G D ℂ 1) : ad D.L ℂ x *ᵥ y ∈ G D ℂ 2 := matrix_linear_eq_zero_lem_640 (j := 1) (k := 1) h h'
theorem linear_recurrence_eq_of_matrix_lem_10 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : IsPolynomialRingsEqPred490 n ℂ) : star (matrixMatrixDef_14 A *ᵥ x) = matrixMatrixDef_14 A *ᵥ star x :=
  funext fun i => by simp [matrixMatrixDef_14, mulVec, dotProduct]
theorem matrix_eq_lem_1814 (x y : IsPolynomialRingsEqPred490 n ℂ) : star (ad D.L ℂ x *ᵥ y) = ad D.L ℂ (star x) *ᵥ star y :=
  funext fun i => by simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem linear_recurrence_mem_lem_28 (v : IsPolynomialRingsEqPred490 n ℝ) : star (mvpoly_poly_eq_lem_10 v) = mvpoly_poly_eq_lem_10 v := funext fun _ => conj_ofReal _
theorem linear_recurrence_mem_lem_2 (h : x ∈ G D ℂ k) : star x ∈ G D ℂ k := matrix_linear_mem_lem_1398 (starRingEnd ℂ) h
theorem linear_recurrence_eq_lem_1000 : matrixMatrixDef_14 (CoreArithmeticNs20 D ℝ) = CoreArithmeticNs20 D ℂ ∧ matrixMatrixDef_14 (PolynomialRingsNs244 D ℝ) = PolynomialRingsNs244 D ℂ ∧ matrixMatrixDef_14 (BinaryPolynomial D ℝ) = BinaryPolynomial D ℂ := ⟨matrix_eq_lem_1134 ofRealHom, matrix_eq_lem_1480 ofRealHom, matrix_mem_lem_158 ofRealHom⟩
theorem linear_recurrence_eq_lem_130 : mvpoly_poly_eq_lem_10 (matrix_det_eq_lem_2 ℝ D.w) = matrix_det_eq_lem_2 ℂ D.w := matrix_eq_lem_1664 ofRealHom _
theorem linear_recurrence_exists_lem_4 (u v : IsPolynomialRingsEqPred490 n ℝ) : ad D.L ℂ (mvpoly_poly_eq_lem_10 u) *ᵥ mvpoly_poly_eq_lem_10 v = mvpoly_poly_eq_lem_10 (ad D.L ℝ u *ᵥ v) := by rw [matrix_eq_lem_400, matrix_linear_eq_of_matrix_lem_1158]
theorem linear_recurrence_exists_lem_120 (h : x ∈ G D ℂ k) : ∃ p ∈ G D ℝ k, ∃ q ∈ G D ℝ k, x = mvpoly_poly_eq_lem_10 p + I • mvpoly_poly_eq_lem_10 q := by
  have := submodule_iff_lem_66.1 h
  rw [← matrix_eq_lem_550 ofRealHom] at this
  exact ⟨_, funext fun i => by simpa [W, mulVec, dotProduct, -matrix_sum_eq_lem_132] using congrArg re (congrFun this i), _,
    funext fun i => by simpa [W, mulVec, dotProduct, -matrix_sum_eq_lem_132] using congrArg im (congrFun this i), matrix_iff_lem_172 x⟩
theorem linear_recurrence_eq_lem_636 (u : x ∈ G D ℂ k) : ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x = -I • ad D.L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ x - ((2 : ℂ)⁻¹ * k) • x := by
  rw [linearRecurrenceDef_108, matrix_linear_eq_lem_7996, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, sub_mulVec, smul_mulVec, smul_mulVec, ← W, submodule_iff_lem_66.1 u, smul_smul]
theorem linear_recurrence_eq_lem_174 : star (linearRecurrenceDef_108 D J) = -matrix_det_eq_lem_2 ℂ D.w - linearRecurrenceDef_108 D J := funext fun i => by simp [linearRecurrenceDef_108, mvpoly_poly_eq_lem_10, matrix_det_eq_lem_2]; ring
theorem LinearRecurrenceNs162.matrix_linear_le_lem_32 (u : LinearRecurrenceNs162 D J x) : LinearRecurrenceNs96 D J (star x) := ⟨linear_recurrence_mem_lem_2 u.1, by
  have := congrArg star u.2
  rw [matrix_eq_lem_1814, linear_recurrence_eq_lem_174, matrix_linear_eq_lem_7996, matrix_linear_eq_lem_11984, sub_mulVec, neg_mulVec, ← W, submodule_iff_lem_66.1 (linear_recurrence_mem_lem_2 u.1), star_neg] at this
  simpa using this⟩
theorem LinearRecurrenceNs96.matrix_linear_le_lem_32 (u : LinearRecurrenceNs96 D J x) : LinearRecurrenceNs162 D J (star x) := ⟨linear_recurrence_mem_lem_2 u.1, by
  have := congrArg star u.2
  rw [matrix_eq_lem_1814, linear_recurrence_eq_lem_174, matrix_linear_eq_lem_7996, matrix_linear_eq_lem_11984, sub_mulVec, neg_mulVec, ← W, submodule_iff_lem_66.1 (linear_recurrence_mem_lem_2 u.1), star_zero, sub_eq_zero] at this
  simpa using this.symm⟩
theorem prime_spectrum_ideal_norm_ideal_le_lem_2 {c : ℂ} (h : ∀ s ∈ G D ℂ 2, ad D.L ℂ y *ᵥ s = -s) (u : x ∈ G D ℂ 1) (v : z ∈ G D ℂ 1) (e : ad D.L ℂ y *ᵥ x = c • x)
    (e' : ad D.L ℂ y *ᵥ z = c • z) (c0 : 2 * c + 1 ≠ 0) : ad D.L ℂ x *ᵥ z = 0 := by
  have := matrix_linear_eq_lem_128 (L := D.L) y x z
  rw [h _ (matrix_mem_lem_172 u v), e, e', matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul] at this
  exact (smul_eq_zero_iff_right c0).1 (by linear_combination (norm := module) -this)
theorem linear_recurrence_eq_lem_978 (p q : IsPolynomialRingsEqPred490 n ℝ) : IsDiffOnDiffNormMemPred D χ (mvpoly_poly_eq_lem_10 p + I • mvpoly_poly_eq_lem_10 q) = -2 * χ ⬝ᵥ ad D.L ℝ p *ᵥ q := by
  have : ad D.L ℂ (mvpoly_poly_eq_lem_10 p + I • mvpoly_poly_eq_lem_10 q) *ᵥ star (mvpoly_poly_eq_lem_10 p + I • mvpoly_poly_eq_lem_10 q) = (-2 * I) • mvpoly_poly_eq_lem_10 (ad D.L ℝ p *ᵥ q) := by
    rw [star_add, star_smul, linear_recurrence_mem_lem_28, linear_recurrence_mem_lem_28, star_def, conj_I, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, add_mulVec, smul_mulVec, mulVec_add, mulVec_add, mulVec_smul,
      mulVec_smul, matrix_linear_eq_zero_lem_986, matrix_linear_eq_zero_lem_986, matrix_eq_lem_1910 (mvpoly_poly_eq_lem_10 q), linear_recurrence_exists_lem_4]
    module
  rw [IsDiffOnDiffNormMemPred, this]; simp [mvpoly_poly_eq_lem_10, dotProduct, Finset.mul_sum, mul_left_comm]
theorem norm_eq_lem_308 (x : IsPolynomialRingsEqPred490 n ℂ) : IsDiffOnDiffNormMemPred D χ (star x) = -IsDiffOnDiffNormMemPred D χ x := by rw [IsDiffOnDiffNormMemPred, star_star, matrix_eq_lem_1910, dotProduct_neg, neg_im, IsDiffOnDiffNormMemPred]
theorem norm_eq_zero_lem_14 (c : ℂ) (x : IsPolynomialRingsEqPred490 n ℂ) : IsDiffOnDiffNormMemPred D χ (c • x) = ‖c‖ ^ 2 * IsDiffOnDiffNormMemPred D χ x := by
  rw [IsDiffOnDiffNormMemPred, star_smul, matrix_linear_eq_zero_lem_1314, smul_mulVec, mulVec_smul, smul_smul, dotProduct_smul, star_def, mul_conj, normSq_eq_norm_sq, smul_eq_mul,
    im_ofReal_mul, IsDiffOnDiffNormMemPred]
theorem LinearRecurrenceNs162.mvpoly_poly_eq_lem_14 (P : MatrixLinearNs2040 D J χ) (u : LinearRecurrenceNs162 D J x) (v : 0 ≤ IsDiffOnDiffNormMemPred D χ x) : x = 0 := by
  obtain ⟨p, p1, q, -, rfl⟩ := linear_recurrence_exists_lem_120 u.1
  have e := u.2
  rw [linear_recurrence_eq_lem_636 u.1, mulVec_add, mulVec_smul, linear_recurrence_exists_lem_4, linear_recurrence_exists_lem_4] at e
  obtain rfl : q = (2 : ℝ) • ad D.L ℝ J *ᵥ p := funext fun i => by
    have := congrArg im (congrFun e i)
    simp [mvpoly_poly_eq_lem_10] at this ⊢
    linarith
  rw [linear_recurrence_eq_lem_978, mulVec_smul, dotProduct_smul, smul_eq_mul] at v
  rw [show p = 0 from by_contra fun c => by linarith [P p p1 c]]
  exact funext fun i => by simp [mvpoly_poly_eq_lem_10]
theorem LinearRecurrenceNs162.le (P : MatrixLinearNs2040 D J χ) (u : LinearRecurrenceNs162 D J x) : IsDiffOnDiffNormMemPred D χ x ≤ 0 := (le_total _ _).elim id fun v => by simp [u.mvpoly_poly_eq_lem_14 P v, IsDiffOnDiffNormMemPred]
theorem LinearRecurrenceNs96.suppSumProdDef (P : MatrixLinearNs2040 D J χ) (u : LinearRecurrenceNs96 D J x) : 0 ≤ IsDiffOnDiffNormMemPred D χ x := by simpa [norm_eq_lem_308] using u.matrix_linear_le_lem_32.le P
theorem LinearRecurrenceNs94.matrix_linear_le_of_matrix_lem_2 (A : LinearRecurrenceNs94 D a) (x y : IsPolynomialRingsEqPred490 n ℂ) : matrixMatrixDef_14 a *ᵥ ad D.L ℂ x *ᵥ y = ad D.L ℂ (matrixMatrixDef_14 a *ᵥ x) *ᵥ matrixMatrixDef_14 a *ᵥ y := (core_arithmetic_eq_of_matrix_lem_304 A.hm).matrix_linear_le_of_matrix_lem_2 x y
theorem LinearRecurrenceNs94.tensorLiouvilleDef_20 (A : LinearRecurrenceNs94 D a) (u : x ∈ G D ℂ 1) : CoreArithmeticNs20 D ℂ *ᵥ matrixMatrixDef_14 a *ᵥ x = 0 := by
  have := congrArg (CoreArithmeticNs20 D ℂ *ᵥ ·) (A.matrix_linear_le_of_matrix_lem_2 (matrix_det_eq_lem_2 ℂ D.w) x)
  simpa only [(matrix_linear_exists_lem_284 _ _).1, A.w, ← W.eq_1, submodule_iff_lem_66.1 u, submodule_iff_lem_66.1 (matrix_abs_lt_lem_2 _), Nat.cast_one, Nat.cast_zero, one_smul, zero_smul] using this
theorem LinearRecurrenceNs94.submoduleAbsDef_2 (A : LinearRecurrenceNs94 D a) (y) (u : x ∈ G D ℂ 1) :
    PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 a *ᵥ ad D.L ℂ y *ᵥ x = ad D.L ℂ (CoreArithmeticNs20 D ℂ *ᵥ matrixMatrixDef_14 a *ᵥ y) *ᵥ PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 a *ᵥ x := by
  rw [A.matrix_linear_le_of_matrix_lem_2, (matrix_linear_exists_lem_284 _ _).2.1, A.tensorLiouvilleDef_20 u, mulVec_zero, add_zero]
theorem LinearRecurrenceNs94.coreArithmeticDef_20 (A : LinearRecurrenceNs94 D a) (u : x ∈ G D ℂ 1) : IsDiffOnDiffNormMemPred D χ (PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 a *ᵥ x) = IsDiffOnDiffNormMemPred D χ x := by
  have := congrArg (BinaryPolynomial D ℂ *ᵥ ·) (A.matrix_linear_le_of_matrix_lem_2 x (star x))
  simp only [A.fix _ (matrix_mem_lem_172 u (linear_recurrence_mem_lem_2 u)), (polynomial_rings_exists_lem_626 (matrix_mem_lem_172 u (linear_recurrence_mem_lem_2 u))).2.2, (matrix_linear_exists_lem_284 (matrixMatrixDef_14 a *ᵥ x) _).2.2, A.tensorLiouvilleDef_20 u, A.tensorLiouvilleDef_20 (linear_recurrence_mem_lem_2 u), sum_eq_zero_lem_176, zero_mulVec,
    mulVec_zero, add_zero, zero_add] at this
  rw [IsDiffOnDiffNormMemPred, IsDiffOnDiffNormMemPred, this, ← linear_recurrence_eq_lem_1000.2.1, linear_recurrence_eq_of_matrix_lem_10, linear_recurrence_eq_of_matrix_lem_10]
theorem LinearRecurrenceNs94.matrix_linear_eq_lem_3368 (A : LinearRecurrenceNs94 D a) (P : MatrixLinearNs2040 D J χ) (u : LinearRecurrenceNs96 D J x) (v : LinearRecurrenceNs162 D J (PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 a *ᵥ x)) : x = 0 :=
  star_eq_zero.1 (u.matrix_linear_le_lem_32.mvpoly_poly_eq_lem_14 P (by rw [norm_eq_lem_308, ← A.coreArithmeticDef_20 u.1]; exact neg_nonneg.2 (v.le P)))
theorem LinearRecurrenceNs94.matrix_linear_eq_lem_8814 (A : LinearRecurrenceNs94 D a) (x) : CoreArithmeticNs20 D ℂ *ᵥ matrixMatrixDef_14 a *ᵥ CoreArithmeticNs20 D ℂ *ᵥ x = CoreArithmeticNs20 D ℂ *ᵥ matrixMatrixDef_14 a *ᵥ x := by
  conv_rhs => rw [← matrix_linear_exists_lem_22 (D := D) x, mulVec_add, mulVec_add, mulVec_add, mulVec_add, A.tensorLiouvilleDef_20 (prod_eq_lem_6 x), A.fix _ (log_sum_prod_exists_lem x), (polynomial_rings_exists_lem_626 (log_sum_prod_exists_lem x)).1, add_zero,
    add_zero]
variable (h : ConvexMeasureNs26 D J)
include h
theorem submodule_mem_lem_344 : linearRecurrenceDef_108 D J ∈ G D ℂ 0 := sub_mem (Submodule.smul_mem _ _ (matrix_linear_mem_lem_418 h.1)) (Submodule.smul_mem _ _ polynomial_rings_lt_lem_158)
theorem linear_recurrence_mem_lem_152 (u : s ∈ G D ℂ 2) : ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ s = -s := by
  rw [linear_recurrence_eq_lem_636 u, matrix_linear_eq_lem_6646 (normSumDef_16 h) _ u, matrix_linear_eq_zero_lem_1714 h]; simp
theorem linear_recurrence_mem_lem_14 (u : x ∈ G D ℂ 1) : LinearRecurrenceNs162 D J (ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x) ∧ LinearRecurrenceNs96 D J (x + ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x) := by
  have e : ∀ v ∈ G D ℝ 1, ad D.L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ ad D.L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ mvpoly_poly_eq_lem_10 v = -(4 : ℂ)⁻¹ • mvpoly_poly_eq_lem_10 v := fun v m => by
    have := (h.2.2.1.choose_spec v m).1
    rw [smul_mulVec, pow_two, ← mulVec_mulVec] at this
    rw [linear_recurrence_exists_lem_4, linear_recurrence_exists_lem_4, show ad D.L ℝ J *ᵥ _ = -(4 : ℝ)⁻¹ • v by linear_combination (norm := module) (4 : ℝ)⁻¹ • this]
    exact funext fun i => by simp [mvpoly_poly_eq_lem_10]
  have e' : ad D.L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ ad D.L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ x = -(4 : ℂ)⁻¹ • x := by
    obtain ⟨p, p1, q, witt_subspace_eq_lem_336, rfl⟩ := linear_recurrence_exists_lem_120 u
    simp only [mulVec_add, mulVec_smul, e p p1, e q witt_subspace_eq_lem_336]; module
  have : ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x = -(ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x) := by
    rw [linear_recurrence_eq_lem_636 (linear_recurrence_mem_lem_148 (submodule_mem_lem_344 h) u), linear_recurrence_eq_lem_636 u, mulVec_sub, mulVec_smul, mulVec_smul, e']
    linear_combination (norm := module) I_mul_I • (-(4 : ℂ)⁻¹ • x)
  exact ⟨⟨linear_recurrence_mem_lem_148 (submodule_mem_lem_344 h) u, this⟩, add_mem u (linear_recurrence_mem_lem_148 (submodule_mem_lem_344 h) u), by rw [mulVec_add, this, add_neg_cancel]⟩
theorem linear_recurrence_mem_lem_90 (u : x ∈ G D ℂ 0) : ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x = ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x := by
  have e : ∀ v ∈ G D ℝ 0, ad D.L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ ad D.L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ ad D.L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ mvpoly_poly_eq_lem_10 v = -(ad D.L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ mvpoly_poly_eq_lem_10 v) := fun v m => by
    have := (h.2.1 v m).1
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this
    rw [linear_recurrence_exists_lem_4, linear_recurrence_exists_lem_4, linear_recurrence_exists_lem_4, this]
    exact funext fun i => ofReal_neg _
  have e' : ad D.L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ ad D.L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ ad D.L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ x = -(ad D.L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ x) := by
    obtain ⟨p, p1, q, witt_subspace_eq_lem_336, rfl⟩ := linear_recurrence_exists_lem_120 u
    simp only [mulVec_add, mulVec_smul, e p p1, e q witt_subspace_eq_lem_336]; module
  rw [linear_recurrence_eq_lem_636 (linear_recurrence_mem_lem_148 (submodule_mem_lem_344 h) (linear_recurrence_mem_lem_148 (submodule_mem_lem_344 h) u)), linear_recurrence_eq_lem_636 (linear_recurrence_mem_lem_148 (submodule_mem_lem_344 h) u), linear_recurrence_eq_lem_636 u]
  simp only [Nat.cast_zero, mul_zero, zero_smul, sub_zero, mulVec_smul, e']
  linear_combination (norm := module) I_mul_I • (I • ad D.L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ x)
theorem matrix_linear_mem_lem_2048 (x : IsPolynomialRingsEqPred490 n ℂ) : CoreArithmeticNs20 D ℂ *ᵥ ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x = ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ CoreArithmeticNs20 D ℂ *ᵥ x ∧
    PolynomialRingsNs244 D ℂ *ᵥ ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x = ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ PolynomialRingsNs244 D ℂ *ᵥ x ∧
    BinaryPolynomial D ℂ *ᵥ ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x = ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ BinaryPolynomial D ℂ *ᵥ x := by
  simpa only [matrix_linear_eq_zero_lem_1528 (submodule_mem_lem_344 h), sum_eq_zero_lem_176, zero_mulVec, add_zero] using matrix_linear_exists_lem_284 (D := D) (linearRecurrenceDef_108 D J) x
theorem linear_recurrence_eq_zero_lem_36 (u : ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x = -x) (v : s ∈ G D ℂ 2) : ad D.L ℂ x *ᵥ s = 0 := by
  rw [← neg_neg x, ← u, matrix_linear_eq_lem_11984, neg_mulVec, matrix_linear_eq_lem_6646 (normSumDef_16 h) _ v, matrix_linear_eq_zero_lem_242, mul_zero, zero_smul, neg_zero]
theorem matrix_linear_dvd_of_ideal_prime_lem (A : LinearRecurrenceNs94 D a) (B : LinearRecurrenceNs94 D b) (e : a * b = 1) {η : IsPolynomialRingsEqPred490 n ℂ} (t : ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ η = -η)
    (f : ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ matrixMatrixDef_14 b *ᵥ (linearRecurrenceDef_108 D J + η) = ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ matrixMatrixDef_14 b *ᵥ (linearRecurrenceDef_108 D J + η)) :
    LinearRecurrenceNs162 D J (PolynomialRingsNs244 D ℂ *ᵥ η) ∧ (∀ χ, MatrixLinearNs2040 D J χ → -IsDiffOnDiffNormMemPred D χ (PolynomialRingsNs244 D ℂ *ᵥ η) ≤ 4 * (mvpoly_poly_eq_lem_10 χ ⬝ᵥ BinaryPolynomial D ℂ *ᵥ η).im) ∧
      ad D.L ℂ (CoreArithmeticNs20 D ℂ *ᵥ matrixMatrixDef_14 a *ᵥ linearRecurrenceDef_108 D J) *ᵥ (PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 a *ᵥ matrix_det_eq_lem_2 ℂ D.w + PolynomialRingsNs244 D ℂ *ᵥ η) = 0 := by
  have P : MatrixLinearNs2040 D J h.2.2.1.choose := fun v m => (h.2.2.1.choose_spec v m).2
  have matrixLinearDef_184 : ∀ x, matrixMatrixDef_14 a *ᵥ matrixMatrixDef_14 b *ᵥ x = x := fun x => by rw [mulVec_mulVec, ← matrix_eq_lem_156, e, matrix_eq_lem_608, one_mulVec]
  have t0 : ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ CoreArithmeticNs20 D ℂ *ᵥ η = -(CoreArithmeticNs20 D ℂ *ᵥ η) := by rw [← (matrix_linear_mem_lem_2048 h η).1, t, mulVec_neg]
  have t1 : LinearRecurrenceNs162 D J (PolynomialRingsNs244 D ℂ *ᵥ η) := ⟨prod_eq_lem_6 η, by rw [← (matrix_linear_mem_lem_2048 h η).2.1, t, mulVec_neg]⟩
  obtain ⟨c0, c1, c2⟩ : CoreArithmeticNs20 D ℂ *ᵥ (linearRecurrenceDef_108 D J + η) = linearRecurrenceDef_108 D J + CoreArithmeticNs20 D ℂ *ᵥ η ∧ PolynomialRingsNs244 D ℂ *ᵥ (linearRecurrenceDef_108 D J + η) = PolynomialRingsNs244 D ℂ *ᵥ η ∧
    BinaryPolynomial D ℂ *ᵥ (linearRecurrenceDef_108 D J + η) = BinaryPolynomial D ℂ *ᵥ η := by simp only [mulVec_add, matrix_linear_eq_zero_lem_1528 (submodule_mem_lem_344 h), zero_add, and_self]
  have y2 : ∀ s ∈ G D ℂ 2, ad D.L ℂ (linearRecurrenceDef_108 D J + η) *ᵥ s = -s ∧ ad D.L ℂ (CoreArithmeticNs20 D ℂ *ᵥ (linearRecurrenceDef_108 D J + η)) *ᵥ s = -s := fun s u => by
    rw [c0, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7480, add_mulVec, add_mulVec, linear_recurrence_mem_lem_152 h u, linear_recurrence_eq_zero_lem_36 h t u, linear_recurrence_eq_zero_lem_36 h t0 u, add_zero, and_self]
  have core_arithmetic_le_lem_1694 : ∀ x ∈ G D ℂ 1, LinearRecurrenceNs162 D J (ad D.L ℂ (CoreArithmeticNs20 D ℂ *ᵥ (linearRecurrenceDef_108 D J + η)) *ᵥ x) := fun x u => ⟨linear_recurrence_mem_lem_148 (matrix_abs_lt_lem_2 _) u, by
    have j : ∀ x, ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ ad D.L ℂ (CoreArithmeticNs20 D ℂ *ᵥ η) *ᵥ x = -(ad D.L ℂ (CoreArithmeticNs20 D ℂ *ᵥ η) *ᵥ x) +
      ad D.L ℂ (CoreArithmeticNs20 D ℂ *ᵥ η) *ᵥ ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ x := fun x => by rw [matrix_linear_eq_lem_128, t0, matrix_linear_eq_lem_11984, neg_mulVec]
    have r := (linear_recurrence_mem_lem_14 h (linear_recurrence_mem_lem_148 (matrix_abs_lt_lem_2 η) u)).1.2
    rw [j, mulVec_add, mulVec_neg, j, j, (linear_recurrence_mem_lem_14 h u).1.2, mulVec_neg] at r
    rw [c0, matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, j, (linear_recurrence_mem_lem_14 h u).1.2]
    linear_combination (norm := module) -(2 : ℂ)⁻¹ • r⟩
  generalize linearRecurrenceDef_108 D J + η = y at f c0 c1 c2 y2 core_arithmetic_le_lem_1694
  have matrix_linear_ne_zero_lem_38 : BinaryPolynomial D ℂ *ᵥ matrixMatrixDef_14 b *ᵥ y = 0 := by
    have := congrArg (BinaryPolynomial D ℂ *ᵥ ·) f
    simp only [(matrix_linear_mem_lem_2048 h _).2.2, linear_recurrence_mem_lem_152 h (log_sum_prod_exists_lem _), mulVec_neg, neg_neg] at this
    linear_combination (norm := module) (2 : ℂ)⁻¹ • this
  have matrix_linear_mem_lem_1776 : LinearRecurrenceNs96 D J (PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 b *ᵥ y) := ⟨prod_eq_lem_6 _, by
    have := congrArg (PolynomialRingsNs244 D ℂ *ᵥ ·) f
    simp only [(matrix_linear_mem_lem_2048 h _).2.1, (linear_recurrence_mem_lem_14 h (prod_eq_lem_6 _)).1.2] at this
    linear_combination (norm := module) -(2 : ℂ)⁻¹ • this⟩
  have k := A.matrix_linear_le_of_matrix_lem_2 (matrix_det_eq_lem_2 ℂ D.w) (matrixMatrixDef_14 b *ᵥ y)
  rw [matrixLinearDef_184, ← matrix_linear_exists_lem_22 (D := D) (matrixMatrixDef_14 b *ᵥ y), matrix_linear_ne_zero_lem_38, add_zero, ← W, mulVec_add, submodule_iff_lem_66.1 (matrix_abs_lt_lem_2 _), submodule_iff_lem_66.1 (prod_eq_lem_6 _), Nat.cast_zero, zero_smul, zero_add,
    Nat.cast_one, one_smul] at k
  have linear_recurrence_eq_lem_486 := congrArg (PolynomialRingsNs244 D ℂ *ᵥ ·) k
  have linear_recurrence_eq_lem_500 := congrArg (BinaryPolynomial D ℂ *ᵥ ·) k
  simp only [(matrix_linear_exists_lem_284 (matrixMatrixDef_14 a *ᵥ _) y).2, A.w, ← W.eq_1, c1, c2, submodule_iff_lem_66.1 (prod_eq_lem_6 _), submodule_iff_lem_66.1 (log_sum_prod_exists_lem _), Nat.cast_one, one_smul,
    matrix_eq_lem_1910 _ (CoreArithmeticNs20 D ℂ *ᵥ y), (y2 _ (log_sum_prod_exists_lem _)).2, neg_neg] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  have h_eq_hyp_8918 := A.matrix_linear_eq_lem_3368 P matrix_linear_mem_lem_1776 (linear_recurrence_eq_lem_486 ▸ ⟨add_mem (prod_eq_lem_6 _) (neg_mem (core_arithmetic_le_lem_1694 _ (prod_eq_lem_6 _)).1), by
    rw [mulVec_add, mulVec_neg, t1.2, (core_arithmetic_le_lem_1694 _ (prod_eq_lem_6 _)).2, neg_add]⟩)
  have z0 : CoreArithmeticNs20 D ℂ *ᵥ matrixMatrixDef_14 b *ᵥ y = matrixMatrixDef_14 b *ᵥ y := by simpa only [matrix_linear_ne_zero_lem_38, h_eq_hyp_8918, add_zero] using matrix_linear_exists_lem_22 (D := D) (matrixMatrixDef_14 b *ᵥ y)
  rw [h_eq_hyp_8918, mulVec_zero, mulVec_zero] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  have tt : ad D.L ℂ (CoreArithmeticNs20 D ℂ *ᵥ η) *ᵥ PolynomialRingsNs244 D ℂ *ᵥ η = 0 := by
    have r := (core_arithmetic_le_lem_1694 _ t1.1).2
    rw [c0, matrix_linear_eq_lem_7480, add_mulVec, t1.2, mulVec_add, mulVec_neg, t1.2, matrix_linear_eq_lem_128, t0, t1.2, matrix_linear_eq_lem_11984, neg_mulVec, mulVec_neg] at r
    linear_combination (norm := module) -r
  have U := add_mem (prod_eq_lem_6 (D := D) (matrixMatrixDef_14 a *ᵥ matrix_det_eq_lem_2 ℂ D.w)) (prod_eq_lem_6 η)
  have u0 : ad D.L ℂ (CoreArithmeticNs20 D ℂ *ᵥ y) *ᵥ (PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 a *ᵥ matrix_det_eq_lem_2 ℂ D.w + PolynomialRingsNs244 D ℂ *ᵥ η) = 0 := by
    rw [mulVec_add, ← add_neg_eq_zero.1 linear_recurrence_eq_lem_486.symm, c0, matrix_linear_eq_lem_7480, add_mulVec, t1.2, tt, add_zero, add_neg_cancel]
  have core_arithmetic_eq_lem_15176 : ∀ χ, IsDiffOnDiffNormMemPred D χ (PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 a *ᵥ matrix_det_eq_lem_2 ℂ D.w + PolynomialRingsNs244 D ℂ *ᵥ η) - IsDiffOnDiffNormMemPred D χ (PolynomialRingsNs244 D ℂ *ᵥ η) = 4 * (mvpoly_poly_eq_lem_10 χ ⬝ᵥ BinaryPolynomial D ℂ *ᵥ η).im := fun χ => by
    have r : ∀ M : CoreArithmeticNs1920 n ℝ, matrixMatrixDef_14 M *ᵥ matrixMatrixDef_14 a *ᵥ matrix_det_eq_lem_2 ℂ D.w = mvpoly_poly_eq_lem_10 (M *ᵥ a *ᵥ matrix_det_eq_lem_2 ℝ D.w) := fun M => by rw [matrix_linear_eq_of_matrix_lem_1158, matrix_linear_eq_of_matrix_lem_1158, linear_recurrence_eq_lem_130]; rfl
    obtain ⟨p, -, q, -, o⟩ := linear_recurrence_exists_lem_120 (prod_eq_lem_6 (D := D) η)
    have linear_recurrence_eq_lem_320 := congrArg (fun v => (mvpoly_poly_eq_lem_10 χ ⬝ᵥ v).im) linear_recurrence_eq_lem_500
    generalize BinaryPolynomial D ℂ *ᵥ η = ζ at linear_recurrence_eq_lem_320 ⊢
    rw [o, ← linear_recurrence_eq_lem_1000.2.1, r] at linear_recurrence_eq_lem_320 ⊢
    rw [← add_assoc, show mvpoly_poly_eq_lem_10 _ + mvpoly_poly_eq_lem_10 _ = mvpoly_poly_eq_lem_10 (_ + _) from funext fun _ => (ofReal_add _ _).symm, linear_recurrence_eq_lem_978, linear_recurrence_eq_lem_978, matrix_linear_eq_lem_7480, add_mulVec, dotProduct_add]
    simp only [← linear_recurrence_eq_lem_1000.2.2, r, mulVec_add, mulVec_smul, linear_recurrence_exists_lem_4, dotProduct_add, dotProduct_smul, smul_eq_mul,
      show ∀ v, mvpoly_poly_eq_lem_10 χ ⬝ᵥ mvpoly_poly_eq_lem_10 v = ((χ ⬝ᵥ v : ℝ) : ℂ) from fun v => by simp [mvpoly_poly_eq_lem_10, dotProduct]] at linear_recurrence_eq_lem_320
    simp [-mulVec_mulVec] at linear_recurrence_eq_lem_320
    linarith
  generalize PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 a *ᵥ matrix_det_eq_lem_2 ℂ D.w + PolynomialRingsNs244 D ℂ *ᵥ η = u at U u0 core_arithmetic_eq_lem_15176
  have matrixLinearDef_936 : matrixMatrixDef_14 b *ᵥ y ∈ G D ℂ 0 := z0 ▸ matrix_abs_lt_lem_2 _
  have abs_ne_zero_lem_140 : ∀ x, LinearRecurrenceNs96 D J x → ad D.L ℂ (matrixMatrixDef_14 b *ᵥ y) *ᵥ x = 0 := fun x v => A.matrix_linear_eq_lem_3368 P ⟨linear_recurrence_mem_lem_148 matrixLinearDef_936 v.1, by
    have r := (linear_recurrence_mem_lem_14 h (linear_recurrence_mem_lem_148 matrixLinearDef_936 v.1)).1.2
    rw [matrix_linear_eq_lem_128 _ _ x, v.2, mulVec_zero, add_zero] at r ⊢
    rw [matrix_linear_eq_lem_128, f, v.2, mulVec_zero, add_zero] at r
    linear_combination (norm := module) (2 : ℂ)⁻¹ • r⟩ (by rw [A.submoduleAbsDef_2 _ v.1, matrixLinearDef_184]; exact core_arithmetic_le_lem_1694 _ (prod_eq_lem_6 _))
  have det_eq_lem_170 : ad D.L ℂ (matrixMatrixDef_14 b *ᵥ y) *ᵥ PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 b *ᵥ u = 0 := by rw [← z0, ← B.matrix_linear_eq_lem_8814, ← B.submoduleAbsDef_2 _ U, u0, mulVec_zero, mulVec_zero]
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := linear_recurrence_mem_lem_14 h (prod_eq_lem_6 (D := D) (matrixMatrixDef_14 b *ᵥ u))
  have up : LinearRecurrenceNs96 D J (PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 b *ᵥ u) := ⟨prod_eq_lem_6 _, witt_subspace_eq_lem_336.mvpoly_poly_eq_lem_14 P (by
    have := abs_ne_zero_lem_140 _ core_arithmetic_exists_lem_182
    rw [mulVec_add, det_eq_lem_170, zero_add] at this
    rw [IsDiffOnDiffNormMemPred, prime_spectrum_ideal_norm_ideal_le_lem_2 (y := matrixMatrixDef_14 b *ᵥ y) (c := 0) (fun s v => by rw [← B.fix s v, ← B.matrix_linear_le_of_matrix_lem_2, (y2 s v).1, mulVec_neg]) witt_subspace_eq_lem_336.1 witt_subspace_eq_lem_336.matrix_linear_le_lem_32.1
      (by rw [this, zero_smul]) (by rw [abs_ne_zero_lem_140 _ witt_subspace_eq_lem_336.matrix_linear_le_lem_32, zero_smul]) (by simp)]
    simp)⟩
  refine ⟨t1, fun χ v => by linarith [core_arithmetic_eq_lem_15176 χ, up.suppSumProdDef v, B.coreArithmeticDef_20 (χ := χ) U], ?_⟩
  have := A.submoduleAbsDef_2 (linearRecurrenceDef_108 D J) up.1
  rw [up.2, mulVec_zero, mulVec_zero, eq_sub_of_add_eq (show PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 b *ᵥ u + _ = _ by
    simpa only [B.tensorLiouvilleDef_20 U, zero_add] using matrix_linear_exists_lem_22 (D := D) (matrixMatrixDef_14 b *ᵥ u)), mulVec_sub, matrixLinearDef_184, A.fix _ (log_sum_prod_exists_lem _), mulVec_sub, (matrix_linear_eq_zero_lem_806 U).2.1,
    (polynomial_rings_exists_lem_626 (log_sum_prod_exists_lem _)).2.1, sub_zero] at this
  exact this.symm
omit h in
theorem det_le_lem_20 {X : CoreArithmeticNs1920 n ℂ} (h : ∀ (c : ℂ) x, x ≠ 0 → X *ᵥ x = c • x → 1 ≤ ‖c‖) : 1 ≤ ‖X.det‖ := by
  rw [det_eq_prod_roots_charpoly]
  refine Multiset.prod_induction (fun z : ℂ => 1 ≤ ‖z‖) _ (fun a b u v => norm_mul a b ▸ one_le_mul_of_one_le_of_one_le u v) norm_one.ge
    fun c u => ?_
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly X c).symm.trans (Polynomial.isRoot_of_mem_roots u))
  exact h c x x0 ((sub_eq_zero.1 (sub_mulVec _ _ x ▸ e)).symm.trans (funext fun i => by simp [scalar_apply, mulVec_diagonal]))
def matrix_eq_zero_lem_4 (D : SchemesCurvesNs262 n) (J : IsPolynomialRingsEqPred490 n ℝ) : CoreArithmeticNs1920 n ℂ := (2 : ℂ)⁻¹ • (ad D.L ℂ (linearRecurrenceDef_108 D J) - 1) * ad D.L ℂ (linearRecurrenceDef_108 D J) * CoreArithmeticNs20 D ℂ
def witt_subspace_eq_lem_336 (D : SchemesCurvesNs262 n) (J : IsPolynomialRingsEqPred490 n ℝ) : CoreArithmeticNs1920 n ℂ := -(ad D.L ℂ (linearRecurrenceDef_108 D J) * PolynomialRingsNs244 D ℂ)
theorem matrix_det_eq_lem_276 (B : LinearRecurrenceNs94 D b) : 1 ≤ ‖(1 + witt_subspace_eq_lem_336 D J * (matrixMatrixDef_14 b - 1)).det‖ := det_le_lem_20 fun c x x0 e => by
  have P : MatrixLinearNs2040 D J h.2.2.1.choose := fun v m => (h.2.2.1.choose_spec v m).2
  by_cases c1 : c = 1
  · rw [c1, norm_one]
  have matrix_linear_le_lem_2338 : ∀ (c : ℂ) x, LinearRecurrenceNs162 D J x → LinearRecurrenceNs162 D J (c • x) := fun c x u => ⟨Submodule.smul_mem _ _ u.1, by rw [mulVec_smul, u.2, smul_neg]⟩
  rw [add_mulVec, one_mulVec, witt_subspace_eq_lem_336, ← mulVec_mulVec, neg_mulVec, ← mulVec_mulVec] at e
  have u : LinearRecurrenceNs162 D J x := by
    have := matrix_linear_le_lem_2338 (1 - c)⁻¹ _ (linear_recurrence_mem_lem_14 h (prod_eq_lem_6 ((matrixMatrixDef_14 b - 1) *ᵥ x))).1
    rwa [show _ *ᵥ _ *ᵥ _ = (1 - c) • x by linear_combination (norm := module) -e, inv_smul_smul₀ (sub_ne_zero.2 (Ne.symm c1))] at this
  rw [sub_mulVec, one_mulVec, mulVec_sub, (matrix_linear_eq_zero_lem_806 u.1).2.1, mulVec_sub, u.2] at e
  have v := (linear_recurrence_mem_lem_14 h (prod_eq_lem_6 (matrixMatrixDef_14 b *ᵥ x))).2
  have k := B.coreArithmeticDef_20 (χ := h.2.2.1.choose) u.1
  rw [show PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 b *ᵥ x = (PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 b *ᵥ x + ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ PolynomialRingsNs244 D ℂ *ᵥ matrixMatrixDef_14 b *ᵥ x) + c • x by
    linear_combination (norm := module) e] at k
  have u' := matrix_linear_le_lem_2338 c x u
  generalize _ + ad D.L ℂ (linearRecurrenceDef_108 D J) *ᵥ _ = z at v k
  rw [IsDiffOnDiffNormMemPred, star_add, matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, prime_spectrum_ideal_norm_ideal_le_lem_2 (c := 0) (fun _ => linear_recurrence_mem_lem_152 h) v.1 u'.matrix_linear_le_lem_32.1 (by rw [v.2, zero_smul])
    (by rw [u'.matrix_linear_le_lem_32.2, zero_smul]) (by simp), prime_spectrum_ideal_norm_ideal_le_lem_2 (c := -1) (fun _ => linear_recurrence_mem_lem_152 h) u'.1 v.matrix_linear_le_lem_32.1 (by rw [u'.2, neg_one_smul])
    (by rw [v.matrix_linear_le_lem_32.2, neg_one_smul]) (by norm_num), add_zero, zero_add, dotProduct_add, add_im, ← IsDiffOnDiffNormMemPred, ← IsDiffOnDiffNormMemPred, norm_eq_zero_lem_14] at k
  have := v.suppSumProdDef P
  have := lt_of_not_ge (mt (u.mvpoly_poly_eq_lem_14 P) x0)
  exact (one_le_sq_iff_one_le_abs _).1 (by nlinarith) |>.trans (abs_norm c).le
theorem matrixLinearDef_926 (B : LinearRecurrenceNs94 D b) : (1 + (matrix_eq_zero_lem_4 D J + witt_subspace_eq_lem_336 D J + BinaryPolynomial D ℂ) * (matrixMatrixDef_14 b - 1)).det = (1 + matrix_eq_zero_lem_4 D J * (matrixMatrixDef_14 b - 1)).det * (1 + witt_subspace_eq_lem_336 D J * (matrixMatrixDef_14 b - 1)).det := by
  have matrix_linear_mem_lem_1776 : matrix_eq_zero_lem_4 D J * (matrixMatrixDef_14 b - 1) * witt_subspace_eq_lem_336 D J = 0 := matrix_eq_lem_776 fun v => by
    have u := neg_mem (linear_recurrence_mem_lem_148 (submodule_mem_lem_344 h) (prod_eq_lem_6 v))
    simp only [matrix_eq_zero_lem_4, witt_subspace_eq_lem_336, ← mulVec_mulVec, neg_mulVec, sub_mulVec (matrixMatrixDef_14 b), one_mulVec, mulVec_sub (CoreArithmeticNs20 D ℂ), B.tensorLiouvilleDef_20 u, (matrix_linear_eq_zero_lem_806 u).1, sub_zero,
      mulVec_zero, zero_mulVec]
  have matrix_linear_ne_zero_lem_38 : (matrixMatrixDef_14 b - 1) * BinaryPolynomial D ℂ = 0 := matrix_eq_lem_776 fun v => by rw [← mulVec_mulVec, sub_mulVec, B.fix _ (log_sum_prod_exists_lem v), one_mulVec, sub_self, zero_mulVec]
  generalize matrixMatrixDef_14 b - 1 = c at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  rw [show 1 + (matrix_eq_zero_lem_4 D J + witt_subspace_eq_lem_336 D J + BinaryPolynomial D ℂ) * c = (1 + matrix_eq_zero_lem_4 D J * c) * (1 + witt_subspace_eq_lem_336 D J * c) * (1 + BinaryPolynomial D ℂ * c) by
    linear_combination (norm := noncomm_ring) -(matrix_linear_mem_lem_1776 * c * (1 + BinaryPolynomial D ℂ * c)) - (matrix_eq_zero_lem_4 D J + witt_subspace_eq_lem_336 D J) * matrix_linear_ne_zero_lem_38 * c, det_mul, det_mul,
    det_one_add_mul_comm (BinaryPolynomial D ℂ), matrix_linear_ne_zero_lem_38, add_zero, det_one, mul_one]
theorem matrix_det_ne_zero_of_sum_lem_6 (cone : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) : ∃ C : ℝ, ∀ a b J', LinearRecurrenceNs94 D a → LinearRecurrenceNs94 D b → a * b = 1 → J' ∈ LinearRecurrenceNatNs8 D J → CoreArithmeticNs20 D ℂ *ᵥ matrixMatrixDef_14 a *ᵥ linearRecurrenceDef_108 D J = linearRecurrenceDef_108 D J' →
    1 ≤ ‖(1 + matrix_eq_zero_lem_4 D J * (matrixMatrixDef_14 b - 1)).det‖ ∧ ‖J'‖ ≤ C * ‖(1 + matrix_eq_zero_lem_4 D J * (matrixMatrixDef_14 b - 1)).det‖ ^ 2 := by
  obtain ⟨m, L', α, β, A⟩ := matrix_linear_eventually_lem_2 D
  obtain ⟨c1, -, -, -, C, _, c2, -⟩ := cone ⟨m, L', _, A.matrix_linear_nonempty_lem_12 h⟩
  obtain ⟨K, -, k⟩ := ((mvpolyPolyMvpolyDef_106 ℝ α).mulVecLin.domRestrict (G D ℝ 0 ⊓ ⨅ z ∈ {z ∈ G D ℝ 0 | mvpolyPolyMvpolyDef_106 ℝ α *ᵥ z = 0},
    LinearMap.ker (dotProductBilin ℝ ℝ z ∘ₗ (matrix_linear_mem_lem_2370 D.L ℝ).mulVecLin))).exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun ⟨d, d0, d1⟩ q => by
      simp only [SetLike.mem_coe, Submodule.mem_iInf] at d1
      exact Subtype.ext (A.submoduleDef_248 h d0 q (d1 _ ⟨polynomial_rings_lt_lem_158, A.matrix_linear_iff_lem_906⟩) (d1 _ ⟨d0, q⟩)))
  refine ⟨‖J‖ + K * (C + ‖mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J‖), fun a b J' IsPrimeValExistsPred4 Ab e p f => ?_⟩
  have matrixLinearDef_184 : mvpolyPolyMvpolyDef_106 ℂ α * mvpolyPolyMvpolyDef_106 ℂ β = 1 := by rw [← matrix_eq_lem_2100, A.inv, matrix_eq_lem_1778]
  have linear_recurrence_eq_lem_476 : ∀ v, CoreArithmeticNs20 D ℂ * ad D.L ℂ (mvpolyPolyMvpolyDef_106 ℂ β *ᵥ mvpolyPolyMvpolyDef_106 ℂ α *ᵥ v - v) = 0 := fun v => A.matrix_iff_lem_44.1 (by rw [mulVec_sub, A.matrix_linear_mem_lem_1938, sub_self])
  have t : ∀ a b, LinearRecurrenceNs94 D a → a * b = 1 → mvpolyPolyMvpolyDef_106 ℂ α * matrixMatrixDef_14 a * mvpolyPolyMvpolyDef_106 ℂ β * mvpolyPolyMvpolyDef_106 ℂ α = mvpolyPolyMvpolyDef_106 ℂ α * matrixMatrixDef_14 a := fun a b u e => matrix_eq_lem_776 fun v => by
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, A.matrix_iff_lem_44, (core_arithmetic_eq_of_matrix_lem_304 u.hm).matrix_linear_eq_lem_11628 (g' := matrixMatrixDef_14 b) (by rw [← matrix_eq_lem_156, e, matrix_eq_lem_608])]
    refine matrix_eq_lem_776 fun z => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← u.matrix_linear_eq_lem_8814, mulVec_mulVec _ (CoreArithmeticNs20 D ℂ) (ad D.L ℂ _), linear_recurrence_eq_lem_476, zero_mulVec, mulVec_zero,
      mulVec_zero, zero_mulVec]
  have t1 := t a b IsPrimeValExistsPred4 e
  have st : (mvpolyPolyMvpolyDef_106 ℂ α * matrixMatrixDef_14 a * mvpolyPolyMvpolyDef_106 ℂ β).map star = mvpolyPolyMvpolyDef_106 ℂ α * matrixMatrixDef_14 a * mvpolyPolyMvpolyDef_106 ℂ β := by ext; simp [mul_apply, mvpolyPolyMvpolyDef_106, matrixMatrixDef_14]
  have core_arithmetic_iff_lem_206 : mvpolyPolyMvpolyDef_106 ℂ α * matrixMatrixDef_14 a * mvpolyPolyMvpolyDef_106 ℂ β * (mvpolyPolyMvpolyDef_106 ℂ α * matrixMatrixDef_14 b * mvpolyPolyMvpolyDef_106 ℂ β) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, t1, Matrix.mul_assoc _ (matrixMatrixDef_14 a), ← matrix_eq_lem_156, e, matrix_eq_lem_608, Matrix.mul_one, matrixLinearDef_184]
  have am : ∀ J, mvpolyPolyMvpolyDef_106 ℂ α *ᵥ linearRecurrenceDef_108 D J = -I • mvpoly_poly_eq_lem_10 (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J) := fun J => by
    rw [linearRecurrenceDef_108, mulVec_sub, mulVec_smul, mulVec_smul, A.matrix_linear_iff_lem_906, smul_zero, sub_zero, matrix_linear_eq_of_matrix_lem_1158, ← matrix_eq_lem_1014 ofRealHom]; rfl
  have d1 : (1 + matrix_eq_zero_lem_4 D J * (matrixMatrixDef_14 b - 1)).det = (1 + (mvpolyPolyMvpolyDef_106 ℂ α * matrixMatrixDef_14 b * mvpolyPolyMvpolyDef_106 ℂ β - 1) * PolynomialRingsNs280.pm ⟨m, L', _, A.matrix_linear_nonempty_lem_12 h⟩ (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J)).det := by
    have e1 : matrix_eq_zero_lem_4 D J = matrix_eq_zero_lem_4 D J * mvpolyPolyMvpolyDef_106 ℂ β * mvpolyPolyMvpolyDef_106 ℂ α := matrix_eq_lem_776 fun v => by
      have := congrArg (· *ᵥ linearRecurrenceDef_108 D J) (linear_recurrence_eq_lem_476 v)
      simp only [← mulVec_mulVec, matrix_eq_lem_1910 _ (linearRecurrenceDef_108 D J), mulVec_neg, (matrix_linear_mem_lem_2048 h _).1, zero_mulVec, neg_eq_zero, mulVec_sub, sub_eq_zero] at this
      simp only [matrix_eq_zero_lem_4, ← mulVec_mulVec, this]
    have e2 : mvpolyPolyMvpolyDef_106 ℂ α * matrix_eq_zero_lem_4 D J = PolynomialRingsNs280.pm ⟨m, L', _, A.matrix_linear_nonempty_lem_12 h⟩ (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J) * mvpolyPolyMvpolyDef_106 ℂ α := matrix_eq_lem_776 fun v => by
      simp only [matrix_eq_zero_lem_4, PolynomialRingsNs280.pm, PolynomialRingsNs280.artinGaloisDef_152, pow_two, ← mulVec_mulVec, smul_mulVec, sub_mulVec, one_mulVec, mulVec_smul, mulVec_sub, A.matrix_linear_eq_lem_2952, am, matrix_linear_eq_zero_lem_1314]
      rw [mulVec_mulVec v, A.matrix_linear_eq_zero_lem_960]
      linear_combination (norm := module) I_mul_I • ((2 : ℂ)⁻¹ • ad L' ℂ (mvpoly_poly_eq_lem_10 (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J)) *ᵥ ad L' ℂ (mvpoly_poly_eq_lem_10 (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J)) *ᵥ mvpolyPolyMvpolyDef_106 ℂ α *ᵥ v)
    have t2 := t b a Ab (mul_eq_one_comm.1 e)
    generalize mvpolyPolyMvpolyDef_106 ℂ α * matrixMatrixDef_14 b * mvpolyPolyMvpolyDef_106 ℂ β = b' at t2
    rw [e1, Matrix.mul_assoc, det_one_add_mul_comm, Matrix.mul_sub, ← t2, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc b',
      ← Matrix.mul_assoc (mvpolyPolyMvpolyDef_106 ℂ α), e2, Matrix.mul_assoc _ (mvpolyPolyMvpolyDef_106 ℂ α), matrixLinearDef_184, Matrix.mul_one, sub_mul, one_mul]
  have ay : (mvpolyPolyMvpolyDef_106 ℂ α * matrixMatrixDef_14 a * mvpolyPolyMvpolyDef_106 ℂ β) *ᵥ mvpoly_poly_eq_lem_10 (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J) = mvpoly_poly_eq_lem_10 (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J') := smul_right_injective _ (neg_ne_zero.2 I_ne_zero) (by
    show -I • _ = -I • _
    rw [← mulVec_smul, ← am, ← am, mulVec_mulVec, t1, ← f, mulVec_mulVec _ _ (CoreArithmeticNs20 D ℂ), A.matrix_linear_eq_zero_lem_960, mulVec_mulVec])
  have hm : MatrixLinearNs2814 L' (mvpolyPolyMvpolyDef_106 ℂ α * matrixMatrixDef_14 a * mvpolyPolyMvpolyDef_106 ℂ β) := fun u => matrix_eq_lem_776 fun v => by
    rw [← mulVec_mulVec, ← A.matrix_linear_mem_lem_1938 u, ← A.matrix_linear_mem_lem_1938 v, ← A.matrix_linear_eq_lem_2952, ← mulVec_mulVec _ (ad L' ℂ _)]
    simp only [mulVec_mulVec _ (mvpolyPolyMvpolyDef_106 ℂ α * matrixMatrixDef_14 a * mvpolyPolyMvpolyDef_106 ℂ β) (mvpolyPolyMvpolyDef_106 ℂ α), t1]
    simp only [← mulVec_mulVec, IsPrimeValExistsPred4.matrix_linear_le_of_matrix_lem_2, A.matrix_linear_eq_lem_2952]
  generalize mvpolyPolyMvpolyDef_106 ℂ α * matrixMatrixDef_14 a * mvpolyPolyMvpolyDef_106 ℂ β = a' at st core_arithmetic_iff_lem_206 ay hm
  generalize mvpolyPolyMvpolyDef_106 ℂ α * matrixMatrixDef_14 b * mvpolyPolyMvpolyDef_106 ℂ β = b' at core_arithmetic_iff_lem_206 d1
  have sumDef_200 := A.combinatorics_graph_exists_lem_4 h (mem_connectedComponentIn h)
  have core_arithmetic_le_lem_1694 := A.combinatorics_graph_exists_lem_4 h p
  have u := isUnit_det_of_right_inverse core_arithmetic_iff_lem_206
  have g := (c1 a' ⟨u, hm⟩ _ sumDef_200 _ ⟨core_arithmetic_le_lem_1694, by rw [ay, sub_self, mulVec_zero]⟩).2.2
  obtain ⟨g1, g2, coreArithmeticDef_2204, -⟩ := c2 _ core_arithmetic_le_lem_1694
  have nm := ZeroHomClass.bound_of_antilipschitz _ k ⟨J' - J, sub_mem (S := Submodule ℝ _) (LinearRecurrenceNatNs8.convex_measure_le_lem_18 p).1 h.1, by
    simp only [SetLike.mem_coe, Submodule.mem_iInf]; exact fun z v => (A.abs_exists_lem_148 h p).2 z v.1 v.2⟩
  replace nm : ‖J' - J‖ ≤ K * ‖mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J' - mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J‖ := nm.trans_eq (congrArg (K * ‖·‖) (mulVec_sub (mvpolyPolyMvpolyDef_106 ℝ α) J' J))
  have matrix_linear_eq_lem_2250 : ad L' ℂ (mvpoly_poly_eq_lem_10 (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J)) * (ad L' ℂ (mvpoly_poly_eq_lem_10 (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J)) * ad L' ℂ (mvpoly_poly_eq_lem_10 (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J))) = -ad L' ℂ (mvpoly_poly_eq_lem_10 (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J)) := by
    have := congrArg ofRealHom.mapMatrix (A.matrix_linear_nonempty_lem_12 h).1
    rw [map_pow, map_neg, pow_three] at this
    rw [matrix_eq_lem_400]; exact this
  clear c1 c2 k
  have det_le_lem_16 := det_ne_zero_lem_14 (R := ℂ) (A.matrix_linear_nonempty_lem_12 h)
  have matrixLinearDef_800 := matrix_linear_eq_lem_290 (L := L') (mvpoly_poly_eq_lem_10 (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J))
  have coreArithmeticDef_352 : matrix_linear_mem_lem_2370 L' ℂ * b' = a'ᵀ * matrix_linear_mem_lem_2370 L' ℂ := by rw [← mul_one (a'ᵀ * _), ← core_arithmetic_iff_lem_206, ← mul_assoc, hm.matrix_linear_mem_lem_2370 core_arithmetic_iff_lem_206]
  rw [st, nonsing_inv_mul_cancel_right _ _ u] at g
  simp only [CombinatoricsGraphNs1064.tensorKronecker, PolynomialRingsNs280.detDef_26, PolynomialRingsNs280.co, PolynomialRingsNs280.e2, PolynomialRingsNs280.pm, PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.artinGaloisDef_152, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, matrix_linear_eq_zero_lem_986, mulVec_zero, smul_zero,
    sub_zero, star_zero, neg_zero, sum_eq_zero_lem_176, mul_zero, add_zero, mul_one] at g d1
  generalize ad L' ℂ (mvpoly_poly_eq_lem_10 (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J)) = Y at g d1 matrix_linear_eq_lem_2250 matrixLinearDef_800
  have pp : -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) * -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) = -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) := by
    simp only [neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, matrix_linear_eq_lem_2250, mul_neg]
    linear_combination (norm := module) I_mul_I • ((4 : ℂ)⁻¹ • (Y * Y))
  have abs_ne_zero_lem_140 : matrix_linear_mem_lem_2370 L' ℂ * (2 : ℂ)⁻¹ • (I • Y - Y * Y) = (-((2 : ℂ)⁻¹ • (I • Y + Y * Y)))ᵀ * matrix_linear_mem_lem_2370 L' ℂ := by
    simp only [transpose_neg, transpose_smul, transpose_add, transpose_mul, neg_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub,
      mul_assoc, matrixLinearDef_800, mul_neg, ← mul_assoc Yᵀ (matrix_linear_mem_lem_2370 L' ℂ), neg_neg]
    module
  generalize -((2 : ℂ)⁻¹ • (I • Y + Y * Y)) = pl at g pp abs_ne_zero_lem_140
  generalize (2 : ℂ)⁻¹ • (I • Y - Y * Y) = pm at d1 abs_ne_zero_lem_140
  have d2 : (1 + (b' - 1) * pm).det = (pl * a' * pl + (1 - pl)).det := mul_left_cancel₀ det_le_lem_16 (by
    rw [show pl * a' * pl + (1 - pl) = 1 + pl * (a' - 1) * pl by linear_combination (norm := noncomm_ring) pp, det_one_add_mul_comm _ pl,
      ← mul_assoc pl, pp, ← det_mul, ← det_transpose (1 + pl * _), mul_comm (det _), ← det_mul]
    simp only [transpose_add, transpose_mul, transpose_sub, transpose_one]
    exact congrArg det (by linear_combination (norm := noncomm_ring) coreArithmeticDef_352 * pm + (a'ᵀ - 1) * abs_ne_zero_lem_140))
  rw [pp, add_sub_cancel, det_one, norm_one, ← d2, ← d1, ← pow_two] at g
  have δ0 := norm_nonneg (1 + matrix_eq_zero_lem_4 D J * (matrixMatrixDef_14 b - 1)).det
  generalize ‖(1 + matrix_eq_zero_lem_4 D J * (matrixMatrixDef_14 b - 1)).det‖ = δ at g δ0
  have h_step_hyp_59176 : 1 ≤ δ ^ 2 := by nlinarith
  have a1 : ‖mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J'‖ ≤ C * δ ^ 2 := by
    have := mul_le_mul_of_nonneg_right coreArithmeticDef_2204 (sq_nonneg δ)
    rwa [mul_assoc, g, mul_one] at this
  have a2 := mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add a1 (le_mul_of_one_le_right (norm_nonneg (mvpolyPolyMvpolyDef_106 ℝ α *ᵥ J)) h_step_hyp_59176))) K.2
  exact ⟨by nlinarith, by
    linarith [norm_le_insert' J' J, le_mul_of_one_le_right (norm_nonneg J) h_step_hyp_59176, show (K : ℝ) * _ ≤ K * _ from a2]⟩
end MixedShimura.PolynomialRingsNs8
