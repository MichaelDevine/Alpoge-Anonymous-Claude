import Proofs.MatrixLinear.SMatrixLinearEqPart3

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.S
open Matrix Complex PureShimura PureShimura.L Set
open OptimalSubvarieties (matrixMatrixDef_14)
open NormedSpace (exp)
variable {n k : ℕ} {D : SchemesCurvesNs262 n} {y y₀ v v' v₀ t Y : IsPolynomialRingsEqPred490 n ℝ} {s s' s₀ μ μ₀ : IsPolynomialRingsEqPred490 n ℂ} {a a' b : CoreArithmeticNs1920 n ℝ}

section
variable {R : Type} [Field R] [CharZero R] {x z : IsPolynomialRingsEqPred490 n R}
theorem matrix_linear_eq_lem_4700 {M N : CoreArithmeticNs1920 n R} (h : ∀ j, ∀ u ∈ G D R j, M *ᵥ u = N *ᵥ u) : M = N := matrix_eq_lem_776 fun u => by
  rw [← matrix_linear_exists_lem_22 (D := D) u, mulVec_add, mulVec_add, mulVec_add, mulVec_add, h _ _ (matrix_abs_lt_lem_2 u), h _ _ (prod_eq_lem_6 u), h _ _ (log_sum_prod_exists_lem u)]
theorem matrix_linear_eq_zero_lem_726 (h : x ∈ G D R (k + 1)) : ad D.L R x ^ 3 = 0 := matrix_linear_eq_lem_4700 (D := D) fun j u m => by
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
  exact polynomial_rings_prop_lem_12 (D := D) (k := 3 * k + j) (by rw [show 3 * k + j + 3 = k + 1 + (k + 1 + (k + 1 + j)) by ring]; exact matrix_linear_eq_zero_lem_640 h (matrix_linear_eq_zero_lem_640 h (matrix_linear_eq_zero_lem_640 h m)))
theorem matrix_linear_eq_zero_lem_350 (h : x ∈ G D R 2) (h' : z ∈ G D R 2) : ad D.L R x * ad D.L R z = 0 := matrix_linear_eq_lem_4700 (D := D) fun j u m => by
  rw [← mulVec_mulVec, zero_mulVec]
  exact polynomial_rings_prop_lem_12 (D := D) (k := j + 1) (by rw [show j + 1 + 3 = 2 + (2 + j) by ring]; exact matrix_linear_eq_zero_lem_640 h (matrix_linear_eq_zero_lem_640 h' m))
theorem matrix_linear_mem_lem_996 (h : x ∈ G D R 0) (h' : z ∈ G D R k) : ad D.L R x *ᵥ z ∈ G D R k := by simpa using matrix_linear_eq_zero_lem_640 h h'
theorem matrix_linear_eq_zero_lem_256 (h : x ∈ G D R 1) (h' : z ∈ G D R 1) : ad D.L R x *ᵥ z ∈ G D R 2 := matrix_linear_eq_zero_lem_640 (j := 1) (k := 1) h h'
theorem matrix_linear_eq_zero_lem_1208 (h : x ∈ G D R (k + 1)) : matrix_linear_mem_lem_2370 D.L R *ᵥ x = 0 := by
  have := congrArg (· *ᵥ x) (core_arithmetic_exists_lem_766 (D := D) (R := R))
  simp only [← mulVec_mulVec, submodule_iff_lem_66.1 h, mulVec_smul, zero_mulVec, smul_eq_zero] at this
  exact this.resolve_left (Nat.cast_ne_zero.2 k.succ_ne_zero)
end
theorem matrix_linear_eq_of_matrix_lem_516 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x : IsPolynomialRingsEqPred490 n ℝ) : matrixMatrixDef_14 A *ᵥ mvpoly_poly_eq_lem_10 x = mvpoly_poly_eq_lem_10 (A *ᵥ x) := (matrix_linear_eq_of_matrix_lem_1158 A x).symm
theorem matrix_linear_eq_lem_11946 (x : IsPolynomialRingsEqPred490 n ℝ) : matrixMatrixDef_14 (ad D.L ℝ x) = ad D.L ℂ (mvpoly_poly_eq_lem_10 x) := (matrix_eq_lem_400 x).symm
theorem matrix_linear_eq_lem_12302 (x u : IsPolynomialRingsEqPred490 n ℝ) : ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ mvpoly_poly_eq_lem_10 u = mvpoly_poly_eq_lem_10 (ad D.L ℝ x *ᵥ u) := by rw [← matrix_linear_eq_lem_11946, matrix_linear_eq_of_matrix_lem_516]
theorem matrix_linear_eq_lem_12992 : mvpoly_poly_eq_lem_10 (matrix_det_eq_lem_2 ℝ D.w) = matrix_det_eq_lem_2 ℂ D.w := matrix_eq_lem_1664 ofRealHom _
theorem matrix_eq_lem_608 : matrixMatrixDef_14 (1 : CoreArithmeticNs1920 n ℝ) = 1 := Matrix.map_one _ ofReal_zero ofReal_one
theorem matrix_linear_mem_of_matrix_lem_36 {m : ℕ} (f : ℂ →ₗ[ℝ] ℝ) (A : Matrix (Fin m) (Fin n) ℝ) (x : IsPolynomialRingsEqPred490 n ℂ) : f ∘ (matrixMatrixDef_14 A *ᵥ x) = A *ᵥ (f ∘ x) :=
  funext fun i => by simp [matrixMatrixDef_14, mulVec, dotProduct, ← real_smul]
theorem matrix_linear_mem_lem_2412 (f : ℂ →ₗ[ℝ] ℝ) (h : s ∈ G D ℂ k) : f ∘ s ∈ G D ℝ k := by
  rw [submodule_iff_lem_66, ← matrix_linear_mem_of_matrix_lem_36, show matrixMatrixDef_14 (W D ℝ) = W D ℂ from matrix_eq_lem_550 ofRealHom, submodule_iff_lem_66.1 h]
  exact funext fun i => by simpa using f.map_smul (k : ℝ) (s i)
theorem matrix_linear_iff_lem_1276 (x : IsPolynomialRingsEqPred490 n ℂ) : x = mvpoly_poly_eq_lem_10 (reLm ∘ x) + I • mvpoly_poly_eq_lem_10 (imLm ∘ x) := funext fun i => by simp [mvpoly_poly_eq_lem_10, mul_comm I]
theorem matrix_linear_iff_lem_548 : MatrixLinearNs2814 D.L a ↔ MatrixLinearNs2814 D.L (matrixMatrixDef_14 a) := ⟨fun h x => by
    have : ∀ u, matrixMatrixDef_14 a * ad D.L ℂ (mvpoly_poly_eq_lem_10 u) = ad D.L ℂ (matrixMatrixDef_14 a *ᵥ mvpoly_poly_eq_lem_10 u) * matrixMatrixDef_14 a := fun u => by rw [matrix_linear_eq_of_matrix_lem_516, ← matrix_linear_eq_lem_11946, ← matrix_linear_eq_lem_11946, ← matrix_eq_lem_692, h, matrix_eq_lem_692]
    rw [matrix_linear_iff_lem_1276 x, mulVec_add, mulVec_smul, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_zero_lem_1314, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, this, this],
  fun h x => matrix_lt_lem_48 (by rw [matrix_eq_lem_692, matrix_eq_lem_692, matrix_linear_eq_lem_11946, matrix_linear_eq_lem_11946, h, matrix_linear_eq_of_matrix_lem_516])⟩
theorem complex_analytic_mem_lem_166 (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (h : s ∈ G D ℂ 2) : matrixMatrixDef_14 a *ᵥ s = s := by
  rw [matrix_linear_iff_lem_1276 s, mulVec_add, mulVec_smul, matrix_linear_eq_of_matrix_lem_516, matrix_linear_eq_of_matrix_lem_516, f _ (matrix_linear_mem_lem_2412 _ h), f _ (matrix_linear_mem_lem_2412 _ h)]
def coreArithmeticDef_1504 (D : SchemesCurvesNs262 n) (v : IsPolynomialRingsEqPred490 n ℝ) : CoreArithmeticNs1920 n ℝ := 1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2
theorem matrix_eq_zero_lem_270 (v : IsPolynomialRingsEqPred490 n ℝ) : matrixMatrixDef_14 (coreArithmeticDef_1504 D v) = e2 D (mvpoly_poly_eq_lem_10 v) := by
  change ofRealHom.mapMatrix _ = _
  rw [coreArithmeticDef_1504, map_add, map_add, map_one, matrix_eq_lem_2142, map_pow, e2, matrix_eq_lem_400]; rfl
theorem matrix_linear_eq_lem_6778 (h : ad D.L ℂ s ^ 3 = 0) : MatrixLinearNs2814 D.L (e2 D s) ∧ e2 D s * e2 D (-s) = 1 := ⟨core_arithmetic_eq_lem_6198 h, by rw [e2, e2, matrix_linear_eq_lem_11984]; exact core_arithmetic_eq_lem_2490 h⟩
theorem matrix_linear_eq_zero_lem_1172 (v : IsPolynomialRingsEqPred490 n ℝ) : mvpoly_poly_eq_lem_10 (-v) = -mvpoly_poly_eq_lem_10 v := map_neg (matrixLinearDef_406 n) v
theorem matrix_linear_eq_zero_lem_54 : mvpoly_poly_eq_lem_10 (0 : IsPolynomialRingsEqPred490 n ℝ) = 0 := map_zero (matrixLinearDef_406 n)
theorem matrix_linear_mem_lem_1970 (h : v ∈ G D ℝ (k + 1)) : MatrixLinearNs2814 D.L (coreArithmeticDef_1504 D v) ∧ coreArithmeticDef_1504 D v * coreArithmeticDef_1504 D (-v) = 1 ∧ ∀ s ∈ G D ℝ 2, coreArithmeticDef_1504 D v *ᵥ s = s :=
  ⟨matrix_linear_iff_lem_548.2 (matrix_eq_zero_lem_270 (D := D) v ▸ (matrix_linear_eq_lem_6778 (matrix_linear_eq_zero_lem_726 (PolynomialRingsNs96 h))).1), matrix_lt_lem_48 (by rw [matrix_eq_lem_692, matrix_eq_zero_lem_270, matrix_eq_zero_lem_270, matrix_linear_eq_zero_lem_1172, (matrix_linear_eq_lem_6778 (matrix_linear_eq_zero_lem_726 (PolynomialRingsNs96 h))).2, matrix_eq_lem_608]),
    fun s m => by simp [coreArithmeticDef_1504, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, polynomial_rings_prop_lem_12 (show _ ∈ G D ℝ (k + 3) from matrix_linear_eq_zero_lem_640 (k := 2) h m)]⟩
theorem matrix_linear_eq_lem_12188 (h : s ∈ G D ℂ 2) : e2 D s = 1 + ad D.L ℂ s := by rw [e2, pow_two, matrix_linear_eq_zero_lem_350 h h, smul_zero, add_zero]
def m₀ (D : SchemesCurvesNs262 n) (y : IsPolynomialRingsEqPred490 n ℝ) : IsPolynomialRingsEqPred490 n ℂ := -I • mvpoly_poly_eq_lem_10 y - (2 : ℂ)⁻¹ • matrix_det_eq_lem_2 ℂ D.w
theorem matrix_linear_mem_lem_868 (y v : IsPolynomialRingsEqPred490 n ℝ) (s : IsPolynomialRingsEqPred490 n ℂ) : mvpolyPolyMvpolyDef_246 D y v s = (1 + ad D.L ℂ s) *ᵥ e2 D (mvpoly_poly_eq_lem_10 v) *ᵥ m₀ D y := by
  rw [mulVec_mulVec, ← matrix_eq_zero_lem_270]
  exact congrArg (((1 + ad D.L ℂ s) * matrixMatrixDef_14 (coreArithmeticDef_1504 D v)) *ᵥ ·) (funext fun i => by simp [m₀, mvpoly_poly_eq_lem_10, matrix_det_eq_lem_2, div_eq_inv_mul])
theorem matrix_linear_eq_lem_13404 (h : ConvexMeasureNs26 D y) (core_arithmetic_eq_lem_15176 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : mvpolyPolyMvpolyDef_246 D y v s = m₀ D y + (I • ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ mvpoly_poly_eq_lem_10 v + (2 : ℂ)⁻¹ • mvpoly_poly_eq_lem_10 v) +
    ((I / 2) • ad D.L ℂ (mvpoly_poly_eq_lem_10 v) *ᵥ ad D.L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ mvpoly_poly_eq_lem_10 v + s) := by
  obtain ⟨a, b, c⟩ := matrix_linear_eq_lem_2600 h core_arithmetic_eq_lem_15176 hs
  rw [m₀, ← a, ← b, ← c, matrix_linear_exists_lem_22]
theorem matrix_linear_mem_lem_238 (h : ConvexMeasureNs26 D y) (hs : s ∈ G D ℂ 2) : mvpolyPolyMvpolyDef_246 D y 0 s = m₀ D y + s := by simp [matrix_linear_eq_lem_13404 h (zero_mem _) hs, matrix_linear_eq_zero_lem_54]
theorem matrix_linear_mem_lem_1754 (hs : s ∈ G D ℂ 2) (hs' : s' ∈ G D ℂ 2) : (1 + ad D.L ℂ s') *ᵥ mvpolyPolyMvpolyDef_246 D y v s = mvpolyPolyMvpolyDef_246 D y v (s' + s) := by
  rw [matrix_linear_mem_lem_868, matrix_linear_mem_lem_868, mulVec_mulVec, add_mul, mul_add, mul_add, matrix_linear_eq_zero_lem_350 hs' hs, matrix_linear_eq_lem_7480]
  congr 1; noncomm_ring
theorem matrix_linear_eq_lem_13566 (h : ConvexMeasureNs26 D y) (core_arithmetic_eq_lem_15176 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) (hv' : v' ∈ G D ℝ 1) :
    e2 D (mvpoly_poly_eq_lem_10 v') *ᵥ mvpolyPolyMvpolyDef_246 D y v s = mvpolyPolyMvpolyDef_246 D y (v' + v) (s + (2 : ℂ)⁻¹ • ad D.L ℂ (mvpoly_poly_eq_lem_10 v') *ᵥ mvpoly_poly_eq_lem_10 v) := by
  have a := PolynomialRingsNs96 (k := 0) h.1
  have b := PolynomialRingsNs96 core_arithmetic_eq_lem_15176
  have c := PolynomialRingsNs96 hv'
  have j := (matrix_linear_eq_lem_128 _ _ _).symm.trans (matrix_linear_eq_lem_6646 (normSumDef_16 h) (mvpoly_poly_eq_lem_10 y) (matrix_linear_eq_zero_lem_256 c b))
  rw [matrix_linear_eq_zero_lem_1714 h, matrix_eq_lem_1910 (_ *ᵥ _)] at j
  rw [matrix_linear_eq_lem_13404 h core_arithmetic_eq_lem_15176 hs, matrix_linear_eq_lem_13404 h (add_mem hv' core_arithmetic_eq_lem_15176) (add_mem hs (Submodule.smul_mem _ _ (matrix_linear_eq_zero_lem_256 c b))), show mvpoly_poly_eq_lem_10 (v' + v) = mvpoly_poly_eq_lem_10 v' + mvpoly_poly_eq_lem_10 v from
    map_add (matrixLinearDef_406 n) _ _]
  simp only [e2, m₀, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add, mulVec_sub, mulVec_smul, mulVec_neg, matrix_linear_mem_lem_626 c,
    matrix_eq_lem_1910 (mvpoly_poly_eq_lem_10 v') (mvpoly_poly_eq_lem_10 y), matrix_linear_eq_zero_lem_986, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1566 c hs, matrix_linear_eq_zero_lem_1566 c (matrix_linear_eq_zero_lem_256 b (matrix_linear_mem_lem_996 a b)), matrix_linear_eq_zero_lem_1566 c (matrix_linear_eq_zero_lem_256 c (matrix_linear_mem_lem_996 a b)), matrix_linear_eq_zero_lem_1566 c (matrix_linear_eq_zero_lem_256 c b), mulVec_zero]
  linear_combination (norm := module) (I / 2) • j
theorem matrix_linear_eq_lem_9510 (ha : MatrixLinearNs2814 D.L a) (w : a *ᵥ matrix_det_eq_lem_2 ℝ D.w = matrix_det_eq_lem_2 ℝ D.w) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (hs : s ∈ G D ℂ 2) :
    matrixMatrixDef_14 a *ᵥ mvpolyPolyMvpolyDef_246 D y v s = mvpolyPolyMvpolyDef_246 D (a *ᵥ y) (a *ᵥ v) s := by
  simp only [matrix_linear_mem_lem_868, e2, m₀, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_add (matrixMatrixDef_14 a), mulVec_sub (matrixMatrixDef_14 a),
    mulVec_smul (matrixMatrixDef_14 a), (matrix_linear_iff_lem_548.1 ha).matrix_linear_le_of_matrix_lem_2, ← matrix_linear_eq_lem_12992, matrix_linear_eq_of_matrix_lem_516, w, complex_analytic_mem_lem_166 f hs]
theorem matrix_linear_prop_lem_1686 (ha : MatrixLinearNs2814 D.L a) (w : a *ᵥ matrix_det_eq_lem_2 ℝ D.w = matrix_det_eq_lem_2 ℝ D.w) (m : v ∈ G D ℝ k) : a *ᵥ v ∈ G D ℝ k := by
  rw [submodule_iff_lem_66, ← mulVec_smul, ← submodule_iff_lem_66.1 m, W, ha.matrix_linear_le_of_matrix_lem_2, w]
theorem matrix_linear_prop_lem_2560 (ha : MatrixLinearNs2814 D.L a) (e : a * a' = 1) (f : ∀ s ∈ G D ℝ 2, a *ᵥ s = s) (m : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, matrixMatrixDef_14 a *ᵥ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀)
    (m' : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, matrixMatrixDef_14 a' *ᵥ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : IsMatrixLinearEqPred634 D μ₀ a :=
  ⟨(isUnit_det_of_right_inverse e).ne_zero, ha, f, (image_subset_iff.2 m).antisymm fun μ q =>
    ⟨_, m' μ q, show matrixMatrixDef_14 a *ᵥ _ = μ by rw [mulVec_mulVec, ← matrix_eq_lem_692, e, matrix_eq_lem_608, one_mulVec]⟩⟩
theorem matrix_linear_mem_lem_2376 (h : IsMatrixLinearEqPred634 D μ₀ a) (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : matrixMatrixDef_14 a *ᵥ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ := h.2.2.2.le ⟨μ, m, rfl⟩
theorem matrix_linear_eq_lem_110 (h : IsMatrixLinearEqPred634 D μ₀ a) : IsMatrixLinearEqPred634 D μ₀ a⁻¹ := by
  have e := nonsing_inv_mul a h.1.isUnit
  refine matrix_linear_prop_lem_2560 (MatrixLinearNs2814.core_arithmetic_eq_lem_90 h.2.1 (mul_eq_one_comm.1 e)) e (fun s m => ?_) (fun μ q => ?_) fun _ => matrix_linear_mem_lem_2376 h
  · conv_lhs => rw [← h.2.2.1 s m, mulVec_mulVec, e, one_mulVec]
  · obtain ⟨ν, q, rfl⟩ := h.2.2.2.ge q
    change matrixMatrixDef_14 _ *ᵥ matrixMatrixDef_14 a *ᵥ ν ∈ _
    rwa [mulVec_mulVec, ← matrix_eq_lem_692, e, matrix_eq_lem_608, one_mulVec]
theorem matrix_linear_eq_lem_2506 (h : IsMatrixLinearEqPred634 D μ₀ a) (h' : IsMatrixLinearEqPred634 D μ₀ b) : IsMatrixLinearEqPred634 D μ₀ (a * b) :=
  matrix_linear_prop_lem_2560 (a' := b⁻¹ * a⁻¹) (MatrixLinearNs2814.mul h.2.1 h'.2.1) (by rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ h'.1.isUnit, mul_nonsing_inv _ h.1.isUnit])
    (fun s m => by rw [← mulVec_mulVec, h'.2.2.1 s m, h.2.2.1 s m]) (fun μ q => by rw [matrix_eq_lem_692, ← mulVec_mulVec]; exact matrix_linear_mem_lem_2376 h (matrix_linear_mem_lem_2376 h' q))
    fun μ q => by rw [matrix_eq_lem_692, ← mulVec_mulVec]; exact matrix_linear_mem_lem_2376 (matrix_linear_eq_lem_110 h') (matrix_linear_mem_lem_2376 (matrix_linear_eq_lem_110 h) q)
theorem matrix_linear_eq_zero_lem_90 : IsMatrixLinearEqPred634 D μ₀ 1 :=
  matrix_linear_prop_lem_2560 (fun _ => by simp) (mul_one 1) (fun _ _ => one_mulVec _) (by simp [matrix_eq_lem_608]) (by simp [matrix_eq_lem_608])
theorem matrix_linear_mem_lem_864 (w : CombinatoricsGraphNs300 D) (IsPolynomialRingsExistsPred146 : Y ∈ G D ℝ 0) (MatrixLinearNs1718 : absDef_436 D ℝ Y = 0) :
    exp (ad D.L ℝ Y) *ᵥ matrix_det_eq_lem_2 ℝ D.w = matrix_det_eq_lem_2 ℝ D.w ∧ ∀ s ∈ G D ℝ 2, exp (ad D.L ℝ Y) *ᵥ s = s :=
  ⟨matrix_linear_eq_lem_9058 (by rw [matrix_linear_mem_lem_626 IsPolynomialRingsExistsPred146]; simp), fun s m => matrix_linear_eq_lem_9058 (by rw [matrix_linear_eq_lem_6646 w _ m, MatrixLinearNs1718]; simp)⟩
theorem matrix_linear_mem_lem_384 (IsPolynomialRingsExistsPred146 : Y ∈ G D ℝ 0) (MatrixLinearNs1718 : absDef_436 D ℝ Y = 0) (m : y ∈ LinearRecurrenceNatNs8 D y₀) : exp (ad D.L ℝ Y) *ᵥ y ∈ LinearRecurrenceNatNs8 D y₀ := by
  rw [LinearRecurrenceNatNs8, connectedComponentIn_eq m]
  refine (isPreconnected_range ((core_arithmetic_eq_of_cont_lem_30 (ad D.L ℝ Y)).matrix_mulVec (continuous_const (y := y)))).subset_connectedComponentIn
    ⟨0, by simp⟩ (range_subset_iff.2 fun t => ?_) ⟨1, by simp⟩
  have := matrix_linear_mem_lem_864 (normSumDef_16 (LinearRecurrenceNatNs8.convex_measure_le_lem_18 m)) ((G D ℝ 0).smul_mem t IsPolynomialRingsExistsPred146) (by rw [absDef_436, smul_dotProduct, ← absDef_436, MatrixLinearNs1718, smul_zero])
  exact matrix_linear_eq_zero_lem_1314 (L := D.L) t Y ▸ (polynomial_rings_eq_lem_5700 (core_arithmetic_mem_lem_320 _) (core_arithmetic_eq_lem_19690 _) this.1 this.2 (LinearRecurrenceNatNs8.convex_measure_le_lem_18 m)).1
theorem matrix_linear_exists_lem_1074 (h : ConvexMeasureNs26 D y₀) (m : y ∈ LinearRecurrenceNatNs8 D y₀) : ∃ Y ∈ G D ℝ 0, absDef_436 D ℝ Y = 0 ∧ y = exp (ad D.L ℝ Y) *ᵥ y₀ := by
  obtain ⟨k, L', α, β, A⟩ := matrix_linear_eventually_lem_2 D
  obtain ⟨Z, -, -, e⟩ := (matrix_linear_eq_lem_10916 k L' _ (A.matrix_linear_nonempty_lem_12 h)).2.2.2.2.2.1 _ (A.combinatorics_graph_exists_lem_4 h m)
  obtain ⟨Y, IsPolynomialRingsExistsPred146, MatrixLinearNs1718, rfl⟩ : ∃ Y ∈ G D ℝ 0, absDef_436 D ℝ Y = 0 ∧ mvpolyPolyMvpolyDef_106 ℝ α *ᵥ Y = Z := ⟨_, sub_mem (A.matrix_linear_iff_lem_572 Z) ((G D ℝ 0).smul_mem _ polynomial_rings_lt_lem_158),
    by rw [inj_card_abs_le_lem, core_arithmetic_eq_of_tendsto_lem (normSumDef_16 h), mul_zero], by rw [mulVec_sub, mulVec_smul, A.matrix_linear_iff_lem_906, A.matrix_linear_mem_lem_1938, smul_zero, sub_zero]⟩
  exact ⟨Y, IsPolynomialRingsExistsPred146, MatrixLinearNs1718, (A.convex_measure_eq_of_bij_lem h).injOn m (matrix_linear_mem_lem_384 IsPolynomialRingsExistsPred146 MatrixLinearNs1718 (mem_connectedComponentIn h))
    (e.trans (by rw [mulVec_mulVec, mulVec_mulVec, LT.A.artin_galois_eq_of_matrix_lem_90 (A.mvpolyPolySuppDef_24 Y)]))⟩
section
variable (h : ConvexMeasureNs26 D y₀) (core_arithmetic_eq_lem_15176 : v₀ ∈ G D ℝ 1) (hs : s₀ ∈ G D ℂ 2)
include h core_arithmetic_eq_lem_15176 hs
theorem matrix_linear_mem_lem_1716 (m : s ∈ G D ℂ 2) (q : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D (mvpolyPolyMvpolyDef_246 D y₀ v₀ s₀)) : (1 + ad D.L ℂ s) *ᵥ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D (mvpolyPolyMvpolyDef_246 D y₀ v₀ s₀) := by
  obtain ⟨y, a, v, b, s', c, rfl⟩ := (matrix_linear_iff_lem_266 h core_arithmetic_eq_lem_15176 hs).1 q
  exact (matrix_linear_iff_lem_266 h core_arithmetic_eq_lem_15176 hs).2 ⟨y, a, v, b, _, add_mem m c, matrix_linear_mem_lem_1754 c m⟩
theorem matrix_linear_mem_lem_2808 (m : v ∈ G D ℝ 1) : IsMatrixLinearEqPred634 D (mvpolyPolyMvpolyDef_246 D y₀ v₀ s₀) (coreArithmeticDef_1504 D v) := by
  have : ∀ v ∈ G D ℝ 1, ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D (mvpolyPolyMvpolyDef_246 D y₀ v₀ s₀), matrixMatrixDef_14 (coreArithmeticDef_1504 D v) *ᵥ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D (mvpolyPolyMvpolyDef_246 D y₀ v₀ s₀) := fun v m μ q => by
    obtain ⟨y, a, u, b, s, c, rfl⟩ := (matrix_linear_iff_lem_266 h core_arithmetic_eq_lem_15176 hs).1 q
    exact (matrix_linear_iff_lem_266 h core_arithmetic_eq_lem_15176 hs).2 ⟨y, a, _, add_mem m b, _, add_mem c (Submodule.smul_mem _ _ (matrix_linear_eq_zero_lem_256 (PolynomialRingsNs96 m) (PolynomialRingsNs96 b))),
      by rw [matrix_eq_zero_lem_270, matrix_linear_eq_lem_13566 (LinearRecurrenceNatNs8.convex_measure_le_lem_18 a) b c m]⟩
  exact matrix_linear_prop_lem_2560 (matrix_linear_mem_lem_1970 m).1 (matrix_linear_mem_lem_1970 m).2.1 (matrix_linear_mem_lem_1970 m).2.2 (this _ m) (this _ (neg_mem m))
theorem matrix_linear_eq_zero_lem_306 (m : t ∈ G D ℝ 2) : IsMatrixLinearEqPred634 D (mvpolyPolyMvpolyDef_246 D y₀ v₀ s₀) (coreArithmeticDef_1504 D t) :=
  matrix_linear_prop_lem_2560 (matrix_linear_mem_lem_1970 m).1 (matrix_linear_mem_lem_1970 m).2.1 (matrix_linear_mem_lem_1970 m).2.2 (fun _ q => by rw [matrix_eq_zero_lem_270, matrix_linear_eq_lem_12188 (PolynomialRingsNs96 m)]; exact matrix_linear_mem_lem_1716 h core_arithmetic_eq_lem_15176 hs (PolynomialRingsNs96 m) q)
    fun _ q => by rw [matrix_eq_zero_lem_270, matrix_linear_eq_lem_12188 (PolynomialRingsNs96 (neg_mem m))]; exact matrix_linear_mem_lem_1716 h core_arithmetic_eq_lem_15176 hs (PolynomialRingsNs96 (neg_mem m)) q
theorem matrix_linear_eq_zero_lem_720 (IsPolynomialRingsExistsPred146 : Y ∈ G D ℝ 0) (MatrixLinearNs1718 : absDef_436 D ℝ Y = 0) : IsMatrixLinearEqPred634 D (mvpolyPolyMvpolyDef_246 D y₀ v₀ s₀) (exp (ad D.L ℝ Y)) := by
  have : ∀ Y ∈ G D ℝ 0, absDef_436 D ℝ Y = 0 → ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D (mvpolyPolyMvpolyDef_246 D y₀ v₀ s₀), matrixMatrixDef_14 (exp (ad D.L ℝ Y)) *ᵥ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D (mvpolyPolyMvpolyDef_246 D y₀ v₀ s₀) :=
    fun Y IsPolynomialRingsExistsPred146 MatrixLinearNs1718 μ q => by
      obtain ⟨y, a, u, b, s, c, rfl⟩ := (matrix_linear_iff_lem_266 h core_arithmetic_eq_lem_15176 hs).1 q
      have := matrix_linear_mem_lem_864 (normSumDef_16 h) IsPolynomialRingsExistsPred146 MatrixLinearNs1718
      exact (matrix_linear_iff_lem_266 h core_arithmetic_eq_lem_15176 hs).2 ⟨_, matrix_linear_mem_lem_384 IsPolynomialRingsExistsPred146 MatrixLinearNs1718 a, _, matrix_linear_prop_lem_1686 (core_arithmetic_mem_lem_320 _) this.1 b, s, c, matrix_linear_eq_lem_9510 (core_arithmetic_mem_lem_320 _) this.1 this.2 c⟩
  exact matrix_linear_prop_lem_2560 (core_arithmetic_mem_lem_320 _) (core_arithmetic_eq_lem_19690 _) (matrix_linear_mem_lem_864 (normSumDef_16 h) IsPolynomialRingsExistsPred146 MatrixLinearNs1718).2 (this Y IsPolynomialRingsExistsPred146 MatrixLinearNs1718)
    (matrix_linear_eq_lem_11984 (L := D.L) Y ▸ this _ (neg_mem IsPolynomialRingsExistsPred146) (by rw [absDef_436, neg_dotProduct, ← absDef_436, MatrixLinearNs1718, neg_zero]))
end
theorem exp_norm_le_lem_88 (h : ConvexMeasureNs26 D y) (core_arithmetic_eq_lem_15176 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : matrixMatrixDef_14 (coreArithmeticDef_1504 D v) *ᵥ mvpolyPolyMvpolyDef_246 D y 0 s = mvpolyPolyMvpolyDef_246 D y v s := by
  rw [matrix_eq_zero_lem_270, matrix_linear_eq_lem_13566 h (zero_mem _) hs core_arithmetic_eq_lem_15176]; simp [matrix_linear_eq_zero_lem_54]
theorem artin_galois_le_lem_1608 (h : ConvexMeasureNs26 D y) (core_arithmetic_eq_lem_15176 : v ∈ G D ℝ 1) (hs : s ∈ G D ℂ 2) : matrixMatrixDef_14 (coreArithmeticDef_1504 D (-v)) *ᵥ mvpolyPolyMvpolyDef_246 D y v s = mvpolyPolyMvpolyDef_246 D y 0 s := by
  rw [← exp_norm_le_lem_88 h core_arithmetic_eq_lem_15176 hs, mulVec_mulVec, ← matrix_eq_lem_692, mul_eq_one_comm.1 (matrix_linear_mem_lem_1970 core_arithmetic_eq_lem_15176).2.1, matrix_eq_lem_608, one_mulVec]
theorem matrix_linear_exists_lem_402 (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) (q : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) :
    ∃ a s, IsMatrixLinearEqPred634 D μ₀ a ∧ s ∈ G D ℂ 2 ∧ μ = (matrixMatrixDef_14 a * (1 + ad D.L ℂ s)) *ᵥ μ₀ := by
  obtain ⟨y₀, v₀, s₀, h, core_arithmetic_eq_lem_15176, hs, rfl⟩ := h₀
  obtain ⟨y, a, v, b, s, c, rfl⟩ := (matrix_linear_iff_lem_266 h core_arithmetic_eq_lem_15176 hs).1 q
  obtain ⟨Y, IsPolynomialRingsExistsPred146, MatrixLinearNs1718, rfl⟩ := matrix_linear_exists_lem_1074 h a
  have m : s - s₀ ∈ G D ℂ 2 := sub_mem c hs
  have := matrix_linear_mem_lem_864 (normSumDef_16 h) IsPolynomialRingsExistsPred146 MatrixLinearNs1718
  refine ⟨_, s - s₀, matrix_linear_eq_lem_2506 (matrix_linear_mem_lem_2808 h core_arithmetic_eq_lem_15176 hs b) (matrix_linear_eq_lem_2506 (matrix_linear_eq_zero_lem_720 h core_arithmetic_eq_lem_15176 hs IsPolynomialRingsExistsPred146 MatrixLinearNs1718) (matrix_linear_mem_lem_2808 h core_arithmetic_eq_lem_15176 hs (neg_mem (s := G D ℝ 1) core_arithmetic_eq_lem_15176))), m, ?_⟩
  change _ = _ *ᵥ mvpolyPolyMvpolyDef_246 D y₀ v₀ s₀
  rw [← mulVec_mulVec, matrix_linear_mem_lem_1754 hs m, sub_add_cancel, matrix_eq_lem_692, matrix_eq_lem_692, ← mulVec_mulVec, ← mulVec_mulVec, artin_galois_le_lem_1608 h core_arithmetic_eq_lem_15176 c,
    matrix_linear_eq_lem_9510 (core_arithmetic_mem_lem_320 _) this.1 this.2 c, mulVec_zero, exp_norm_le_lem_88 (LinearRecurrenceNatNs8.convex_measure_le_lem_18 a) b c]
end MixedShimura.S
