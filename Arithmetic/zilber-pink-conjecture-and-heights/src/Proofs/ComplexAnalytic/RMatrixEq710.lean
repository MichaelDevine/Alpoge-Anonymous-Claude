import Proofs.CombinatoricsGraph.TNormLe1096
import Proofs.CoreArithmetic.ACoreArithmeticMemPart2
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearProducts
import Proofs.MatrixLinear.AbelianHeightsNs16LogSuppCoeff
import Proofs.MatrixLinear.LMatrixLinearEqPart2
import Proofs.CoreArithmetic.LCoreArithmeticEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.R
open Matrix Complex PureShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 matrixDef_106 toR combinatoricsGraphDef_32 matrixMatrixDef_80 PolynomialRingsNs660 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568)
open MatrixLinearNs2372.CoreArithmeticNs4000 (matrixMatrixDef_14)
open W (CombinatoricsGraphNs186 CoreArithmeticNs86 SchemesCurvesNs450 artin_galois_iff_lem_86 coreArithmeticDef_224 MatrixLinearReductionNs IsPolynomialRingsNeZeroPred IsMatrixMatrixExistsPred24)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2)
open Filter Topology
section
variable {g : ℕ} {τ σ : ArtinGaloisNs1088 g}
theorem wt {A : Type} [Ring A] [Algebra ℂ A] {J N : A} {s : ℂ} (j : J * J = -1) (s0 : s ≠ 0)
    (h : J * N - N * J = (2 : ℂ) • s • N) : J * N = s • N ∧ N * N = 0 := by
  have a : N * J = -(J * N) := eq_neg_of_add_eq_zero_right ((smul_eq_zero.1 (show (2 * s) • (J * N + N * J) = 0 by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) j * N - N * j - J * h - h * J)).resolve_left (mul_ne_zero two_ne_zero s0))
  have c : J * N = s • N := smul_right_injective A (two_ne_zero (α := ℂ)) (show (2 : ℂ) • (J * N) = (2 : ℂ) • s • N by
    rw [← h, a, two_smul, sub_neg_eq_add])
  have d := mul_assoc N J N
  rw [a, c, neg_mul, smul_mul_assoc, mul_smul_comm, neg_eq_iff_add_eq_zero, ← add_smul] at d
  exact ⟨c, (smul_eq_zero.1 d).resolve_left (by rwa [add_self_eq_zero])⟩
theorem matrix_eq_lem_710 : matrixMatrixDef_14 (J (Fin g) ℝ) = J (Fin g) ℂ := Matrix.map_J _ ofRealHom
theorem absDef_130 (h : τ.IsSymm) : (matrixDef_106 τ)ᴴ * J (Fin g) ℂ = matrixDef_792 (IsPolynomialRingsExistsPred102 τ) ∧ (matrixDef_106 τ)ᵀ * J (Fin g) ℂ = matrixDef_792 τ := by
  have : τᴴ = IsPolynomialRingsExistsPred102 τ := by rw [conjTranspose, h.eq]; rfl
  rw [matrixDef_106, conjTranspose_fromRows_eq_fromCols_conjTranspose, transpose_fromRows, J, fromCols_mul_fromBlocks,
    fromCols_mul_fromBlocks, this, h.eq]
  simp [matrixDef_792]
theorem det_iff_lem_18 (σ τ : ArtinGaloisNs1088 g) : matrixDef_792 σ * matrixDef_106 τ = τ - σ := by rw [matrixDef_792, matrixDef_106, fromCols_mul_fromRows]; simp [sub_eq_add_neg]
theorem norm_le_of_matrix_abs_lem_2 (h : τ ∈ absDef_314 g) : matrixMatrixDef_14 (artinGaloisDef_132 τ) * matrixMatrixDef_14 (artinGaloisDef_132 τ) = -1 ∧ matrixMatrixDef_14 (artinGaloisDef_132 τ) * matrixDef_106 τ = I • matrixDef_106 τ ∧ matrixDef_792 τ * matrixMatrixDef_14 (artinGaloisDef_132 τ) = -I • matrixDef_792 τ ∧
    matrixDef_792 (IsPolynomialRingsExistsPred102 τ) * matrixMatrixDef_14 (artinGaloisDef_132 τ) = I • matrixDef_792 (IsPolynomialRingsExistsPred102 τ) := by
  obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, -, -, prop_fld_68⟩ := (matrix_linear_eq_lem_7998 g).1 τ h
  have e : matrixMatrixDef_14 (artinGaloisDef_132 τ) * matrixDef_106 τ = I • matrixDef_106 τ := (prop_fld_68 _).2 rfl
  have k : J (Fin g) ℂ * matrixMatrixDef_14 (artinGaloisDef_132 τ) = -((matrixMatrixDef_14 (artinGaloisDef_132 τ))ᵀ * J (Fin g) ℂ) := by
    rw [← matrix_eq_lem_710, ← MatrixLinearNs2372.CoreArithmeticNs4000.matrix_eq_lem_2690, ← map_mul, ← map_mul, ← map_neg, eq_neg_of_add_eq_zero_right core_arithmetic_eq_lem_9840]
  refine ⟨by rw [← map_mul, mvpolyPolyDef_950, map_neg, map_one], e, ?_, ?_⟩
  · rw [← (absDef_130 h.1).2, Matrix.mul_assoc, k, Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, e, transpose_smul,
      Matrix.smul_mul, neg_smul]
  · rw [← (absDef_130 h.1).1, Matrix.mul_assoc, k, Matrix.mul_neg, ← Matrix.mul_assoc,
      show (matrixMatrixDef_14 (artinGaloisDef_132 τ))ᵀ = (matrixMatrixDef_14 (artinGaloisDef_132 τ))ᴴ from Matrix.ext fun i j => (conj_ofReal _).symm, ← conjTranspose_mul, e,
      conjTranspose_smul, Matrix.smul_mul, ← neg_smul]
    simp
theorem matrix_linear_eq_zero_of_det_lem {κ : Type} {Y : Matrix κ (artinGaloisDef_1040 g) ℂ} {J N : AbelianHeightsNs14 g ℂ} {s : ℂ} (s0 : s ≠ 0) (a : Y * J = -s • Y) (b : J * N = s • N) :
    Y * N = 0 := by
  have := Matrix.mul_assoc Y J N
  rw [a, b, Matrix.smul_mul, Matrix.mul_smul, neg_smul, neg_eq_iff_add_eq_zero, ← add_smul] at this
  exact (smul_eq_zero.1 this).resolve_left (by rwa [add_self_eq_zero])
theorem matrix_eq_zero_lem_226 {κ : Type} {Y : Matrix (artinGaloisDef_1040 g) κ ℂ} (h : matrixDef_792 τ * Y = 0) : Y = matrixDef_106 τ * Y.toRows₂ := by
  rw [← fromRows_toRows Y, matrixDef_792, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at h
  rw [matrixDef_106, fromRows_mul, Matrix.one_mul, ← h, fromRows_toRows]
theorem matrix_iff_lem_44 {κ : Type} {Y : Matrix κ (artinGaloisDef_1040 g) ℂ} (h : Y * matrixDef_106 τ = 0) : Y = Y.toCols₁ * matrixDef_792 τ := by
  rw [← fromCols_toCols Y, matrixDef_106, fromCols_mul_fromRows, Matrix.mul_one, add_eq_zero_iff_neg_eq] at h
  rw [matrixDef_792, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, h, fromCols_toCols]
theorem matrix_eq_lem_364 (τ : ArtinGaloisNs1088 g) : (τ - IsPolynomialRingsExistsPred102 τ).det = (2 * I) ^ g * ((τ.map im).det : ℝ) := by
  rw [show τ - IsPolynomialRingsExistsPred102 τ = (2 * I) • matrixMatrixDef_14 (τ.map im) from Matrix.ext fun i j => (sub_conj _).trans (by
    simp [MatrixLinearNs2372.CoreArithmeticNs4000.matrix_eq_lem_1272]; ring), det_smul, Fintype.card_fin]
  exact congrArg _ (ofRealHom.map_det _).symm
theorem det_norm_ne_zero_lem_2 (h : τ ∈ absDef_314 g) : (τ - IsPolynomialRingsExistsPred102 τ).det ≠ 0 := by
  rw [matrix_eq_lem_364]; simp [h.2.det_pos.ne']
theorem convex_measure_eq_lem_7024 {M : AbelianHeightsNs14 g ℝ} {W : ArtinGaloisNs1088 g} (h : matrixMatrixDef_14 M * matrixDef_106 τ = matrixDef_106 σ * W) :
    M.det * (τ.map im).det = (σ.map im).det * ‖W.det‖ ^ 2 := by
  have k : ∀ τ : ArtinGaloisNs1088 g, (matrixDef_106 τ).map (starRingEnd ℂ) = matrixDef_106 (IsPolynomialRingsExistsPred102 τ) := fun τ => by
    ext (i | i) j <;> simp [matrixDef_106, IsPolynomialRingsExistsPred102, one_apply, apply_ite]
  have h' := congrArg (·.map (starRingEnd ℂ)) h
  simp only [Matrix.map_mul, k, show (matrixMatrixDef_14 M).map (starRingEnd ℂ) = matrixMatrixDef_14 M from Matrix.ext fun i j => conj_ofReal _] at h'
  have e : matrixMatrixDef_14 M * fromCols (matrixDef_106 τ) (matrixDef_106 (IsPolynomialRingsExistsPred102 τ)) = fromCols (matrixDef_106 σ) (matrixDef_106 (IsPolynomialRingsExistsPred102 σ)) * fromBlocks W 0 0 (W.map (starRingEnd ℂ)) := by
    rw [mul_fromCols, fromCols_mul_fromBlocks, h, h']; simp
  replace e := congrArg det e
  simp only [matrixDef_106, fromCols_fromRows_eq_fromBlocks, det_mul, det_fromBlocks_one₂₂, Matrix.mul_one, det_fromBlocks_zero₂₁,
    matrix_eq_lem_364, show (matrixMatrixDef_14 M).det = (M.det : ℝ) from (ofRealHom.map_det _).symm,
    show (W.map (starRingEnd ℂ)).det = starRingEnd ℂ W.det from ((starRingEnd ℂ).map_det _).symm, mul_conj'] at e
  rw [mul_left_comm, mul_assoc, mul_right_inj' (by simp)] at e
  exact_mod_cast e
theorem diff_det_eq_of_matrix_lem_12 {E κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype κ] [DecidableEq κ] {A : E → Matrix κ κ ℂ}
    (h : ∀ i j, Differentiable ℂ fun x => A x i j) : Differentiable ℂ fun x => (A x).det := by
  simp only [det_apply']
  fun_prop
end

variable {D : PolynomialRingsNs280} {g B : ℕ} {q : ℚ} {l : CoreArithmeticNs1920 D.n ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {x x' y v : IsPolynomialRingsEqPred490 D.n ℝ} {ξ : IsPolynomialRingsEqPred490 D.n ℂ}
theorem val_exists_lem (hy : y ∈ D.X) (hx : x ∈ D.X) : ∃ b ∈ Lie.core_arithmetic_mem_lem_4 D.L y, Lie.MatrixLinearNs1182 D.L y b = x ∧ D.co y x = Lie.IsMvpolyPolyMvpolyLePred2 D.L y b := by
  obtain ⟨b, m, rfl⟩ := (matrix_linear_eq_lem_10916 _ D.L y (matrix_linear_mem_lem_2604 hy)).1.surjOn ((matrix_linear_iff_lem_1008 hy).ge hx)
  exact ⟨b, m, rfl, ((submodule_eq_lem_448 D y hy).2.2 b m).1⟩
theorem complex_analytic_eq_lem_920 (hy : y ∈ D.X) (hx : x ∈ D.X) (hx' : x' ∈ D.X) (e : D.co y x = D.co y x') : x = x' := by
  obtain ⟨b, -, rfl, h⟩ := val_exists_lem hy hx
  obtain ⟨b', -, rfl, h'⟩ := val_exists_lem hy hx'
  rw [← matrix_linear_mem_lem_1394 y b, ← h, e, h', matrix_linear_mem_lem_1394]
theorem mvpoly_poly_supp_eq_zero_lem_18 (e : ad D.L ℝ x *ᵥ y = 0) : D.co y x = 0 := by
  rw [PolynomialRingsNs280.co, (matrix_linear_eq_lem_10932 (s := 0) (by rw [matrix_linear_mem_lem_1208, e, zero_smul, matrix_linear_eq_lem_11858, map_zero])).1]
  simp
theorem convex_eq_lem_2 (hy : y ∈ D.X) : Convex ℝ (D.co y '' D.X) := by
  convert (matrix_linear_eq_lem_10916 _ D.L y (matrix_linear_mem_lem_2604 hy)).2.1.is_linear_image (f := Lie.IsMvpolyPolyMvpolyLePred2 D.L y) ⟨fun a b => ?_, fun c a => ?_⟩ using 1
  · refine Set.ext fun ξ => ⟨fun ⟨x, hx, e⟩ => (val_exists_lem hy hx).imp fun b h => ⟨h.1, h.2.2.symm.trans e⟩, ?_⟩
    rintro ⟨b, m, rfl⟩
    exact ⟨_, ((submodule_eq_lem_448 D y hy).2.2 b m).2.1, ((submodule_eq_lem_448 D y hy).2.2 b m).1⟩
  · simp only [Lie.IsMvpolyPolyMvpolyLePred2, Lie.matrix_linear_le_of_matrix_lem_2, mulVec_add, matrix_linear_eq_lem_11858, map_add, smul_add]
    abel
  · simp only [Lie.IsMvpolyPolyMvpolyLePred2, Lie.matrix_linear_le_of_matrix_lem_2, mulVec_smul, matrix_linear_eq_lem_11858, map_smul, smul_add, smul_comm c I]
theorem val_lt_lem_294 (hy : y ∈ D.X) (p : D.pm y *ᵥ ξ = ξ) : IsOpen {t : ℂ | t • ξ ∈ D.co y '' D.X} := isOpen_iff_mem_nhds.2 fun t ⟨x, hx, e⟩ => by
  have := (((core_arithmetic_eq_lem_4782 D).1 y hy).2 x hx).2.2.2 _ self_mem_nhdsWithin
  rw [e] at this
  have c : Tendsto (fun s : ℂ => s • ξ) (𝓝 t) (𝓝[{ξ | D.pm y *ᵥ ξ = ξ}] (t • ξ)) := tendsto_nhdsWithin_iff.2
    ⟨(continuous_id.smul continuous_const).tendsto t, .of_forall fun s => show D.pm y *ᵥ s • ξ = s • ξ by rw [mulVec_smul, p]⟩
  exact c this
theorem prod_mem_of_submodule_lem_12 {M : CoreArithmeticNs1920 D.n ℝ} (e : M.map ofReal *ᵥ ξ = ξ) : ∃ a b, M *ᵥ a = a ∧ M *ᵥ b = b ∧ ξ = mvpoly_poly_eq_lem_10 a + I • mvpoly_poly_eq_lem_10 b :=
  ⟨fun i => (ξ i).re, fun i => (ξ i).im, funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun e i),
    funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun e i), funext fun i => by simp [mvpoly_poly_eq_lem_10, mul_comm I]⟩

def IsMatrixDetNeZeroPred8 (r : Fin D.n → AbelianHeightsNs14 g ℚ) : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] AbelianHeightsNs14 g ℂ := Fintype.linearCombination ℂ fun k => polynomial_rings_eq_of_matrix_lem_166 (r k)
def contDef_18 (r : Fin D.n → AbelianHeightsNs14 g ℚ) : IsPolynomialRingsEqPred490 D.n ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ := Fintype.linearCombination ℝ fun k => toR (r k)
theorem complex_analytic_eq_lem_734 (x : IsPolynomialRingsEqPred490 D.n ℝ) : core_arithmetic_le_lem_14 D r x = contDef_18 r x := rfl
theorem matrix_eq_lem_498 (x : IsPolynomialRingsEqPred490 D.n ℝ) : matrixMatrixDef_14 (contDef_18 r x) = IsMatrixDetNeZeroPred8 r (mvpoly_poly_eq_lem_10 x) := by
  ext i j
  simp [contDef_18, IsMatrixDetNeZeroPred8, Fintype.linearCombination_apply, MatrixLinearNs2372.CoreArithmeticNs4000.matrix_eq_lem_1272, Matrix.sum_apply, toR, polynomial_rings_eq_of_matrix_lem_166, mvpoly_poly_eq_lem_10]
theorem complex_analytic_eq_lem_612 (M : AbelianHeightsNs14 g ℝ) : matrixMatrixDef_14 ((2 : ℝ) • M) = (2 : ℂ) • matrixMatrixDef_14 M := by rw [two_smul, two_smul, map_add]
abbrev artin_galois_eq_lem_88 (l : CoreArithmeticNs1920 D.n ℚ) : CoreArithmeticNs1920 D.n ℂ := (artin_galois_iff_lem_86 l).map ofReal

variable (h : ConvexMeasureNs1758 D l r τ B q)
include h
theorem prod_exists_lem : A.Is D.L D.L (artin_galois_iff_lem_86 l) (artin_galois_iff_lem_86 l) := ⟨(matrix_eq_lem_2850 l l).symm.trans ((congrArg submoduleMatrixMatrixDef_2 h.inv.2.1).trans matrix_eq_lem_870), submodule_abs_mem_lem_16 h.inv.1.2.2⟩
theorem complex_analytic_mem_lem_142 (a : artin_galois_iff_lem_86 l *ᵥ x = x) (b : artin_galois_iff_lem_86 l *ᵥ v = v) : artin_galois_iff_lem_86 l *ᵥ ad D.L ℝ x *ᵥ v = ad D.L ℝ x *ᵥ v := by
  rw [MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (prod_exists_lem h).h, a, b]
theorem suppSumDef (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (x : IsPolynomialRingsEqPred490 D.n ℝ) : D.co y (artin_galois_iff_lem_86 l *ᵥ x) = artin_galois_eq_lem_88 l *ᵥ D.co y x := by
  have := (prod_exists_lem h).co (m := D.mem) (m' := D.mem) y x
  rwa [hy.2] at this
theorem abs_exists_lem (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (hx : x ∈ D.X) (e : artin_galois_eq_lem_88 l *ᵥ D.co y x = D.co y x) : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) :=
  ⟨hx, complex_analytic_eq_lem_920 hy.1 (h.inv.1.2.2.2 x hx) hx ((suppSumDef h hy x).trans e)⟩
theorem sumDef_8 (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : τ y ∈ absDef_314 g := let ⟨_, _, _, _, k⟩ := h.cen; (k y hy).1
theorem matrix_linear_eq_lem_2952 (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (b : artin_galois_iff_lem_86 l *ᵥ v = v) :
    artinGaloisDef_132 (τ y) * contDef_18 r v - contDef_18 r v * artinGaloisDef_132 (τ y) = (2 : ℝ) • contDef_18 r (ad D.L ℝ y *ᵥ v) := by
  obtain ⟨ζ, Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, k⟩ := h.cen
  have c : ζ * contDef_18 r v = contDef_18 r v * ζ := (Commute.span_left (by rintro _ ⟨A, a, rfl⟩; exact (matrix_linear_ne_zero_lem_38 A a).2.2.2 v b) ζ matrix_linear_mem_lem_1776).eq
  rw [(k y hy).2, ← complex_analytic_eq_lem_734 (_ *ᵥ _), ← (h.lie y v hy.2 b).2, add_mul, mul_add, c, smul_mul_assoc, mul_smul_comm, smul_sub, complex_analytic_eq_lem_734 v]
  abel
theorem abelian_heights_lt_lem_46 (hx : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : artinGaloisDef_132 (τ x) - artinGaloisDef_132 (τ y) = (2 : ℝ) • contDef_18 r (x - y) := by
  obtain ⟨ζ, Z, -, -, k⟩ := h.cen
  rw [(k y hy).2, (k x hx).2, add_sub_add_right_eq_sub, map_sub, smul_sub, complex_analytic_eq_lem_734, complex_analytic_eq_lem_734]
theorem complex_analytic_eq_zero_lem_54 (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (b : artin_galois_eq_lem_88 l *ᵥ ξ = ξ) {s : ℂ} (s0 : s ≠ 0) (e : D.artinGaloisDef_152 y *ᵥ ξ = s • ξ) :
    matrixMatrixDef_14 (artinGaloisDef_132 (τ y)) * IsMatrixDetNeZeroPred8 r ξ = s • IsMatrixDetNeZeroPred8 r ξ ∧ IsMatrixDetNeZeroPred8 r ξ * IsMatrixDetNeZeroPred8 r ξ = 0 := by
  refine wt (norm_le_of_matrix_abs_lem_2 (sumDef_8 h hy)).1 s0 ?_
  rw [← map_smul, ← e]
  obtain ⟨u, v, a, b', rfl⟩ := prod_mem_of_submodule_lem_12 b
  have k : ∀ v, artin_galois_iff_lem_86 l *ᵥ v = v → matrixMatrixDef_14 (artinGaloisDef_132 (τ y)) * IsMatrixDetNeZeroPred8 r (mvpoly_poly_eq_lem_10 v) - IsMatrixDetNeZeroPred8 r (mvpoly_poly_eq_lem_10 v) * matrixMatrixDef_14 (artinGaloisDef_132 (τ y)) = (2 : ℂ) • IsMatrixDetNeZeroPred8 r (D.artinGaloisDef_152 y *ᵥ mvpoly_poly_eq_lem_10 v) :=
    fun v b => by rw [matrix_linear_mem_lem_1208, ← matrix_eq_lem_498, ← matrix_eq_lem_498, ← map_mul, ← map_mul, ← map_sub, matrix_linear_eq_lem_2952 h hy b, complex_analytic_eq_lem_612]
  simp only [mulVec_add, mulVec_smul, map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add]
  linear_combination (norm := module) k u a + I • k v b'
theorem low (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (b : artin_galois_eq_lem_88 l *ᵥ ξ = ξ) (p : D.pm y *ᵥ ξ = ξ) :
    matrixDef_792 (IsPolynomialRingsExistsPred102 (τ y)) * IsMatrixDetNeZeroPred8 r ξ = 0 ∧ (1 - IsMatrixDetNeZeroPred8 r ξ) * (1 + IsMatrixDetNeZeroPred8 r ξ) = 1 := by
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := complex_analytic_eq_zero_lem_54 h hy b (neg_ne_zero.2 I_ne_zero) ((AbelianHeightsNs16.matrix_linear_iff_lem_66 (matrix_linear_mem_lem_2604 hy.1)).1.1 ⟨ξ, p⟩)
  exact ⟨matrix_linear_eq_zero_of_det_lem (neg_ne_zero.2 I_ne_zero) (by rw [neg_neg]; exact (norm_le_of_matrix_abs_lem_2 (sumDef_8 h hy)).2.2.2) linear_recurrence_eq_lem_486, by
    linear_combination (norm := noncomm_ring) -linear_recurrence_eq_lem_500⟩
theorem mvpoly_poly_exists_lem_2 (hx : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : artin_galois_eq_lem_88 l *ᵥ D.co y x = D.co y x ∧ D.pm y *ᵥ D.co y x = D.co y x :=
  ⟨(suppSumDef h hy x).symm.trans (congrArg _ hx.2), (((core_arithmetic_eq_lem_4782 D).1 y hy.1).2 x hx.1).1⟩
theorem complex_analytic_eq_zero_lem_2 (hx : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : matrixDef_792 (τ x) * ((1 + IsMatrixDetNeZeroPred8 r (D.co y x)) * matrixDef_106 (τ y)) = 0 := by
  obtain ⟨b, p⟩ := mvpoly_poly_exists_lem_2 h hx hy
  have t := (((core_arithmetic_eq_lem_4782 D).1 y hy.1).2 x hx.1).2.1.2
  rw [matrix_linear_eq_lem_9996 ((AbelianHeightsNs16.matrix_linear_iff_lem_66 (matrix_linear_mem_lem_2604 hy.1)).1.1 ⟨_, p⟩)] at t
  have k := matrix_linear_eq_zero_of_det_lem I_ne_zero (norm_le_of_matrix_abs_lem_2 (sumDef_8 h hx)).2.2.1 (complex_analytic_eq_zero_lem_54 h hx (ξ := mvpoly_poly_eq_lem_10 x - (mvpoly_poly_eq_lem_10 y + I • D.co y x)) (by
    rw [mulVec_sub, mulVec_add, mulVec_smul, b, ← matrix_linear_eq_of_matrix_lem_1158, ← matrix_linear_eq_of_matrix_lem_1158, hx.2, hy.2]) I_ne_zero (by
      rw [← t, mulVec_mulVec, CombinatoricsGraphNs1064.P.core_arithmetic_mem_lem_558 hx.1, smul_mulVec])).1
  have d := congrArg (fun M => matrixDef_792 (τ x) * matrixMatrixDef_14 M * matrixDef_106 (τ y)) (abelian_heights_lt_lem_46 h hx hy)
  rw [← sub_sub, map_sub, map_smul, Matrix.mul_sub, sub_eq_zero] at k
  simp only [map_sub matrixMatrixDef_14, complex_analytic_eq_lem_612, matrix_eq_lem_498, matrix_linear_eq_lem_11858, map_sub (matrixLinearDef_406 _), Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    (norm_le_of_matrix_abs_lem_2 (sumDef_8 h hx)).2.2.1, Matrix.mul_assoc _ (matrixMatrixDef_14 (artinGaloisDef_132 (τ y))), (norm_le_of_matrix_abs_lem_2 (sumDef_8 h hy)).2.1] at d k
  rw [k, Matrix.smul_mul] at d
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, ← Matrix.mul_assoc]
  refine (smul_eq_zero.1 ?_).resolve_left (mul_ne_zero two_ne_zero I_ne_zero)
  linear_combination (norm := module) -d
theorem polynomial_rings_eq_lem_5700 (hx : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : ∃ W : ArtinGaloisNs1088 g, (1 + IsMatrixDetNeZeroPred8 r (D.co y x)) * matrixDef_106 (τ y) = matrixDef_106 (τ x) * W ∧
    (τ x - IsPolynomialRingsExistsPred102 (τ y)) * W = τ y - IsPolynomialRingsExistsPred102 (τ y) := by
  refine ⟨_, matrix_eq_zero_lem_226 (complex_analytic_eq_zero_lem_2 h hx hy), ?_⟩
  rw [← det_iff_lem_18, Matrix.mul_assoc, ← matrix_eq_zero_lem_226 (complex_analytic_eq_zero_lem_2 h hx hy), ← Matrix.mul_assoc, Matrix.mul_add, (low h hy (mvpoly_poly_exists_lem_2 h hx hy).1 (mvpoly_poly_exists_lem_2 h hx hy).2).1,
    add_zero, Matrix.mul_one, det_iff_lem_18]
theorem det_ne_zero_lem_126 (hx : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : (τ x - IsPolynomialRingsExistsPred102 (τ y)).det ≠ 0 :=
  let ⟨_, _, e⟩ := polynomial_rings_eq_lem_5700 h hx hy; left_ne_zero_of_mul (by rw [← det_mul, e]; exact det_norm_ne_zero_lem_2 (sumDef_8 h hy))
theorem artin_galois_prop_lem_1672 (k : ArtinGaloisStruct496) (i j : Fin g) : ∃ f, D.ComplexAnalyticNs154 f ∧ ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), τ y i j = f y := by
  obtain e | ⟨y, hy⟩ := (SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)).eq_empty_or_nonempty
  · exact ⟨0, zero_mem (AbelianHeightsNs16.artin_galois_prop_lem_1672 D), by simp [e]⟩
  let W : IsPolynomialRingsEqPred490 D.n ℂ → ArtinGaloisNs1088 g := fun ξ => ((1 + IsMatrixDetNeZeroPred8 r ((2 : ℂ)⁻¹ • (ξ + artin_galois_eq_lem_88 l *ᵥ ξ))) * matrixDef_106 (τ y)).toRows₂
  have matrixLinearDef_622 : ∀ a b, Differentiable ℂ fun ξ => W ξ a b := fun a b => by
    simp only [W, toRows₂_apply, mul_apply, Matrix.add_apply, IsMatrixDetNeZeroPred8, Fintype.linearCombination_apply, Matrix.sum_apply,
      Matrix.smul_apply, Pi.smul_apply, Pi.add_apply, mulVec, dotProduct, smul_eq_mul]
    fun_prop
  have linear_recurrence_eq_lem_486 : ∀ ξ, ∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), D.co y x = (2 : ℂ)⁻¹ • (ξ + artin_galois_eq_lem_88 l *ᵥ ξ) → (τ x - IsPolynomialRingsExistsPred102 (τ y)) * W ξ = τ y - IsPolynomialRingsExistsPred102 (τ y) :=
    fun ξ x hx e => by
      obtain ⟨V, v1, v2⟩ := polynomial_rings_eq_lem_5700 h hx hy
      simp only [W, ← e, v1]
      rwa [matrixDef_106, fromRows_mul, toRows₂_fromRows, Matrix.one_mul]
  have linear_recurrence_eq_lem_500 : ∀ x ∈ D.X, (W (D.co y x)).det ≠ 0 := fun x hx => by
    obtain ⟨z, hz, e⟩ := convex_eq_lem_2 hy.1 ⟨x, hx, rfl⟩ ⟨_, h.inv.1.2.2.2 x hx, suppSumDef h hy x⟩ (a := 2⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num)
      (by norm_num)
    replace e : D.co y z = (2 : ℂ)⁻¹ • (D.co y x + artin_galois_eq_lem_88 l *ᵥ D.co y x) := e.trans (funext fun i => by simp [mul_add])
    refine right_ne_zero_of_mul (a := (τ z - IsPolynomialRingsExistsPred102 (τ y)).det) ?_
    rw [← det_mul, linear_recurrence_eq_lem_486 _ z (abs_exists_lem h hy hz (by rw [e, mulVec_smul, mulVec_add, mulVec_mulVec, (prod_exists_lem h).mvpoly_poly_eq_lem_1066, one_mulVec, add_comm])) e]
    exact det_norm_ne_zero_lem_2 (sumDef_8 h hy)
  refine ⟨_, ((k D y hy.1).1 _).2 ⟨fun ξ => IsPolynomialRingsExistsPred102 (τ y) i j + ((τ y - IsPolynomialRingsExistsPred102 (τ y)) * (W ξ).adjugate) i j * (W ξ).det⁻¹,
    (DifferentiableOn.mul (Differentiable.differentiableOn ?_) ((diff_det_eq_of_matrix_lem_12 matrixLinearDef_622).differentiableOn.inv
      (Set.forall_mem_image (p := fun ξ => (W ξ).det ≠ 0).2 linear_recurrence_eq_lem_500))).const_add _,
      fun _ _ => rfl⟩, fun x hx => ?_⟩
  · simp only [mul_apply, adjugate_apply]
    refine Differentiable.fun_sum fun a _ => Differentiable.const_mul (diff_det_eq_of_matrix_lem_12 fun b c => ?_) _
    simp only [updateRow_apply]
    split_ifs
    exacts [differentiable_const _, matrixLinearDef_622 _ _]
  · have := congrArg (· * (W (D.co y x)).adjugate) (linear_recurrence_eq_lem_486 (D.co y x) x hx (by rw [(mvpoly_poly_exists_lem_2 h hx hy).1]; module))
    simp only [mul_assoc, mul_adjugate] at this
    simp only [← this]
    rw [mul_smul_comm, mul_one, Matrix.smul_apply, smul_eq_mul, mul_comm (det _), mul_inv_cancel_right₀ (linear_recurrence_eq_lem_500 x hx.1),
      Matrix.sub_apply, add_sub_cancel]
theorem IsAbelianHeightsLePred24 (k : ArtinGaloisStruct496) (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) {f f' : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (a : D.ComplexAnalyticNs154 f) (a' : D.ComplexAnalyticNs154 f')
    (b : ∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), f' x ≠ 0 ∧ ‖f x / f' x‖ ≤ ‖f y / f' y‖) (hx : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) : f x / f' x = f y / f' y := by
  obtain ⟨φ, p1, p2⟩ := ((k D y hy.1).1 f).1 a
  obtain ⟨φ', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := ((k D y hy.1).1 f').1 a'
  obtain ⟨c1, c2⟩ := mvpoly_poly_exists_lem_2 h hx hy
  have m : ∀ t : ℂ, t • D.co y x ∈ D.co y '' D.X → ∃ z ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), φ (t • D.co y x) = f z ∧ φ' (t • D.co y x) = f' z :=
    fun t ⟨z, hz, e⟩ => ⟨z, abs_exists_lem h hy hz (by rw [e, mulVec_smul, c1]), e ▸ (p2 z hz).symm, e ▸ (core_arithmetic_exists_lem_182 z hz).symm⟩
  have z0 : (0 : ℂ) • D.co y x = D.co y y := (zero_smul _ _).trans (mvpoly_poly_supp_eq_zero_lem_18 (matrix_linear_eq_zero_lem_986 y)).symm
  have mvpoly_poly_det_exists_lem_2 : Differentiable ℂ fun t : ℂ => t • D.co y x := by fun_prop
  have := eqOn_of_isPreconnected_of_isMaxOn_norm (f := fun t : ℂ => φ (t • D.co y x) / φ' (t • D.co y x)) (c := 0)
    ((convex_eq_lem_2 hy.1).is_linear_preimage ⟨fun a b => add_smul _ _ _, fun a b => smul_assoc _ _ _⟩).isPreconnected (val_lt_lem_294 hy.1 c2)
    ((p1.comp mvpoly_poly_det_exists_lem_2.differentiableOn fun _ => id).div (witt_subspace_eq_lem_336.comp mvpoly_poly_det_exists_lem_2.differentiableOn fun _ => id) fun t ht => by
      obtain ⟨z, hz, -, e⟩ := m t ht
      exact e.trans_ne (b z hz).1) ⟨y, hy.1, z0.symm⟩ (fun t ht => by
      obtain ⟨z, hz, e, e'⟩ := m t ht
      simpa only [Set.mem_setOf, Function.comp, e, e', z0, ← p2 y hy.1, ← core_arithmetic_exists_lem_182 y hy.1] using (b z hz).2)
    (x := 1) ⟨x, hx.1, (one_smul _ _).symm⟩
  simpa only [Function.const, one_smul, z0, ← p2 y hy.1, ← core_arithmetic_exists_lem_182 y hy.1, ← p2 x hx.1, ← core_arithmetic_exists_lem_182 x hx.1] using this
theorem ext1 (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (b : artin_galois_eq_lem_88 l *ᵥ ξ = ξ) (p : D.pm y *ᵥ ξ = ξ) {F G : IsPolynomialRingsEqPred490 D.n ℂ → ℂ} (a : Differentiable ℂ F)
    (a' : Differentiable ℂ G) (e : ∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), F (D.co y x) = G (D.co y x)) : F ξ = G ξ := by
  have mvpoly_poly_det_exists_lem_2 : Differentiable ℂ fun t : ℂ => t • ξ := by fun_prop
  have := AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => (a.comp mvpoly_poly_det_exists_lem_2).analyticAt z) (fun z _ => (a'.comp mvpoly_poly_det_exists_lem_2).analyticAt z) (z₀ := 0)
    (mem_of_superset ((val_lt_lem_294 hy.1 p).mem_nhds ⟨y, hy.1, (mvpoly_poly_supp_eq_zero_lem_18 (matrix_linear_eq_zero_lem_986 y)).trans (zero_smul _ _).symm⟩) fun t ⟨z, hz, k⟩ =>
      show F (t • ξ) = G (t • ξ) from k ▸ e z (abs_exists_lem h hy hz (by rw [k, mulVec_smul, b])))
  simpa using congrFun this 1

end PureShimura.CoreArithmeticNs3740.R
