import Proofs.MatrixLinear.MatrixLinearNs2150DetProdExists
import Proofs.MatrixLinear.MatrixLinearNs746MatrixLinearLe
import Proofs.MatrixLinear.SMatrixLinearEqPart2
import Proofs.MatrixLinear.ProjectiveVarietiesCoreArithmeticLt

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs78
open Matrix Complex PureShimura PureShimura.L MixedShimura MixedShimura.S MixedShimura.MatrixLinearNs2150 CoreArithmeticNs3622
open MatrixLinearNs2372 (artinGaloisDef_1040 AbelianHeightsNs14 ArtinGaloisNs1088 PolynomialRingsNs660 matrixDef_792 matrixDef_106 artinGaloisDef_132)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 MatrixLinearNs2262 MatrixLinearNs1734 IsMatrixLinearIffPred110 matrix_linear_eq_lem_9940 matrixMatrixDef_14 tau_2)
open MixedShimura.ProjectiveVarieties (core_arithmetic_eq_lem_154 MatrixLinearNs2386)
open MixedShimura.MatrixLinearNs746 (convexMeasureDef_652 matrix_eq_lem_2294)
variable {n g r : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ x y : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲) {A : CoreArithmeticNs1920 n ℝ}

theorem core_arithmetic_le_lem_2850 : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
theorem det_norm_eq_lem_8 (l : MatrixLinearNs2372.coefficientNorm) {τ τ' : ArtinGaloisNs1088 g} (t : τ ∈ MatrixLinearNs2372.absDef_314 g) (t' : τ' ∈ MatrixLinearNs2372.absDef_314 g) {γ : AbelianHeightsNs14 g ℝ} (d : γ.det ^ 2 = 1)
    (h : matrixMatrixDef_14 γ * matrixMatrixDef_14 (artinGaloisDef_132 τ') = matrixMatrixDef_14 (artinGaloisDef_132 τ) * matrixMatrixDef_14 γ) :
    ‖(matrixDef_792 τ * matrixMatrixDef_14 γ * fromRows (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g)).det‖ ^ 2 * (τ'.map im).det = (τ.map im).det := by
  have c : ∀ τ ∈ MatrixLinearNs2372.absDef_314 g, matrixMatrixDef_14 (artinGaloisDef_132 τ) * matrixDef_106 τ = I • matrixDef_106 τ := fun τ t => (((l g).1 τ t).2.2.2.2 _).2 rfl
  have z : matrixDef_792 τ * matrixMatrixDef_14 γ * matrixDef_106 τ' = 0 := by
    have := matrix_eq_zero_lem_104 t.1 (mvpoly_poly_coeff_lt_lem_20 ofRealHom ((l g).1 τ t).2.1)
    erw [c τ t, transpose_smul, Matrix.smul_mul, ← matrix_eq_zero_lem_76 t.1] at this
    have k : matrixDef_792 τ * (matrixMatrixDef_14 (artinGaloisDef_132 τ) * matrixMatrixDef_14 γ) * matrixDef_106 τ' = I • (matrixDef_792 τ * matrixMatrixDef_14 γ * matrixDef_106 τ') := by
      rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, c τ' t', Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_assoc]
    erw [← Matrix.mul_assoc, this, Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, neg_eq_iff_add_eq_zero, ← add_smul,
      ← two_mul] at k
    exact (smul_eq_zero.1 k).resolve_left core_arithmetic_le_lem_2850
  generalize hm : matrixDef_792 τ * matrixMatrixDef_14 γ * fromRows (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g) = m
  have e1 : matrixDef_792 τ * matrixMatrixDef_14 γ = m * matrixDef_792 τ' := by
    rw [← fromCols_toCols (matrixDef_792 τ * matrixMatrixDef_14 γ)] at z hm ⊢
    rw [matrixDef_106, fromCols_mul_fromRows, Matrix.mul_one] at z
    rw [fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at hm
    rw [matrixDef_792.eq_1 τ', mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← hm, eq_neg_of_add_eq_zero_right z]
  have o : ∀ τ : ArtinGaloisNs1088 g, (matrixDef_792 τ).map (starRingEnd ℂ) = matrixDef_792 (τ.map (starRingEnd ℂ)) := fun τ => by
    ext i (j | j) <;> simp [matrixDef_792, one_apply]
  have e2 := congrArg (·.map (starRingEnd ℂ)) e1
  simp only [Matrix.map_mul, o, show (matrixMatrixDef_14 γ).map (starRingEnd ℂ) = matrixMatrixDef_14 γ from Matrix.ext fun _ _ => conj_ofReal _] at e2
  have dt : ∀ τ : ArtinGaloisNs1088 g, (fromRows (matrixDef_792 τ) (matrixDef_792 (τ.map (starRingEnd ℂ)))).det = (2 * I) ^ g * (τ.map im).det := fun τ => by
    rw [matrixDef_792, matrixDef_792, fromRows_fromCols_eq_fromBlocks, det_fromBlocks_one₁₁, show _ - _ = (2 * I) • matrixMatrixDef_14 (τ.map im) from
      Matrix.ext fun i j => by simp [matrixMatrixDef_14, Complex.ext_iff, ← two_mul], det_smul, Fintype.card_fin]
    exact congrArg _ (ofRealHom.map_det _).symm
  have matrix_linear_eq_lem_9940 : fromRows (matrixDef_792 τ) (matrixDef_792 (τ.map (starRingEnd ℂ))) * matrixMatrixDef_14 γ =
      fromBlocks m 0 0 (m.map (starRingEnd ℂ)) * fromRows (matrixDef_792 τ') (matrixDef_792 (τ'.map (starRingEnd ℂ))) := by
    rw [fromRows_mul, e1, e2, fromBlocks_mul_fromRows]; simp
  have matrix_linear_eq_lem_662 := congrArg (fun X => ‖det X‖) matrix_linear_eq_lem_9940
  simp only [det_mul, dt, det_fromBlocks_zero₂₁, norm_mul, norm_real, Real.norm_of_nonneg t.2.det_pos.le,
    Real.norm_of_nonneg t'.2.det_pos.le, show (matrixMatrixDef_14 γ).det = γ.det from (ofRealHom.map_det _).symm,
    show (m.map (starRingEnd ℂ)).det = starRingEnd ℂ m.det from ((starRingEnd ℂ).map_det _).symm, norm_conj,
    show ‖γ.det‖ = 1 from (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [← norm_pow, d, norm_one])] at matrix_linear_eq_lem_662
  exact mul_left_cancel₀ (norm_ne_zero_iff.2 (pow_ne_zero g core_arithmetic_le_lem_2850)) (by linarith)

theorem matrix_linear_mem_of_matrix_lem_26 {m : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) : matrixMatrixDef_14 X *ᵥ star x = star (matrixMatrixDef_14 X *ᵥ x) := by ext; simp [matrixMatrixDef_14, mulVec, dotProduct]
theorem matrix_linear_eq_lem_10128 (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) : CoreArithmeticNs20 D ℂ *ᵥ (μ + star μ) = -matrix_det_eq_lem_2 ℂ D.w := by
  obtain ⟨y, v, s, h, core_arithmetic_eq_lem_15176, hs, o⟩ := connectedComponentIn_subset _ _ m
  have := (matrix_linear_eq_lem_2600 h core_arithmetic_eq_lem_15176 hs).1
  rw [← show μ = mvpolyPolyMvpolyDef_246 D y v s from o, ← matrix_eq_lem_1134 ofRealHom] at this
  erw [mulVec_add, ← matrix_eq_lem_1134 ofRealHom, matrix_linear_mem_of_matrix_lem_26, this]
  ext; simp [mvpoly_poly_eq_lem_10, MixedShimura.matrix_det_eq_lem_2]; ring
theorem matrix_linear_eq_zero_lem_1390 (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) (h : IsMatrixLinearEqPred634 D μ₀ A) (o : CoreArithmeticNs20 D ℂ *ᵥ y = 0) : CoreArithmeticNs20 D ℂ *ᵥ matrixMatrixDef_14 A *ᵥ y = 0 := by
  have p := matrix_linear_eq_lem_10128 (mem_connectedComponentIn h₀)
  have p' := matrix_linear_eq_lem_10128 (matrix_linear_mem_lem_2376 h (mem_connectedComponentIn h₀))
  rw [← matrix_linear_mem_of_matrix_lem_26, ← mulVec_add] at p'
  generalize μ₀ + star μ₀ = x at p p'
  have k : ∀ x z, CoreArithmeticNs20 D ℂ *ᵥ x = -matrix_det_eq_lem_2 ℂ D.w → CoreArithmeticNs20 D ℂ *ᵥ ad D.L ℂ x *ᵥ z = 0 := fun x z p => by
    rw [(matrix_linear_exists_lem_284 x z).1, p, matrix_linear_eq_lem_11984, neg_mulVec, show ad D.L ℂ (matrix_det_eq_lem_2 ℂ D.w) *ᵥ _ = _ from matrix_abs_lt_lem_2 z]; simp
  have d := matrix_linear_exists_lem_22 (D := D) (ad D.L ℂ x *ᵥ PolynomialRingsNs244 D ℂ *ᵥ y)
  rw [k _ _ p, (matrix_linear_exists_lem_284 x _).2.1, p, (matrix_linear_eq_zero_lem_806 (prod_eq_lem_6 y)).1, (matrix_linear_eq_zero_lem_806 (prod_eq_lem_6 y)).2.1, matrix_linear_eq_lem_11984, neg_mulVec,
    show ad D.L ℂ (matrix_det_eq_lem_2 ℂ D.w) *ᵥ _ = _ from prod_eq_lem_6 y, mulVec_zero] at d
  have s := add_mem (log_sum_prod_exists_lem (D := D) (ad D.L ℂ x *ᵥ PolynomialRingsNs244 D ℂ *ᵥ y)) (log_sum_prod_exists_lem y)
  rw [show y = BinaryPolynomial D ℂ *ᵥ ad D.L ℂ x *ᵥ PolynomialRingsNs244 D ℂ *ᵥ y + BinaryPolynomial D ℂ *ᵥ y - ad D.L ℂ x *ᵥ PolynomialRingsNs244 D ℂ *ᵥ y by
    linear_combination (norm := module) o - d - matrix_linear_exists_lem_22 (D := D) y, mulVec_sub, S.complex_analytic_mem_lem_166 h.2.2.1 s, (matrix_linear_iff_lem_548.1 h.2.1).matrix_linear_le_of_matrix_lem_2, mulVec_sub, k _ _ p',
      (polynomial_rings_exists_lem_626 s).1, sub_zero]
theorem matrix_iff_lem_10 : mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ x = 0 ↔ CoreArithmeticNs20 D ℂ * ad D.L ℂ x = 0 :=
  ⟨fun h => matrix_eq_zero_lem_182 fun φ => by
    rw [← matrix_linear_eq_lem_5262, matrix_eq_lem_744, S.submodule_mem_lem_92, (ProjectiveVarieties.matrix_linear_iff_lem_1118 e).1 (by rw [← matrix_linear_eq_zero_lem_1356, h]; exact funext fun _ => map_zero φ), Matrix.map_zero _ (map_zero φ)],
  fun h => matrix_eq_zero_lem_294 fun φ => by rw [matrix_linear_eq_zero_lem_1356, ProjectiveVarieties.matrix_linear_iff_lem_1118, ← S.submodule_mem_lem_92, ← matrix_eq_lem_744, matrix_linear_eq_lem_5262, h, Matrix.map_zero _ (map_zero φ)]⟩
theorem matrix_linear_exists_lem_424 (x : IsPolynomialRingsEqPred490 n ℂ) : mvpolyPolyMvpolyDef_106 ℂ e.α * ad D.L ℂ x = ad B.D.L ℂ (mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ x) * mvpolyPolyMvpolyDef_106 ℂ e.α :=
  matrix_eq_lem_776 fun y => by simpa only [mulVec_mulVec] using MatrixLinearNs746.matrix_linear_eq_zero_lem_596 e x y
theorem derivDef_8 (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) (h : IsMatrixLinearEqPred634 D μ₀ A) : ∃ δ δ' : CoreArithmeticNs1920 B.D.n ℂ, mvpolyPolyMvpolyDef_106 ℂ e.α * matrixMatrixDef_14 A = δ * mvpolyPolyMvpolyDef_106 ℂ e.α ∧ δ * δ' = 1 ∧ MatrixLinearNs2814 B.D.L δ ∧ δᴴ = δᵀ := by
  obtain ⟨s, hs⟩ := ProjectiveVarieties.coeffSumDef_2 e
  replace hs : mvpolyPolyMvpolyDef_106 ℂ e.α * mvpolyPolyMvpolyDef_106 ℂ s = 1 := by rw [← matrix_eq_lem_2100, hs, matrix_eq_lem_1778]
  obtain ⟨hm, i⟩ : MatrixLinearNs2814 D.L (matrixMatrixDef_14 A) ∧ matrixMatrixDef_14 A * matrixMatrixDef_14 A⁻¹ = 1 := MatrixLinearNs746.matrix_eq_lem_588 h
  have al : mvpolyPolyMvpolyDef_106 ℂ e.α * matrixMatrixDef_14 A = mvpolyPolyMvpolyDef_106 ℂ e.α * matrixMatrixDef_14 A * mvpolyPolyMvpolyDef_106 ℂ s * mvpolyPolyMvpolyDef_106 ℂ e.α := matrix_eq_lem_776 fun v => by
    have := (matrix_iff_lem_10 e).1 (show mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ (v - mvpolyPolyMvpolyDef_106 ℂ s *ᵥ mvpolyPolyMvpolyDef_106 ℂ e.α *ᵥ v) = 0 by rw [mulVec_sub, mulVec_mulVec, hs, one_mulVec, sub_self])
    simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, matrix_iff_lem_10, hm.matrix_linear_eq_lem_11628 i]
    exact matrix_eq_lem_776 fun t => by
      simp only [← mulVec_mulVec, zero_mulVec]
      exact matrix_linear_eq_zero_lem_1390 h₀ h (by rw [mulVec_mulVec, this, zero_mulVec])
  refine ⟨_, mvpolyPolyMvpolyDef_106 ℂ e.α * (matrixMatrixDef_14 A⁻¹ * mvpolyPolyMvpolyDef_106 ℂ s), al, ?_, fun y => ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← al, Matrix.mul_assoc, ← Matrix.mul_assoc (matrixMatrixDef_14 A), i, Matrix.one_mul, hs]
  · have := matrix_linear_exists_lem_424 e (mvpolyPolyMvpolyDef_106 ℂ s *ᵥ y)
    rw [mulVec_mulVec, hs, one_mulVec] at this
    rw [← Matrix.mul_one (_ * ad _ _ y), ← hs, ← Matrix.mul_assoc, Matrix.mul_assoc _ (ad _ _ y), ← this, ← Matrix.mul_assoc, ← al,
      Matrix.mul_assoc _ (matrixMatrixDef_14 A), hm, ← Matrix.mul_assoc, matrix_linear_exists_lem_424]
    simp only [Matrix.mul_assoc, mulVec_mulVec]
  · ext; simp [mul_apply, mvpolyPolyMvpolyDef_106, matrixMatrixDef_14]

def polynomialRingsDef_562 (x : IsPolynomialRingsEqPred490 n ℂ) : MatrixLinearNs2262 g r ℂ := of fun i j => (mvpolyPolyMvpolyDef_106 ℂ (core_arithmetic_eq_lem_154 e j) *ᵥ x) i
theorem matrix_eq_lem_922 {c a v S} (h : convexMeasureDef_652 e ℂ x = linearRecurrenceDef c a v S) : polynomialRingsDef_562 e x = v := matrix_eq_zero_lem_182 fun φ => Matrix.ext fun i j => by
  have := congrFun (matrix_linear_eq_zero_lem_1356 φ (core_arithmetic_eq_lem_154 e j) x) i
  rw [ProjectiveVarieties.matrix_iff_lem_28] at this
  exact this.trans ((congrFun₂ ((MatrixLinearNs746.matrix_eq_lem_2812 e φ.toAddMonoidHom x).trans (MatrixLinearNs746.matrix_linear_eq_lem_12174 e _)) _ _).symm.trans (congrArg φ ((congrFun₂ h _ _).trans (MatrixLinearNs2150.matrix_linear_eq_zero_lem_1672 ..))))
variable (a : CoreArithmeticStruct268) (matrix_linear_exists_lem_1506 : ∀ {x}, CoreArithmeticNs20 D ℂ *ᵥ x = 0 → ∃ S, convexMeasureDef_652 e ℂ x = linearRecurrenceDef 0 0 (polynomialRingsDef_562 e x) S)
include a matrix_linear_exists_lem_1506
theorem matrix_linear_eq_lem_11492 (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (o : CoreArithmeticNs20 D ℂ *ᵥ x = 0) (j) :
    matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 (e.σ μ).1)) *ᵥ mvpolyPolyMvpolyDef_106 ℂ (core_arithmetic_eq_lem_154 e j) *ᵥ x = mvpolyPolyMvpolyDef_106 ℂ (core_arithmetic_eq_lem_154 e j) *ᵥ ((2 * I) • ad D.L ℂ μ *ᵥ x + I • x) := by
  obtain ⟨S, h⟩ := matrix_linear_exists_lem_1506 o
  have := (matrix_eq_lem_2294 e ((2 * I) • μ) x).symm
  rw [map_smul, ← (MatrixLinearNs746.IsConvexMeasureExistsPred2 e m).2.2.2, (a.l.val_fld_5166 g r _ (MatrixLinearNs746.IsConvexMeasureExistsPred2 e m).1).2.2.1, h, ((a.l.val_fld_388 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2
    (show PolynomialRingsNs660 (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 (e.σ μ).1))) from mvpoly_poly_coeff_lt_lem_20 ofRealHom ((a.G.f.val_fld_574 g).1 _ (MatrixLinearNs746.IsConvexMeasureExistsPred2 e m).1.2).2.1) abs_prod_exists_lem_2, matrix_linear_eq_zero_lem_1314, smul_mulVec] at this
  funext i
  have := congrFun₂ (matrix_eq_lem_922 e this.symm) i j
  simp only [Matrix.zero_mul, sub_zero, zero_smul, add_zero, Matrix.sub_apply, Matrix.smul_apply, polynomialRingsDef_562, of_apply, eq_sub_iff_add_eq] at this
  rw [mulVec_add, mulVec_smul _ I]
  exact this.symm
theorem matrix_linear_eq_lem_10736 (o : CoreArithmeticNs20 D ℂ *ᵥ x = 0) (o' : CoreArithmeticNs20 D ℂ *ᵥ y = 0) (j) : (mvpolyPolyMvpolyDef_106 ℂ (core_arithmetic_eq_lem_154 e j) *ᵥ x) ⬝ᵥ (-J (Fin g) ℂ) *ᵥ mvpolyPolyMvpolyDef_106 ℂ (core_arithmetic_eq_lem_154 e j) *ᵥ y =
    2⁻¹ * convexMeasureDef_652 e ℂ (ad D.L ℂ x *ᵥ y) (matrix_linear_eq_lem_9940 g r (.inr (.inl j))) (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) := by
  obtain ⟨S, h⟩ := matrix_linear_exists_lem_1506 o
  obtain ⟨S', h'⟩ := matrix_linear_exists_lem_1506 o'
  rw [matrix_eq_lem_2294, h, h', ((a.l.val_fld_388 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 abs_prod_exists_lem_2 abs_prod_exists_lem_2, show linearRecurrenceDef _ _ _ _ _ _ = matrixLinearDef_962 (polynomialRingsDef_562 e x) (polynomialRingsDef_562 e y) j j by simp [linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920],
    matrixLinearDef_962, Matrix.sub_apply, ← transpose_apply ((polynomialRingsDef_562 e y)ᵀ * _ * _), transpose_mul, transpose_mul, J_transpose, transpose_transpose,
    Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg, neg_mulVec, dotProduct_neg, Matrix.neg_apply]
  exact (show ∀ t : ℂ, -t = 2⁻¹ * (-t - t) from fun _ => by ring) _
theorem artinGaloisDef_1432 (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) (h : IsMatrixLinearEqPred634 D μ₀ A) : ∃ γ : AbelianHeightsNs14 g ℝ, γ.det ^ 2 = 1 ∧ (∀ x, CoreArithmeticNs20 D ℂ *ᵥ x = 0 → polynomialRingsDef_562 e (matrixMatrixDef_14 A *ᵥ x) = matrixMatrixDef_14 γ * polynomialRingsDef_562 e x) ∧
    ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, matrixMatrixDef_14 γ * matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 (e.σ μ).1)) = matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 (e.σ (matrixMatrixDef_14 A *ᵥ μ)).1)) * matrixMatrixDef_14 γ := by
  obtain ⟨F, hF⟩ := ProjectiveVarieties.artinGaloisDef_752 e a
  obtain ⟨γ, eγ⟩ : ∃ γ : AbelianHeightsNs14 g ℝ, matrixMatrixDef_14 γ = ∑ j, mvpolyPolyMvpolyDef_106 ℂ (core_arithmetic_eq_lem_154 e j) * matrixMatrixDef_14 A * mvpolyPolyMvpolyDef_106 ℂ (F j) :=
    ⟨∑ j, mvpolyPolyMvpolyDef_106 ℝ (core_arithmetic_eq_lem_154 e j) * A * mvpolyPolyMvpolyDef_106 ℝ (F j), by ext; simp [matrixMatrixDef_14, mvpolyPolyMvpolyDef_106, mul_apply, Matrix.sum_apply]⟩
  have f1 : ∑ j, mvpolyPolyMvpolyDef_106 ℂ (core_arithmetic_eq_lem_154 e j) * mvpolyPolyMvpolyDef_106 ℂ (F j) = 1 := by
    simp only [← matrix_eq_lem_2100]
    exact (map_sum (Rat.castHom ℂ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])
  have f2 : ∀ i j, mvpolyPolyMvpolyDef_106 ℂ (F i) * mvpolyPolyMvpolyDef_106 ℂ (core_arithmetic_eq_lem_154 e j) = if i = j then PolynomialRingsNs244 D ℂ else 0 := fun i j => by
    rw [← matrix_eq_lem_2100, hF.2.2]
    split_ifs
    exacts [matrix_linear_eq_lem_3710, Matrix.map_zero _ Rat.cast_zero]
  have linear_recurrence_eq_lem_228 : ∀ j v, mvpolyPolyMvpolyDef_106 ℂ (F j) *ᵥ v ∈ G D ℂ 1 := fun j v => by
    rw [show F j = PolynomialRingsNs244 D ℚ * F j from matrix_eq_lem_776 fun v => by rw [← mulVec_mulVec, (matrix_linear_eq_zero_lem_806 (hF.2.1 j v)).2.1], matrix_eq_lem_2100, matrix_linear_eq_lem_3710, ← mulVec_mulVec]
    exact prod_eq_lem_6 _
  have linear_recurrence_eq_lem_836 : ∀ j, mvpolyPolyMvpolyDef_106 ℂ (core_arithmetic_eq_lem_154 e j) * PolynomialRingsNs244 D ℂ = mvpolyPolyMvpolyDef_106 ℂ (core_arithmetic_eq_lem_154 e j) := fun j => by rw [← matrix_linear_eq_lem_3710, ← matrix_eq_lem_2100, ProjectiveVarieties.matrix_linear_exists_lem_950 e a]
  have gc : ∀ j x, CoreArithmeticNs20 D ℂ *ᵥ x = 0 → matrixMatrixDef_14 γ *ᵥ mvpolyPolyMvpolyDef_106 ℂ (core_arithmetic_eq_lem_154 e j) *ᵥ x = mvpolyPolyMvpolyDef_106 ℂ (core_arithmetic_eq_lem_154 e j) *ᵥ matrixMatrixDef_14 A *ᵥ x := fun j x o => by
    conv_rhs => rw [← matrix_linear_exists_lem_22 (D := D) x, o, zero_add, mulVec_add, S.complex_analytic_mem_lem_166 h.2.2.1 (log_sum_prod_exists_lem x), mulVec_add]
    rw [← linear_recurrence_eq_lem_836, ← mulVec_mulVec (BinaryPolynomial D ℂ *ᵥ x), (polynomial_rings_exists_lem_626 (log_sum_prod_exists_lem x)).2.1, mulVec_zero, add_zero, linear_recurrence_eq_lem_836, eγ, mulVec_mulVec, Matrix.sum_mul]
    rw [Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> rw [Matrix.mul_assoc, f2]
    exacts [by rw [if_pos rfl, mulVec_mulVec, mulVec_mulVec], by simp [o]]
  refine ⟨γ, ?_, fun x o => Matrix.ext fun i j => (congrFun (gc j x o) i).symm, fun μ m => matrix_eq_lem_776 fun v => ?_⟩
  swap
  · rw [← one_mulVec v, ← f1, sum_mulVec, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have o := (matrix_linear_eq_zero_lem_806 (linear_recurrence_eq_lem_228 j v)).1
    simp only [← mulVec_mulVec]
    rw [matrix_linear_eq_lem_11492 e a matrix_linear_exists_lem_1506 m o, gc _ _ o, matrix_linear_eq_lem_11492 e a matrix_linear_exists_lem_1506 (matrix_linear_mem_lem_2376 h m) (matrix_linear_eq_zero_lem_1390 h₀ h o), gc _ _ (by
      rw [mulVec_add, mulVec_smul, mulVec_smul, (matrix_linear_exists_lem_284 _ _).1, o]; simp), mulVec_add (matrixMatrixDef_14 A), mulVec_smul, mulVec_smul, (matrix_linear_iff_lem_548.1 h.2.1).matrix_linear_le_of_matrix_lem_2]
  have m := mem_connectedComponentIn h₀
  generalize hK : ∑ j, (core_arithmetic_eq_lem_154 e j * F j)ᵀ * -J (Fin g) ℚ * (core_arithmetic_eq_lem_154 e j * F j) = K
  have pd : (mvpolyPolyMvpolyDef_106 ℝ K * artinGaloisDef_132 (tau_2 (e.σ μ₀).1)).PosDef := by
    convert ProjectiveVarieties.tot_deg_sum_prod_mem_lem (ProjectiveVarieties.matrix_mem_lem_96 e a m) (E := fun j => mvpolyPolyMvpolyDef_106 ℝ (core_arithmetic_eq_lem_154 e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show mvpolyPolyMvpolyDef_106 ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change mvpolyPolyMvpolyDef_106 ℝ _ * _ = _
    rw [matrix_eq_lem_2100 _ (core_arithmetic_eq_lem_154 e j * F j), matrix_eq_lem_2100 _ (-J _ ℚ), ProjectiveVarieties.matrix_eq_lem_2386, mul_assoc, hF.matrix_linear_mem_lem_1578 a h₀ m]
    simp only [mul_assoc]
  have linear_recurrence_eq_lem_476 : (mvpolyPolyMvpolyDef_106 ℂ K).det ≠ 0 := by
    rw [← matrix_eq_lem_1014 ofRealHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact ofReal_ne_zero.2 (left_ne_zero_of_mul ((det_mul _ _).symm.trans_ne pd.det_pos.ne'))
  have linear_recurrence_eq_lem_486 : (matrixMatrixDef_14 γ)ᵀ * mvpolyPolyMvpolyDef_106 ℂ K * matrixMatrixDef_14 γ = mvpolyPolyMvpolyDef_106 ℂ K := by
    rw [← hK, show mvpolyPolyMvpolyDef_106 ℂ _ = _ from map_sum (Rat.castHom ℂ).mapMatrix _ _, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => mvpoly_poly_coeff_eq_lem_76 fun x y => ?_
    have o := fun x => (matrix_linear_eq_zero_lem_806 (linear_recurrence_eq_lem_228 j x)).1
    have u : mvpolyPolyMvpolyDef_106 ℂ (core_arithmetic_eq_lem_154 e j) * mvpolyPolyMvpolyDef_106 ℂ (F j) * matrixMatrixDef_14 γ = mvpolyPolyMvpolyDef_106 ℂ (core_arithmetic_eq_lem_154 e j) * matrixMatrixDef_14 A * mvpolyPolyMvpolyDef_106 ℂ (F j) := by
      rw [eγ, Matrix.mul_assoc, Matrix.mul_sum]
      rw [Finset.sum_eq_single j (fun k _ o => ?_) (by simp)] <;> simp only [← Matrix.mul_assoc (mvpolyPolyMvpolyDef_106 ℂ (F j)), f2]
      exacts [by rw [if_pos trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc, linear_recurrence_eq_lem_836], by simp [o.symm]]
    change _ ⬝ᵥ (_ * mvpolyPolyMvpolyDef_106 ℂ _ * _) *ᵥ _ = _ ⬝ᵥ mvpolyPolyMvpolyDef_106 ℂ _ *ᵥ _
    rw [matrix_eq_lem_2100 _ (core_arithmetic_eq_lem_154 e j * F j), matrix_eq_lem_2100 _ (-J _ ℚ), ProjectiveVarieties.matrix_eq_lem_2386, show mvpolyPolyMvpolyDef_106 ℂ (-J (Fin g) ℚ) = -mvpolyPolyMvpolyDef_106 ℂ (J (Fin g) ℚ) from
      Matrix.ext fun _ _ => Rat.cast_neg _, ProjectiveVarieties.abs_lt_lem_526, matrix_eq_lem_2100, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc _ _ (matrixMatrixDef_14 γ), u]
    simp only [← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
    rw [matrix_linear_eq_lem_10736 e a matrix_linear_exists_lem_1506 (o _) (o _), matrix_linear_eq_lem_10736 e a matrix_linear_exists_lem_1506 (matrix_linear_eq_zero_lem_1390 h₀ h (o _)) (matrix_linear_eq_zero_lem_1390 h₀ h (o _)), ← (matrix_linear_iff_lem_548.1 h.2.1).matrix_linear_le_of_matrix_lem_2, S.complex_analytic_mem_lem_166 h.2.2.1 (matrix_linear_eq_zero_lem_256 (linear_recurrence_eq_lem_228 j x) (linear_recurrence_eq_lem_228 j y))]
  replace linear_recurrence_eq_lem_486 := congrArg det linear_recurrence_eq_lem_486
  rw [det_mul, det_mul, det_transpose, show (matrixMatrixDef_14 γ).det = γ.det from (ofRealHom.map_det _).symm] at linear_recurrence_eq_lem_486
  exact_mod_cast mul_left_cancel₀ linear_recurrence_eq_lem_476 (show _ * (γ.det ^ 2 : ℂ) = _ * 1 by linear_combination linear_recurrence_eq_lem_486)
end MixedShimuraBounds.ArtinGaloisNs78
