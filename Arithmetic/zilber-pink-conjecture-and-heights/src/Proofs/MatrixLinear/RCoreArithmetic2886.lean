import Proofs.MatrixLinear.RLinearRecurrenceEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.R
open Matrix Complex PureShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 matrixDef_106 toR combinatoricsGraphDef_32 matrixMatrixDef_80 PolynomialRingsNs660 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568)
open MatrixLinearNs2372.CoreArithmeticNs4000 (matrixMatrixDef_14)
open W (CombinatoricsGraphNs186 CoreArithmeticNs86 SchemesCurvesNs450 artin_galois_iff_lem_86 coreArithmeticDef_224 MatrixLinearReductionNs IsPolynomialRingsNeZeroPred IsMatrixMatrixExistsPred24)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2)
open MatrixLinearNs2372.MatrixLinearNs1854.T (matrix_eq_lem_2440 matrix_mem_lem_2 core_arithmetic_eq_lem_9436 up)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62 det_eq_lem_358 matrix_linear_le_lem_12 E computable_eq_lem_48)
open AbelianHeightsNs16 (matrix_norm_sum_eq_lem)
open W (IsMultiplicativeSpectrumPoint)
open PureShimura.CoreArithmeticNs3740.T (witt_subspace_eq_of_mvpoly_poly_lem)
variable {D : PolynomialRingsNs280} {g B : ℕ} {q : ℚ} {l : CoreArithmeticNs1920 D.n ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {x y v : IsPolynomialRingsEqPred490 D.n ℝ} {ξ : IsPolynomialRingsEqPred490 D.n ℂ}
  {σ : ArtinGaloisNs1088 g} {T : ℝ} {B₀ : MatrixLinearNs718 D.L D.y₀}
abbrev coreArithmeticDef_2886 {ι : Type} [Fintype ι] [DecidableEq ι] : Matrix ι ι ℤ →+* Matrix ι ι ℂ := MatrixLinearNs2372.CoreArithmeticNs4000.polynomial_rings_eq_of_matrix_lem_166

theorem matrix_mem_lem_258 (δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g) (h : σ ∈ absDef_314 g) : coreArithmeticDef_2886 δ.1 * matrixDef_106 σ = matrixDef_106 (MatrixLinearNs2372.arithmeticAction δ.1 σ) * MatrixLinearNs2372.den δ.1 σ := by
  rw [← fromBlocks_toBlocks (coreArithmeticDef_2886 δ.1), matrixDef_106, matrixDef_106, fromBlocks_mul_fromRows, fromRows_mul, MatrixLinearNs2372.arithmeticAction,
    nonsing_inv_mul_cancel_right _ _ (((abelian_heights_eq_lem_1568 g).2.1 δ).2 σ h).1.isUnit, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  rfl
theorem matrix_linear_eq_lem_8594 (h : σ ∈ absDef_314 g) : coreArithmeticDef_2384 (I • matrixMatrixDef_14 (artinGaloisDef_132 σ)) = matrixDef_106 σ * ((matrixDef_792 (IsPolynomialRingsExistsPred102 σ) * matrixDef_106 σ)⁻¹ * matrixDef_792 (IsPolynomialRingsExistsPred102 σ)) := by
  obtain ⟨j, -, a, b⟩ := norm_le_of_matrix_abs_lem_2 h
  have e : coreArithmeticDef_2384 (I • matrixMatrixDef_14 (artinGaloisDef_132 σ)) = (2 : ℂ)⁻¹ • (1 - I • matrixMatrixDef_14 (artinGaloisDef_132 σ)) := by rw [coreArithmeticDef_2384, smul_mul_smul_comm, j, I_mul_I, neg_smul_neg, one_smul]
  have k := matrix_eq_zero_lem_226 (τ := σ) (Y := coreArithmeticDef_2384 (I • matrixMatrixDef_14 (artinGaloisDef_132 σ))) (by
    rw [e, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, a, smul_smul, mul_neg, I_mul_I]; simp)
  have k' : matrixDef_792 (IsPolynomialRingsExistsPred102 σ) * coreArithmeticDef_2384 (I • matrixMatrixDef_14 (artinGaloisDef_132 σ)) = matrixDef_792 (IsPolynomialRingsExistsPred102 σ) := by
    rw [e, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, b, smul_smul, I_mul_I, Matrix.mul_one]; module
  rw [k, ← Matrix.mul_assoc] at k'
  nth_rw 2 [← k']
  rwa [nonsing_inv_mul_cancel_left _ _ (det_iff_lem_18 (IsPolynomialRingsExistsPred102 σ) σ ▸ det_norm_ne_zero_lem_2 h).isUnit]
section
variable (hB : IsFrame D.L D.y₀ D.y₀ B₀)
include hB
theorem matrix_det_eq_lem_250 {M : CoreArithmeticNs1920 D.n ℂ} (hx : x ∈ D.X) (a : N.MatrixLinearNs34 D M) (t : N.IsTensorLiouvilleMemPred2 D M x y) :
    ∃ u : Matrix (Fin (W.deriv_eq_zero_lem D)) (Fin (W.deriv_eq_zero_lem D)) ℂ, M * matrix_norm_sum_eq_lem D B₀ x = matrix_norm_sum_eq_lem D B₀ y * u ∧ u.det = D.detDef_26 M x := by
  have s := MatrixLinearNs642.MatrixLinearNs2792.matrix_linear_eq_lem_8126 hB
  have p := MatrixLinearNs642.MatrixLinearNs2792.matrix_linear_lt_lem_34 (D := MatrixLinearNs642.MatrixLinearNs2792.polynomial_rings_eq_of_matrix_lem_166 _) hB.2.1
  rw [← CombinatoricsGraphNs1064.P.matrix_eq_lem_994, ← CombinatoricsGraphNs1064.P.core_arithmetic_ne_zero_lem_494] at s p
  have e := congrArg (· * of B₀) (CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_1748 core_arithmetic_eq_lem_4782 core_arithmetic_mem_lem_478 hx a t)
  simp only [Matrix.mul_assoc, p] at e
  refine ⟨((of B₀)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * of B₀)⁻¹ * ((of B₀)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * (M * E D x * of B₀)), e.trans ?_, ?_⟩
  · rw [s]
    simp only [matrix_norm_sum_eq_lem, Matrix.mul_assoc]
  · rw [det_mul, ← det_eq_lem_358 hB, ← CombinatoricsGraphNs1064.P.det_norm_eq_lem_22, mul_left_comm, det_nonsing_inv_mul_det _ (MatrixLinearNs642.MatrixLinearNs2792.matrixMatrixDef_4 hB).isUnit, mul_one]
theorem det_ne_zero_lem_52 (hy : y ∈ D.X) : ((matrix_norm_sum_eq_lem D B₀ y)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * matrix_norm_sum_eq_lem D B₀ y).det ≠ 0 ∧
    D.mvpoly_poly_coeff_ne_zero_lem y = matrix_norm_sum_eq_lem D B₀ y * (((matrix_norm_sum_eq_lem D B₀ y)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * matrix_norm_sum_eq_lem D B₀ y)⁻¹ * ((matrix_norm_sum_eq_lem D B₀ y)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ)) := by
  obtain ⟨b, m, e, e'⟩ := val_exists_lem mvpoly_poly_coeff_le_lem_62 hy
  have f := ((matrix_linear_eq_lem_10916 _ D.L _ D.mem).2.2.2.2.2.2 b m).2.1 B₀ hB
  rw [e, ← e'] at f
  exact ⟨MatrixLinearNs642.MatrixLinearNs2792.matrixMatrixDef_4 f, AbelianHeightsNs16.matrix_linear_eq_of_matrix_lem_1234 (AbelianHeightsNs16.abs_mem_of_submodule_matrix_lem_4 matrix_linear_eq_lem_10916 hy) (matrix_linear_mem_lem_2604 hy) f.2.1 f.2.2⟩
theorem det_eq_lem_202 (x y : IsPolynomialRingsEqPred490 D.n ℝ) :
    D.detDef_26 (tensorKronecker D y) x * ((of B₀)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * of B₀).det = ((matrix_norm_sum_eq_lem D B₀ y)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * matrix_norm_sum_eq_lem D B₀ x).det := by
  rw [A.core_arithmetic_eq_lem_14928, CombinatoricsGraphNs1064.P.det_norm_eq_lem_22, det_eq_lem_358 hB, matrix_norm_sum_eq_lem, matrix_norm_sum_eq_lem, conjTranspose_mul, Matrix.mul_assoc _ _ (matrix_linear_mem_lem_2370 D.L ℂ), ← prod_lt_lem_50]
  simp only [Matrix.mul_assoc]
end
variable (l τ B₀) in
def MatrixLinearNs2040 (p b : ℕ) (𝒥 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (C : ℂ) : Prop := C ≠ 0 ∧ ∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), 𝒥 x ≠ 0 ∧ ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l),
  𝒥 x * star (𝒥 y) * ((matrix_norm_sum_eq_lem D B₀ y)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * matrix_norm_sum_eq_lem D B₀ x).det ^ p = C * (matrixDef_792 (IsPolynomialRingsExistsPred102 (τ y)) * matrixDef_106 (τ x)).det ^ b
section
variable (h : ConvexMeasureNs1758 D l r τ B q) (hB : IsFrame D.L D.y₀ D.y₀ B₀) {𝒥 : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {p b : ℕ}
include h hB
theorem matrix_linear_exists_of_det_norm_lem (k : ArtinGaloisStruct496) {C : ℝ} (a : D.ComplexAnalyticNs154 𝒥) (C0 : 0 < C) (e : ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ‖𝒥 y‖ ^ 2 * matrixMatrixDef_4 D y ^ p = C * ((τ y).map im).det ^ b) :
    ∃ C, MatrixLinearNs2040 l τ B₀ p b 𝒥 C := by
  refine ⟨C * ((of B₀)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * of B₀).det ^ p / ((2 * I) ^ g) ^ b, by simp [C0.ne', MatrixLinearNs642.MatrixLinearNs2792.matrixMatrixDef_4 hB],
    fun x hx => ⟨mvpoly_poly_matrix_exists_lem_12 h C0 e hx, fun y hy => ?_⟩⟩
  rw [← det_eq_lem_202 hB, det_iff_lem_18, div_mul_eq_mul_div, eq_div_iff (by simp)]
  linear_combination ((of B₀)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * of B₀).det ^ p * matrix_linear_eq_of_mvpoly_poly_lem_274 h k a C0 e hx hy
theorem MatrixLinearNs2040.ext {C : ℂ} (P : MatrixLinearNs2040 l τ B₀ p b 𝒥 C) (hx : x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (hy : y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l)) (f : artin_galois_eq_lem_88 l *ᵥ ξ = ξ) (m : D.pm x *ᵥ ξ = ξ) :
    𝒥 x * star (𝒥 y) * ((matrix_norm_sum_eq_lem D B₀ y)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * (D.e2 ξ * matrix_norm_sum_eq_lem D B₀ x)).det ^ p =
      C * (matrixDef_792 (IsPolynomialRingsExistsPred102 (τ y)) * ((1 + IsMatrixDetNeZeroPred8 r ξ) * matrixDef_106 (τ x))).det ^ b := by
  refine ext1 h hx f m (F := fun ξ => 𝒥 x * star (𝒥 y) * ((matrix_norm_sum_eq_lem D B₀ y)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * (D.e2 ξ * matrix_norm_sum_eq_lem D B₀ x)).det ^ p)
    (G := fun ξ => C * (matrixDef_792 (IsPolynomialRingsExistsPred102 (τ y)) * ((1 + IsMatrixDetNeZeroPred8 r ξ) * matrixDef_106 (τ x))).det ^ b)
    (((diff_det_eq_of_matrix_lem_12 fun i j => ?_).pow p).const_mul _) (((diff_det_eq_of_matrix_lem_12 fun i j => ?_).pow b).const_mul _) fun z hz => ?_
  · simp only [PolynomialRingsNs280.e2, ad, sq, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  · simp only [IsMatrixDetNeZeroPred8, Fintype.linearCombination_apply, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  obtain ⟨c1, c2, -⟩ := ((core_arithmetic_eq_lem_4782 D).1 x hx.1).2 z hz.1
  obtain ⟨u, u1, -⟩ := matrix_det_eq_lem_250 hB hx.1 ((core_arithmetic_mem_lem_478 D).1 _ (((core_arithmetic_mem_lem_478 D).2.2 x hx.1).2.1 _ c1)) c2
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38⟩ := polynomial_rings_eq_lem_5700 h hz hx
  obtain ⟨matrixLinearDef_936, g1⟩ := det_ne_zero_lem_52 hB hx.1
  have core_arithmetic_eq_lem_20322 : ((matrix_norm_sum_eq_lem D B₀ x)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * matrix_norm_sum_eq_lem D B₀ z).det * u.det = ((matrix_norm_sum_eq_lem D B₀ x)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * matrix_norm_sum_eq_lem D B₀ x).det := by
    rw [← det_mul, Matrix.mul_assoc, ← u1, ← det_eq_of_matrix_lem_252 matrixLinearDef_936 g1, CombinatoricsGraphNs1064.P.poly_prop_of_coeff_lem_4 hx.1 c1, CombinatoricsGraphNs1064.P.matrix_linear_eq_lem_7698 hx.1, add_sub_cancel, det_one, one_mul]
  replace complexAnalyticDef_38 := congrArg det complexAnalyticDef_38
  have a1 := (P.2 z hz).2 x hx
  have a2 := (P.2 x hx).2 x hx
  rw [det_mul, ← det_iff_lem_18, ← det_iff_lem_18] at complexAnalyticDef_38
  rw [← complexAnalyticDef_38, mul_pow, ← mul_assoc, ← a1, ← core_arithmetic_eq_lem_20322, mul_pow] at a2
  simp only [u1, abelianHeightsDef_260, ← Matrix.mul_assoc, det_mul, mul_pow]
  refine mul_right_cancel₀ (mul_ne_zero (star_ne_zero.2 (P.2 x hx).1) (pow_ne_zero p (left_ne_zero_of_mul (core_arithmetic_eq_lem_20322 ▸ matrixLinearDef_936)))) ?_
  linear_combination star (𝒥 y) * ((matrix_norm_sum_eq_lem D B₀ y)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * matrix_norm_sum_eq_lem D B₀ z).det ^ p * a2 +
    star (𝒥 x) * ((matrix_norm_sum_eq_lem D B₀ x)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * matrix_norm_sum_eq_lem D B₀ z).det ^ p * W.det ^ b * (P.2 z hz).2 y hy
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem matrix_eq_lem_690 (S : Subring ℂ) (A : Matrix ι ι ℤ) : ComplexAnalyticNs196 S (coreArithmeticDef_2886 A) := fun _ _ => intCast_mem S _
def CoreArithmeticNs3798 (T : ℝ) (P P' : Matrix ι ι ℤ) (H : Matrix ι ι ℂ) : Prop := ComplexAnalyticNs196 sum_iff_lem.toSubring H ∧
  ∃ d : ℕ, 0 < d ∧ d ≤ T ∧ MatrixLinearNs206 T 1 ((d : ℂ) • (coreArithmeticDef_2886 P' * H * coreArithmeticDef_2886 P))
end
theorem matrix_linear_eq_lem_3320 (sp : IsSubmoduleLogAbsExistsPred) (n : ℕ) : ∃ c : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
    (P P' : Matrix ι ι ℤ) (T : ℝ), Fintype.card ι ≤ n → 2 ≤ T → P * P' = 1 → Q.PosDef → A ^ 3 = -A → A ∈ Submodule.span ℝ (matrixMatrixDef_80 '' U) →
    (∀ u ∈ U, (∀ i j, |((P' * u * P) i j : ℝ)| ≤ T) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧ (matrixMatrixDef_80 u)ᵀ * Q = -(Q * matrixMatrixDef_80 u)) →
    CoreArithmeticNs3798 (T ^ c) P P' (I • matrixMatrixDef_14 A) := by
  obtain ⟨c₀, sp⟩ := deriv_norm_eventually_lem sp n
  refine ⟨3 * c₀ + 3, fun ι _ _ Q A U P P' T n1 t e hQ hA hs hU => ?_⟩
  obtain ⟨c, c1, sp⟩ := sp _ n1
  let ε := (Fintype.equivFin ι).symm
  have e' : matrixMatrixDef_80 P * matrixMatrixDef_80 P' = 1 := by rw [← matrix_eq_lem_2440, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have k : ∀ u : Matrix ι ι ℤ, matrixMatrixDef_80 ((P' * u * P).submatrix ε ε) = (matrixMatrixDef_80 P' * matrixMatrixDef_80 u * matrixMatrixDef_80 P).submatrix ε ε := fun u => by
    rw [← matrix_eq_lem_2440, ← matrix_eq_lem_2440]; rfl
  have matrix_linear_eq_lem_8260 : ∀ {X Y : Matrix ι ι ℝ}, X = -Y → X.submatrix ε ε = -Y.submatrix ε ε := fun h => h ▸ rfl
  have T1 := (Nat.floor_le (zero_le_two.trans t)).trans_eq (pow_one T).symm
  obtain ⟨d, d0, d1, d2⟩ := sp (((matrixMatrixDef_80 P)ᴴ * Q * matrixMatrixDef_80 P).submatrix ε ε) ((matrixMatrixDef_80 P' * A * matrixMatrixDef_80 P).submatrix ε ε)
    ((fun u => (P' * u * P).submatrix ε ε) '' U) ⌊T⌋₊ ((hQ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      (IsUnit.of_mul_eq_one _ e'))).submatrix ε.injective) (by
      rw [pow_three, submatrix_mul_equiv, submatrix_mul_equiv]
      refine matrix_linear_eq_lem_8260 ?_
      linear_combination (norm := noncomm_ring) matrixMatrixDef_80 P' * (hA + A * e' * A * matrixMatrixDef_80 P * matrixMatrixDef_80 P' * A + A * A * e' * A) * matrixMatrixDef_80 P)
    (Submodule.mem_comap (f := (reindexLinearEquiv ℝ ℝ ε.symm ε.symm).toLinearMap ∘ₗ LinearMap.mulRight ℝ (matrixMatrixDef_80 P) ∘ₗ
      LinearMap.mulLeft ℝ (matrixMatrixDef_80 P')).1 (Submodule.span_le.2 (by
        rintro _ ⟨u, m, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨u, m, rfl⟩, k u⟩) hs)) (by
      rintro _ ⟨u, m, rfl⟩
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · rw [Int.natCast_floor_eq_floor (zero_le_two.trans t), Int.le_floor, Int.cast_abs]
        exact (hU u m).1 _ _
      · rintro _ ⟨u', m', rfl⟩
        rw [submatrix_mul_equiv, submatrix_mul_equiv]
        congr 1
        linear_combination (norm := noncomm_ring) P' * ((hU u m).2.1 u' m' + u * e * u' - u' * e * u) * P
      · have e2 := congrArg transpose e'
        rw [transpose_mul, transpose_one] at e2
        rw [k, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_eq_transpose_of_trivial, transpose_mul,
          transpose_mul]
        refine matrix_linear_eq_lem_8260 ?_
        linear_combination (norm := noncomm_ring) (matrixMatrixDef_80 P)ᵀ * ((hU u m).2.2 + (matrixMatrixDef_80 u)ᵀ * e2 * Q + Q * e' * matrixMatrixDef_80 u) * matrixMatrixDef_80 P)
  have linear_recurrence_eq_lem_500 : ∀ i j, (coreArithmeticDef_2886 P' * I • matrixMatrixDef_14 A * coreArithmeticDef_2886 P) i j = I * (matrixMatrixDef_80 P' * A * matrixMatrixDef_80 P).submatrix ε ε (ε.symm i) (ε.symm j) := fun i j => by
    rw [submatrix_apply, ε.apply_symm_apply, ε.apply_symm_apply, mul_smul_comm, smul_mul_assoc, ← MatrixLinearNs2372.CoreArithmeticNs4000.matrix_eq_lem_2388, ← MatrixLinearNs2372.CoreArithmeticNs4000.matrix_eq_lem_2388,
      ← map_mul, ← map_mul]
    rfl
  refine ⟨?_, d, d0, le_trans (by exact_mod_cast d1) ((up t (Nat.cast_nonneg _) T1 c).trans (computable_le_lem_16 t (by omega))), fun i j => ?_⟩
  · convert ((matrix_eq_lem_690 _ P).mul (show ComplexAnalyticNs196 sum_iff_lem.toSubring _ from fun i j => (linear_recurrence_eq_lem_500 i j).symm ▸ matrix_linear_eq_zero_lem_558 (d2 _ _).2)).mul (matrix_eq_lem_690 _ P') using 1
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (coreArithmeticDef_2886 P), ← map_mul, e, map_one, one_mul, mul_one]
  · rw [Matrix.smul_apply, linear_recurrence_eq_lem_500, pow_one]
    exact W.MatrixLinearNs852.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((witt_subspace_eq_of_mvpoly_poly_lem _ _ t).trans (computable_le_lem_16 t (by omega))))
theorem mvpolyPolySuppDef_10 (hy : y ∈ D.X) (cs : ∀ v w, (v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ w) ^ 2 ≤ euclid_norm_eq_lem_8 D y v * euclid_norm_eq_lem_8 D y w) {P : matrixLinearDef_768 D.n} (t : 2 ≤ T) (t1 : D.n ≤ T) {k : ℕ}
    (hP : ∀ i, euclid_norm_eq_lem_8 D y (card_iff_lem_18 (P.1ᵀ i)) ≤ T ^ k) {w : IsPolynomialRingsEqPred490 D.n ℤ} (hw : euclid_norm_eq_lem_8 D y (card_iff_lem_18 w) ≤ T ^ k) (i : Fin D.n) :
    |((P⁻¹.1 *ᵥ w) i : ℝ)| ≤ T ^ (D.n + k * D.n) := by
  have d0 : (P.1ᵀ * (matrix_linear_mem_lem_2370 D.L ℤ * P.1)).det ≠ 0 := by
    have := (isUnit_iff_isUnit_det _).1 P.isUnit |>.ne_zero
    rw [det_mul, det_mul, det_transpose]
    exact mul_ne_zero this (mul_ne_zero (fun z => det_ne_zero_lem_14 (R := ℝ) D.mem (((Int.castRingHom ℝ).map_det (matrix_linear_mem_lem_2370 D.L ℤ)).symm.trans
      (by rw [z, map_zero]))) this)
  have e := congrFun (cramer_eq_adjugate_mulVec (P.1ᵀ * (matrix_linear_mem_lem_2370 D.L ℤ * P.1)) ((P.1ᵀ * (matrix_linear_mem_lem_2370 D.L ℤ * P.1)) *ᵥ P⁻¹.1 *ᵥ w)) i
  rw [mulVec_mulVec _ (adjugate _), adjugate_mul, smul_mulVec, one_mulVec, mulVec_mulVec, mul_assoc, mul_assoc, Units.mul_inv, mul_one,
    ← mulVec_mulVec, cramer_apply, Pi.smul_apply, smul_eq_mul] at e
  have b := det_le (abv := AbsoluteValue.abs) (x := T ^ k) (A := (((P.1ᵀ * (matrix_linear_mem_lem_2370 D.L ℤ * P.1)).updateCol i
    (P.1ᵀ *ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ w)).map (Int.cast : ℤ → ℝ))) fun a b => by
      rw [map_apply, updateCol_apply]
      split_ifs
      exacts [abs_le_lem_1710 t ((matrix_linear_eq_lem_9642 (P.1ᵀ a) w ▸ cs _ _ :).trans (matrix_linear_le_lem_98 t (hP a) hw (core_arithmetic_le_lem_3396 hy _))),
        abs_le_lem_1710 t ((matrix_linear_eq_lem_9642 (P.1ᵀ a) (P.1ᵀ b) ▸ cs _ _ :).trans (matrix_linear_le_lem_98 t (hP a) (hP b) (core_arithmetic_le_lem_3396 hy _)))]
  rw [← Int.cast_det, e, AbsoluteValue.abs_apply, Int.cast_mul, abs_mul, Fintype.card_fin, nsmul_eq_mul, ← pow_mul] at b
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs d0)).trans (b.trans (matrix_linear_le_lem_98 t (le_trans
    (by exact_mod_cast Nat.factorial_le_pow D.n) (pow_le_pow_left₀ (Nat.cast_nonneg _) t1 _)) le_rfl (by positivity)))
theorem WittSubspaceNs580.mono {P : matrixLinearDef_768 D.n} {δ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g} (h : WittSubspaceNs580 D τ y T P δ) (t : 0 < T) {T' : ℝ} (k : T ≤ T') : WittSubspaceNs580 D τ y T' P δ :=
  ⟨fun i => (h.hP i).trans k, fun i j => (h.matrix_eq_zero_lem_168 i j).trans k, fun A s i j => (h.hA A s i j).trans
    (mul_le_mul_of_nonneg_right k (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h.hA A s i j)) t))⟩
theorem polynomial_rings_eq_lem_4332 (matrix_linear_exists_lem_470 : MatrixLinearNs2372.IsArtinGaloisExistsPred504) (nu : CoreArithmeticNs938) (core_arithmetic_eq_lem_10620 : IsConvexMeasureExistsPred44) (mvpolyPolyDef_976 : CardStruct10) (sp : IsSubmoduleLogAbsExistsPred) : ConvexMeasureStruct96 fun c q D _ l r τ B => ∃ m V R, MatrixLinearNs2588 l r m V R ∧
    ∀ (Z : ℕ) (T : ℝ), (B + Z + 2) ^ c ≤ T → (2 ≤ T ∧ m ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), IsMultiplicativeSpectrumPoint D Z y → ∃ P δ, WittSubspaceNs580 D τ y T P δ ∧
      CoreArithmeticNs3798 T P.1 P⁻¹.1 (IsPolyCoeffNatDegNeZeroPred D.L (mvpoly_poly_eq_lem_10 y)) ∧ CoreArithmeticNs3798 T δ⁻¹.1 δ.1 (I • matrixMatrixDef_14 (artinGaloisDef_132 (τ y))) := fun n g q => by
  obtain ⟨c, idealDef_134⟩ := idealDef_134 matrix_linear_exists_lem_470 core_arithmetic_eq_lem_10620 n g q
  obtain ⟨c', tr⟩ := tor nu mvpolyPolyDef_976 n
  obtain ⟨c₁, sp⟩ := matrix_linear_eq_lem_3320 sp (n + (g + g))
  obtain ⟨_, -, nu⟩ := nu n
  refine ⟨c * ((n + (c' + 1) * n + (c' + 2)) * c₁ + 1), fun D l r τ B n1 s1 linear_recurrence_eq_lem_486 h => ?_⟩
  obtain ⟨m, V, R, z, idealDef_134⟩ := idealDef_134 D l r τ B n1 s1 linear_recurrence_eq_lem_486 h
  refine ⟨m, V, R, z, fun Z T' l' => ?_⟩
  obtain ⟨⟨t, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩, idealDef_134⟩ := idealDef_134 Z
  rw [pow_mul] at l'
  generalize ((B : ℝ) + Z + 2) ^ c = T at *
  have l1 := (le_self_pow₀ (one_le_two.trans t) (Nat.add_one_ne_zero _)).trans l'
  have sqrtNormIntegralDef := (pow_mul _ _ _).ge.trans ((computable_le_lem_16 t (Nat.le_succ _)).trans l')
  have t' := t.trans (le_self_pow₀ (one_le_two.trans t) (n := n + (c' + 1) * n + (c' + 2)) (by omega))
  have mvpolyPolyDef_182 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P P' : Matrix ι ι ℤ} {H}, CoreArithmeticNs3798 ((T ^ (n + (c' + 1) * n + (c' + 2))) ^ c₁) P P' H →
      CoreArithmeticNs3798 T' P P' H := fun ⟨a, d, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ => ⟨a, d, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406.trans sqrtNormIntegralDef, fun i j => W.MatrixLinearNs852.mono (polynomial_rings_eq_lem_3516 i j) (by rwa [pow_one, pow_one])⟩
  refine ⟨⟨t.trans l1, t2.trans l1, matrix_linear_lt_lem_352.trans l1⟩, fun y hy s => ?_⟩
  obtain ⟨P, δ, idealDef_134⟩ := idealDef_134 y hy s.1
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 matrix_linear_le_lem_2088 idealDef_134.hP
  obtain ⟨U', u1, core_arithmetic_eq_lem_20322⟩ := submodule_le_lem_72 h z hy u t t2 matrix_linear_lt_lem_352
  obtain ⟨mvpolyPolyDef_950, -, core_arithmetic_eq_lem_9840, -⟩ := (matrix_linear_eq_lem_7998 g).1 _ (sumDef_8 h hy)
  have cs := (nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2
  refine ⟨P, δ, idealDef_134.mono (by linarith) l1, ?_, mvpolyPolyDef_182 (sp _ _ _ U' _ _ _ (by simp) t' (MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_eq_lem_44 δ) core_arithmetic_eq_lem_9840
    (by rw [pow_three, mvpolyPolyDef_950, mul_neg_one]) u1 fun A a => ⟨fun i j => ?_, (core_arithmetic_eq_lem_20322 A a).2.2.2, ?_⟩)⟩
  · rw [IsPolyCoeffNatDegNeZeroPred, matrix_eq_lem_400]
    refine mvpolyPolyDef_182 (sp _ _ _ (ad D.L ℤ '' U) _ _ _ (by simp; omega) t' P.mul_inv (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 hy.1)) (matrix_linear_mem_lem_2604 hy.1).1
      (Submodule.mem_comap (f := matrixDef_478 D.L ℝ).1 (Submodule.span_le.2 ?_ u.1)) ?_)
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (matrix_sum_eq_lem_24 a).symm⟩
    rintro _ ⟨a, m, rfl⟩
    obtain ⟨-, a2, a3, polynomial_rings_le_lem_1128⟩ := u.2 a m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [mul_assoc]
      refine (mvpolyPolySuppDef_10 hy.1 (fun v w => (cs v w).2) t t1 (k := c' + 1) (fun i => (idealDef_134.hP i).trans (le_self_pow₀ (one_le_two.trans t)
        (by omega))) (w := ad D.L ℤ a *ᵥ P.1ᵀ j) ?_ i).trans (computable_le_lem_16 t (by nlinarith))
      rw [submodule_abs_exists_lem_46, show (ad D.L ℤ a).map _ = _ from (matrix_sum_eq_lem_24 a).symm]
      exact (cs _ _).1.trans (matrix_linear_le_lem_98 t a3 ((idealDef_134.hP j).trans_eq (pow_one T).symm) (core_arithmetic_le_lem_3396 hy.1 _))
    · rintro _ ⟨a', m', rfl⟩
      exact matrix_eq_lem_2382 (by rw [matrix_eq_lem_2440, matrix_eq_lem_2440, ← matrix_sum_eq_lem_24, ← matrix_sum_eq_lem_24, ← sub_eq_zero, ← matrix_linear_eq_lem_4996, polynomial_rings_le_lem_1128 a' m', sum_eq_zero_lem_176])
    · have := matrix_linear_eq_lem_4996 (L := D.L) y (card_iff_lem_18 a)
      rw [a2, sum_eq_zero_lem_176] at this
      rw [← matrix_sum_eq_lem_24, PureShimura.L.matrixMatrixDef_250, matrixDef_210]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (matrix_linear_mem_lem_2370 D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        matrix_linear_eq_lem_290 (L := D.L) (card_iff_lem_18 a) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have := idealDef_134.hA _ (core_arithmetic_eq_lem_20322 A a).1 i j
    rw [← matrix_eq_lem_2440, ← matrix_eq_lem_2440, matrix_linear_eq_lem_6066 (sumDef_8 h hy) (core_arithmetic_eq_lem_20322 A a).1 (core_arithmetic_eq_lem_20322 A a).2.1] at this
    exact abs_le_lem_1710 t (this.trans ((mul_le_mul_of_nonneg_left (core_arithmetic_eq_lem_20322 A a).2.2.1 (by linarith)).trans ((pow_succ' _ _).ge.trans (computable_le_lem_16 t (by omega)))))
  · have : _ = _ := (core_arithmetic_eq_lem_20322 A a).1
    rw [MatrixLinearNs2372.matrixMatrixDef_250]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * artinGaloisDef_132 (τ y) - J (Fin g) ℝ * (core_arithmetic_eq_lem_20322 A a).2.1
theorem artin_galois_eq_lem_5126 (mvpolyPolyDef_720 : IsMatrixLinearExistsPred208) (combinatoricsGraphDef_234 : IsMatrixLinearExistsPred504) : ConvexMeasureStruct96 fun c _ D _ l _ _ B => ∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ∃ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), ∃ Z ≤ (B + 2) ^ c, IsMultiplicativeSpectrumPoint D Z x :=
  fun n g q => by
  obtain ⟨c, mvpolyPolyDef_720⟩ := mvpolyPolyDef_720 n
  obtain ⟨c', combinatoricsGraphDef_234⟩ := combinatoricsGraphDef_234 n
  refine ⟨(2 * c + 3) * c', fun D l r τ B n1 s1 linear_recurrence_eq_lem_486 h y hy => ?_⟩
  obtain ⟨y, hy, IsConvexMeasureExistsPred82, -⟩ := mvpolyPolyDef_720 D B n1 s1 linear_recurrence_eq_lem_486 B l y h.inv.1 h.inv.2.2.1 hy
  obtain ⟨x, s, -, f⟩ := combinatoricsGraphDef_234 D B n1 s1 linear_recurrence_eq_lem_486 ((B + B + 2) ^ c + B) (fun _ => l) y (by positivity)
    (fun _ => ⟨h.inv.1, h.inv.2.2.1.imp fun _ k => ⟨k.1, k.2.1.trans (by omega), k.2.2⟩, hy.2⟩)
    ⟨IsConvexMeasureExistsPred82.1, fun a n => (IsConvexMeasureExistsPred82.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (core_arithmetic_le_lem_3396 IsConvexMeasureExistsPred82.1 _))⟩
  refine ⟨x, ⟨s.1.1, f 0⟩, _, ?_, s⟩
  rw [pow_mul, pow_add, pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  have := Nat.pow_le_pow_left (show B + B + 2 ≤ (B + 2) ^ 2 by nlinarith) c
  have := Nat.one_le_pow c ((B + 2) ^ 2) (by positivity)
  nlinarith [Nat.zero_le (B ^ 3 * ((B + 2) ^ 2) ^ c), Nat.zero_le (B ^ 2 * ((B + 2) ^ 2) ^ c)]

end PureShimura.CoreArithmeticNs3740.R
