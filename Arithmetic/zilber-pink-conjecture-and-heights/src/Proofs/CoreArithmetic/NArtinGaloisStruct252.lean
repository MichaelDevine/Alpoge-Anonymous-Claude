import Proofs.MatrixLinear.MatrixLinearNs812NormExists136
import Proofs.MatrixLinear.ArtinGaloisNs2422Matrix478
import Proofs.CoreArithmetic.CoreArithmeticNs322PolynomialRingsRing
import Proofs.MatrixLinear.Count2AbelianHeightsNs112

set_option autoImplicit false
noncomputable section
namespace MixedShimura.N
open Matrix Complex PureShimura PureShimura.MatrixLinearNs806.MatrixLinearNs812
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 absDef_314 artinGaloisDef_132 matrixDef_792 matrixDef_106 toC)
open MatrixLinearNs2372.Count2.PolynomialRingsNs410 (matrixDef_724 matrix_eq_zero_lem_26 matrix_eq_lem_1538 matrix_abs_le_of_sum_lem)
variable {g : ℕ}

structure ArtinGaloisStruct252 (D : PolynomialRingsNs280) (π : ArtinGaloisNs1088 g → IsPolynomialRingsEqPred490 D.n ℝ) (n : ArtinGaloisNs1088 g →ₗ[ℂ] IsPolynomialRingsEqPred490 D.n ℂ) : Prop where
  mem : ∀ τ ∈ absDef_314 g, π τ ∈ D.X
  nil : ∀ S, ad D.L ℂ (n S) ^ 3 = 0
  add : ∀ S S', D.e2 (n (S + S')) = D.e2 (n S) * D.e2 (n S')
  tr : ∀ τ ∈ absDef_314 g, ∀ τ' ∈ absDef_314 g, D.SchemesCurvesNs116 (n (τ' - τ)) (π τ) (π τ')
  int : ∀ S : ArtinGaloisNs1088 g, S.IsSymm → (∀ i j, S i j ∈ (⊥ : Subring ℂ)) → ∀ i, n S i ∈ (⊥ : Subring ℂ)
  IsMvpolyPolyCardExistsPred10 : ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ τ, MatrixLinearNs2372.CombinatoricsGraphNs10 c τ → ‖n τ + (2 * I) • mvpoly_poly_eq_lem_10 (π τ)‖ ≤ C
  inj : ∀ τ ∈ absDef_314 g, ∀ S : ArtinGaloisNs1088 g, S.IsSymm → D.pm (π τ) *ᵥ n S = 0 → S = 0

theorem matrix_linear_eq_lem_5254 {c : ℝ} (hc : 0 < c) {τ : ArtinGaloisNs1088 g} (h : MatrixLinearNs2372.CombinatoricsGraphNs10 c τ) : MatrixLinearNs2372.Count2.AbelianHeightsNs112 (c * c) τ := fun m => by
  refine le_trans ?_ (h.2.2.2.1 m)
  rw [mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (h.2.1 a) (sq_nonneg _)) hc.le

def matrixMatrixDef_14 : Matrix (Fin g) (Fin g) ℝ →+* ArtinGaloisNs1088 g := ofRealHom.mapMatrix
theorem matrix_linear_eq_lem_7942 (τ : ArtinGaloisNs1088 g) : τ = matrixMatrixDef_14 (τ.map re) + I • matrixMatrixDef_14 (τ.map im) ∧ toC (artinGaloisDef_132 τ) = fromBlocks (matrixMatrixDef_14 (τ.map re) * matrixMatrixDef_14 (τ.map im)⁻¹)
    (-(matrixMatrixDef_14 (τ.map im) + matrixMatrixDef_14 (τ.map re) * matrixMatrixDef_14 (τ.map im)⁻¹ * matrixMatrixDef_14 (τ.map re))) (matrixMatrixDef_14 (τ.map im)⁻¹) (-(matrixMatrixDef_14 (τ.map im)⁻¹ * matrixMatrixDef_14 (τ.map re))) := by
  refine ⟨Matrix.ext fun i j => by simp [matrixMatrixDef_14, mul_comm I], ?_⟩
  simp only [← map_mul, ← map_add, ← map_neg]
  exact fromBlocks_map _ _ _ _ _
theorem matrix_linear_eq_lem_862 {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : toC (artinGaloisDef_132 τ) * matrixDef_106 τ = I • matrixDef_106 τ ∧ matrixDef_792 τ * toC (artinGaloisDef_132 τ) = -I • matrixDef_792 τ := by
  have u := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  have a := congrArg matrixMatrixDef_14 (mul_nonsing_inv _ u)
  have b := congrArg matrixMatrixDef_14 (nonsing_inv_mul _ u)
  obtain ⟨e, e'⟩ := matrix_linear_eq_lem_7942 τ
  rw [map_mul, map_one] at a b
  rw [e']
  generalize matrixMatrixDef_14 (τ.map re) = X, matrixMatrixDef_14 (τ.map im) = Y, matrixMatrixDef_14 (τ.map im)⁻¹ = Z at *
  subst e
  have s : ∀ (c : ℂ) (A B : ArtinGaloisNs1088 g), c • fromRows A B = fromRows (c • A) (c • B) ∧ c • fromCols A B = fromCols (c • A) (c • B) :=
    fun c A B => ⟨by ext (i | i) j <;> rfl, by ext i (j | j) <;> rfl⟩
  have a' : Y * (Z * X) = X := by rw [← mul_assoc, a, one_mul]
  rw [matrixDef_792, matrixDef_106, fromBlocks_mul_fromRows, fromCols_mul_fromBlocks, (s _ _ _).1, (s _ _ _).2]
  refine ⟨congrArg₂ _ ?_ ?_, congrArg₂ _ ?_ ?_⟩ <;>
    simp only [mul_add, add_mul, neg_mul, mul_neg, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, a, b, a', smul_add,
      smul_neg, smul_smul, I_mul_I, neg_smul, one_smul] <;> abel
theorem core_arithmetic_eq_lem_13044 (τ : ArtinGaloisNs1088 g) : matrixDef_106 τ * fromCols (0 : ArtinGaloisNs1088 g) (1 : ArtinGaloisNs1088 g) + fromRows (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g) * matrixDef_792 τ = 1 := by
  rw [matrixDef_792, matrixDef_106, fromRows_mul_fromCols, fromRows_mul_fromCols, fromBlocks_add]
  simp
theorem matrix_linear_eq_lem_3244 (τ S : ArtinGaloisNs1088 g) : matrixDef_724 S * matrixDef_106 τ = matrixDef_106 (τ + S) - matrixDef_106 τ ∧ matrixDef_792 τ * matrixDef_724 S = matrixDef_792 (τ - S) - matrixDef_792 τ ∧ matrixDef_792 τ * matrixDef_724 S * matrixDef_106 τ = S := by
  refine ⟨?_, ?_, ?_⟩
  · rw [matrix_eq_lem_1538, matrixDef_106, fromBlocks_mul_fromRows]
    ext (i | i) j <;> simp [matrixDef_106]
  · rw [matrix_eq_lem_1538, matrixDef_792, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp [matrixDef_792]
  · simp [matrix_eq_lem_1538, matrixDef_792, matrixDef_106, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
theorem matrix_eq_lem_314 {R : Type} [CommRing R] {S : Matrix (Fin g) (Fin g) R} (h : S.IsSymm) : MatrixLinearNs2372.PolynomialRingsNs660 (fromBlocks 0 S 0 0) := by
  simp [MatrixLinearNs2372.PolynomialRingsNs660, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, h.eq]

def matrix_norm_sum_eq_lem (p : Matrix (Fin g) (Fin g) ℝ × Matrix (Fin g) (Fin g) ℝ) : AbelianHeightsNs14 g ℂ :=
  fromBlocks (I • (matrixMatrixDef_14 p.1 * matrixMatrixDef_14 p.2)) (matrixMatrixDef_14 p.1 - I • (matrixMatrixDef_14 p.1 * matrixMatrixDef_14 p.2 * matrixMatrixDef_14 p.1)) (I • matrixMatrixDef_14 p.2) (-I • (matrixMatrixDef_14 p.2 * matrixMatrixDef_14 p.1))
theorem cont_eq_lem_138 : Continuous (matrix_norm_sum_eq_lem (g := g)) := by
  have r : Continuous (matrixMatrixDef_14 (g := g)) := continuous_id.matrix_map continuous_ofReal
  unfold matrix_norm_sum_eq_lem
  fun_prop

theorem nu_2 {D : PolynomialRingsNs280} {ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ} {π : ArtinGaloisNs1088 g → IsPolynomialRingsEqPred490 D.n ℝ} (s : MatrixLinearNs806.IsInjSumIffPred D ρ π) : ∃ n, ArtinGaloisStruct252 D π n := by
  obtain ⟨b, -, h⟩ := matrix_linear_exists_lem_520 s
  have j := h.lin_indep_inj_eq_lem_2 (R := ℂ)
  obtain ⟨l, hl⟩ := (core_arithmetic_le_lem_14 ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j)
  replace hl : ∀ x, l (core_arithmetic_le_lem_14 ℂ b x) = x := LinearMap.congr_fun hl
  obtain ⟨n, E, e0, e1, e2⟩ : ∃ (n : ArtinGaloisNs1088 g →ₗ[ℂ] IsPolynomialRingsEqPred490 D.n ℂ) (E : ArtinGaloisNs1088 g →ₗ[ℂ] AbelianHeightsNs14 g ℂ), (∀ S, core_arithmetic_le_lem_14 ℂ b (n S) = E S) ∧
      (∀ S S', E S * E S' = 0) ∧ ∀ S : ArtinGaloisNs1088 g, S.IsSymm → E S = matrixDef_724 S := by
    let σ : ArtinGaloisNs1088 g →ₗ[ℂ] ArtinGaloisNs1088 g := (2 : ℂ)⁻¹ • (LinearMap.id + (transposeLinearEquiv _ _ ℂ ℂ).toLinearMap)
    refine ⟨l ∘ₗ matrixDef_724 ∘ₗ σ, matrixDef_724 ∘ₗ σ, fun S => ?_, fun _ _ => matrix_eq_zero_lem_26 _ _, fun S u => congrArg matrixDef_724 ?_⟩
    · obtain ⟨x, e⟩ := h.matrix_linear_exists_lem_398 (A := matrixDef_724 (σ S)) (matrix_eq_lem_314 (S := (2 : ℂ)⁻¹ • (S + Sᵀ)) ((isSymm_add_transpose_self S).smul _))
      change core_arithmetic_le_lem_14 ℂ b (l (matrixDef_724 (σ S))) = matrixDef_724 (σ S)
      rw [← e, hl]
    · change (2 : ℂ)⁻¹ • (S + Sᵀ) = S
      rw [u.eq]
      module
  have matrix_linear_eq_lem_9940 : ∀ S S' (A : AbelianHeightsNs14 g ℂ), E S * (E S' * A) = 0 := fun S S' A => by rw [← mul_assoc, e1, zero_mul]
  have matrix_linear_eq_lem_662 : ∀ S x, core_arithmetic_le_lem_14 ℂ b (D.e2 (n S) *ᵥ x) = (1 + E S) * core_arithmetic_le_lem_14 ℂ b x * (1 - E S) := fun S x => by
    simp only [ArtinGaloisNs2422.matrix_linear_eq_lem_286, map_add, map_smul, h.matrix_linear_le_of_matrix_lem_2, e0, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, e1, matrix_linear_eq_lem_9940, mul_one, one_mul,
      mul_zero]
    module
  have matrix_linear_eq_lem_8308 : ∀ τ ∈ absDef_314 g, core_arithmetic_le_lem_14 ℂ b (mvpoly_poly_eq_lem_10 (π τ)) = (2 : ℂ)⁻¹ • toC (artinGaloisDef_132 τ) := fun τ t => by
    rw [h.artinGaloisDef_132 τ t, show mvpoly_poly_eq_lem_10 (π τ) = ofRealHom ∘ π τ from rfl, ← matrix_eq_lem_768]
    ext p q
    simp [toC]
  refine ⟨n, fun τ t => h.bij.1 t, fun S => norm_exists_lem_136 fun x => j ?_, fun S S' => norm_exists_lem_136 fun x => j ?_, fun τ t τ' t' => ⟨h.bij.1 t',
    N.CoreArithmeticNs322.core_arithmetic_eq_lem_25422 (j ?_)⟩, fun S u z i => ?_, fun c hc => ?_, fun τ t S u k => ?_⟩
  · simp only [pow_three, ← mulVec_mulVec, h.matrix_linear_le_of_matrix_lem_2, e0, mul_sub, sub_mul, mul_assoc, e1, matrix_linear_eq_lem_9940, mul_zero, zero_mul, zero_mulVec, map_zero,
      sub_self]
  · simp only [← mulVec_mulVec, matrix_linear_eq_lem_662, map_add E, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, e1, matrix_linear_eq_lem_9940, mul_one, one_mul, mul_zero]
    abel
  · obtain ⟨a1, a2⟩ := matrix_linear_eq_lem_862 t
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_eq_lem_862 t'
    have c1 : (1 - matrixDef_724 (τ' - τ)) * matrixDef_106 τ' = matrixDef_106 τ := by
      rw [sub_eq_add_neg 1, ← map_neg, Matrix.add_mul, (matrix_linear_eq_lem_3244 _ _).1]; simp
    have c2 : (1 + matrixDef_724 (τ' - τ)) * matrixDef_106 τ = matrixDef_106 τ' := by rw [Matrix.add_mul, (matrix_linear_eq_lem_3244 _ _).1]; simp
    have matrix_linear_eq_lem_12938 : matrixDef_792 τ' * (1 + matrixDef_724 (τ' - τ)) = matrixDef_792 τ := by rw [Matrix.mul_add, (matrix_linear_eq_lem_3244 _ _).2.1]; simp
    have combinatoricsGraphDef_634 : matrixDef_792 τ * (1 - matrixDef_724 (τ' - τ)) = matrixDef_792 τ' := by
      rw [sub_eq_add_neg 1, ← map_neg, Matrix.mul_add, (matrix_linear_eq_lem_3244 _ _).2.1]; simp
    rw [PolynomialRingsNs280.artinGaloisDef_152, h.matrix_linear_le_of_matrix_lem_2, map_smul, map_sub, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308 τ t, matrix_linear_eq_lem_8308 τ' t', e2 _ (t'.1.sub t.1), mul_smul_comm, smul_mul_assoc _ (_ * _), ← smul_sub]
    obtain ⟨V, hV⟩ : ∃ V, V = toC (artinGaloisDef_132 τ') - (1 + matrixDef_724 (τ' - τ)) * toC (artinGaloisDef_132 τ) * (1 - matrixDef_724 (τ' - τ)) := ⟨_, rfl⟩
    have d1 : V * matrixDef_106 τ' = 0 := by
      rw [hV, Matrix.sub_mul, Matrix.mul_assoc, c1, Matrix.mul_assoc, a1, Matrix.mul_smul, c2, mvpoly_poly_eq_lem_1986, sub_self]
    have d2 : matrixDef_792 τ' * V = 0 := by
      rw [hV, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, matrix_linear_eq_lem_12938, a2, Matrix.smul_mul, combinatoricsGraphDef_634, polynomial_rings_eq_lem_4406, sub_self]
    have d3 : toC (artinGaloisDef_132 τ') * V = I • V := by
      rw [← one_mul V, ← core_arithmetic_eq_lem_13044 τ', add_mul, Matrix.mul_assoc _ (matrixDef_792 τ'), d2, Matrix.mul_zero, add_zero, Matrix.mul_assoc,
        ← Matrix.mul_assoc (toC _), mvpoly_poly_eq_lem_1986, Matrix.smul_mul]
    have core_arithmetic_le_lem_3474 : V * toC (artinGaloisDef_132 τ') = -I • V := by
      rw [← mul_one V, ← core_arithmetic_eq_lem_13044 τ', mul_add, ← Matrix.mul_assoc V (matrixDef_106 τ'), d1, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc V,
        Matrix.mul_assoc _ (matrixDef_792 τ'), polynomial_rings_eq_lem_4406, Matrix.mul_smul]
    simp only [← hV, mul_smul_comm, smul_mul_assoc, d3, core_arithmetic_le_lem_3474]
    module
  · choose S' hS using fun p q => Subring.mem_bot.1 (z p q)
    obtain ⟨a, e⟩ := h.artin_galois_eq_of_matrix_lem _ (matrix_eq_lem_314 (S := of S') (IsSymm.ext fun p q => Int.cast_injective (α := ℂ)
      ((hS _ _).trans ((u.apply _ _).trans (hS _ _).symm))))
    refine Subring.mem_bot.2 ⟨a i, congrFun (j (a₁ := Int.castRingHom ℂ ∘ a) ?_) i⟩
    rw [e0, e2 _ u, ← matrix_eq_lem_768, e]
    ext (p | p) (q | q) <;> simp [matrix_eq_lem_1538, hS]
  · obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Fin g → Fin g → ℝ) 1).prod
      (isCompact_closedBall (0 : Fin g → Fin g → ℝ) (1 / (c * c)))).exists_bound_of_continuousOn
      (f := l ∘ matrix_norm_sum_eq_lem) (l.continuous_of_finiteDimensional.comp cont_eq_lem_138).continuousOn
    refine ⟨C, fun τ t => ?_⟩
    obtain ⟨Z, matrix_linear_mem_lem_1776, -, matrix_linear_mem_lem_616⟩ := matrix_abs_le_of_sum_lem (τ.map im) _ (mul_pos hc hc) (matrix_linear_eq_lem_5254 hc t)
    refine le_of_eq_of_le (congrArg _ ?_) (hC (τ.map re, Z) ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2
      fun p => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun q => (t.2.2.2.2 p q).trans (by norm_num)), mem_closedBall_zero_iff.2
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => matrix_linear_mem_lem_616 p q)⟩)
    rw [← hl (_ + _), map_add, map_smul, e0, e2 _ t.1.1, matrix_linear_eq_lem_8308 _ t.1, (matrix_linear_eq_lem_7942 τ).2, inv_eq_right_inv matrix_linear_mem_lem_1776, matrix_eq_lem_1538, smul_smul,
      fromBlocks_smul, fromBlocks_add, show 2 * I * 2⁻¹ = I by ring, zero_add, zero_add, zero_add]
    change _ = l (matrix_norm_sum_eq_lem (τ.map re, Z))
    rw [matrix_norm_sum_eq_lem]
    congr 2
    · conv_lhs => lhs; rw [(matrix_linear_eq_lem_7942 τ).1]
      module
    · module
  · obtain ⟨a1, a2⟩ := matrix_linear_eq_lem_862 t
    have f : ∀ x, matrixDef_792 τ * core_arithmetic_le_lem_14 ℂ b (D.artinGaloisDef_152 (π τ) *ᵥ x) * matrixDef_106 τ = -I • (matrixDef_792 τ * core_arithmetic_le_lem_14 ℂ b x * matrixDef_106 τ) := fun x => by
      rw [PolynomialRingsNs280.artinGaloisDef_152, h.matrix_linear_le_of_matrix_lem_2, matrix_linear_eq_lem_8308 τ t, Matrix.mul_sub, Matrix.sub_mul, smul_mul_assoc, mul_smul_comm, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_assoc, a2, ← Matrix.mul_assoc, Matrix.mul_assoc _ (toC _), a1,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul]
      module
    have := congrArg (fun x => matrixDef_792 τ * core_arithmetic_le_lem_14 ℂ b x * matrixDef_106 τ) k
    simp only [PolynomialRingsNs280.pm, pow_two, smul_mulVec, sub_mulVec, ← mulVec_mulVec, map_smul, map_sub, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sub, Matrix.sub_mul, f, e0, e2 S u, (matrix_linear_eq_lem_3244 τ S).2.2, map_zero, Matrix.mul_zero, Matrix.zero_mul, smul_smul,
      mul_neg, neg_mul, I_mul_I, neg_neg] at this
    rw [← this]
    module
end MixedShimura.N
