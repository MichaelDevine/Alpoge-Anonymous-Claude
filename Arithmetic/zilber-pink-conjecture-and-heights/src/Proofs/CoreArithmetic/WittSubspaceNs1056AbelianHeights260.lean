import Proofs.MatrixLinear.LieMatrixLinearLe
import Proofs.MatrixLinear.MatrixLinearNs2296Cone2
import Proofs.CoreArithmetic.WittSubspaceNs304CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ComplexAnalyticNs6.WittSubspaceNs1056
open Matrix Complex MatrixLinearNs642.B

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {E W : V →ₗ[ℂ] V} {s : ℂ} (hs : s * s = -1)
  (h3 : ∀ x, E (E (E x)) = -E x) (hw : ∀ x, E (W x) = W (E x) + s • W x)
include hs h3 hw

lemma abelianHeightsDef_260 (x : V) : W (E (E x)) = -(s • W (E x)) := by
  have := h3 (W x)
  simp only [hw, map_add, map_smul] at this
  rw [h3 x, map_neg] at this
  linear_combination (norm := module) (-s / 3) • this + hs • (W (E (E x)) + s • W (E x) + (s * s / 3) • W x)
lemma complexAnalyticDef_38 (x : V) : W (W (E x)) = -(s • W (W x)) := by
  have a := abelianHeightsDef_260 hs h3 hw (W x)
  have b := congrArg W (abelianHeightsDef_260 hs h3 hw x)
  simp only [hw, map_add, map_smul, map_neg] at a b
  linear_combination (norm := module) (-s / 2) • (a - b) + hs • (W (W (E x)) + s • W (W x))
lemma complexAnalyticDef_128 (x : V) : W (W (W x)) = 0 := by
  have a := complexAnalyticDef_38 hs h3 hw (W x)
  have b := congrArg W (complexAnalyticDef_38 hs h3 hw x)
  simp only [hw, map_add, map_smul, map_neg] at a b
  linear_combination (norm := module) (-s) • (a - b) + hs • W (W (W x))
lemma complexAnalyticDef_66 {x : V} (h : E (E x) = s • E x) : W (E x) = 0 := by
  have a := abelianHeightsDef_260 hs h3 hw x
  rw [h, map_smul] at a
  linear_combination (norm := module) (-s / 2) • a + hs • W (E x)
lemma polynomial_rings_lt_lem_158 {x : V} (h : E x = s • x) : W x = 0 := by
  have a := complexAnalyticDef_66 hs h3 hw (x := x) (by conv_lhs => rw [h, map_smul])
  rw [h, map_smul] at a
  linear_combination (norm := module) (-s) • a + hs • W x
lemma linear_recurrence_eq_lem_486 {x : V} (h : E x - s • x = W x) : E x = s • x := by
  have a : E (E (W x)) = s • E (W x) := by
    simp only [hw, map_add, map_smul, abelianHeightsDef_260 hs h3 hw x]
    module
  simp only [← h, map_sub, map_smul, h3] at a
  have b : E (E x) = s • E x := by
    linear_combination (norm := module) (s / 2) • a + hs • (E (E x) - (s / 2) • E x)
  have d := hw x
  rw [complexAnalyticDef_66 hs h3 hw b, ← h, map_sub, map_smul, b] at d
  linear_combination (norm := module) s • d + hs • (E x - s • x)
lemma linear_recurrence_eq_lem_500 {x : V} (h : E x + s • x = W x) (b : E (E x) = s • E x) : x = 0 := by
  have d := hw x
  rw [complexAnalyticDef_66 hs h3 hw b, ← h, map_add, map_smul, b] at d
  have e : E x = s • x := by linear_combination (norm := module) (-s) • d + hs • (E x - s • x)
  rw [polynomial_rings_lt_lem_158 hs h3 hw e, e] at h
  linear_combination (norm := module) (-s / 2) • h + hs • x
end

lemma norm_sum_le_lem {κ : Type} [Fintype κ] [DecidableEq κ] {E A : Matrix κ κ ℝ} (h3 : E ^ 3 = -E)
    (h : E * (E * A - A * E) - (E * A - A * E) * E = -A) : (1 + (2 : ℝ) • E ^ 2) * A = -(A * (1 + (2 : ℝ) • E ^ 2)) := by
  have e1 : E * A * E + (E * (E * A * E) * E + E * (E * A * E) * E) = 0 :=
    calc _ = E ^ 3 * A * E + E * A * E ^ 3 + E * A * E - E * (E * (E * A - A * E) - (E * A - A * E) * E) * E := by
          noncomm_ring
      _ = 0 := by rw [h, h3]; noncomm_ring
  have e2 : E * (E * A * E) * E + (E * A * E + E * A * E) = 0 :=
    calc _ = E * (E * A * E) * E + (E ^ 3 * A * E ^ 3 + E ^ 3 * A * E ^ 3) := by rw [h3]; noncomm_ring
      _ = E * (E * A * E + (E * (E * A * E) * E + E * (E * A * E) * E)) * E := by noncomm_ring
      _ = 0 := by rw [e1, mul_zero, zero_mul]
  have matrix_linear_eq_lem_9940 : E * A * E = 0 := by linear_combination (norm := module) (2 / 3 : ℝ) • e2 - (1 / 3 : ℝ) • e1
  simp only [mul_sub, sub_mul, ← mul_assoc, matrix_linear_eq_lem_9940] at h
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, pow_two, ← mul_assoc]
  linear_combination (norm := module) (2 : ℝ) • h

section
variable {n : ℕ} {L : MatrixMatrixSumStruct n}
def coreArithmeticDef_1744 (n : ℕ) : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℝ] IsPolynomialRingsEqPred490 n ℝ := reLm.compLeft (Fin n)
def coreArithmeticDef_2772 (n : ℕ) : IsPolynomialRingsEqPred490 n ℂ →ₗ[ℝ] IsPolynomialRingsEqPred490 n ℝ := imLm.compLeft (Fin n)
def matrixLinearDef_406 (n : ℕ) : IsPolynomialRingsEqPred490 n ℝ →ₗ[ℝ] IsPolynomialRingsEqPred490 n ℂ := ofRealAm.toLinearMap.compLeft (Fin n)
lemma core_arithmetic_eq_lem_23362 (x : IsPolynomialRingsEqPred490 n ℝ) : mvpoly_poly_eq_lem_10 x = matrixLinearDef_406 n x := rfl
lemma matrix_linear_iff_lem_1276 (ξ : IsPolynomialRingsEqPred490 n ℂ) : ξ = mvpoly_poly_eq_lem_10 (coreArithmeticDef_1744 n ξ) + I • mvpoly_poly_eq_lem_10 (coreArithmeticDef_2772 n ξ) := funext fun i =>
  (re_add_im (ξ i)).symm.trans (congrArg _ (mul_comm _ _))
lemma core_arithmetic_eq_lem_11126 (a b : IsPolynomialRingsEqPred490 n ℝ) : coreArithmeticDef_1744 n (mvpoly_poly_eq_lem_10 a + I • mvpoly_poly_eq_lem_10 b) = a := funext fun i => by
  change ((a i : ℂ) + I * b i).re = _; simp
lemma matrix_eq_lem_576 (a b : IsPolynomialRingsEqPred490 n ℝ) : coreArithmeticDef_2772 n (mvpoly_poly_eq_lem_10 a + I • mvpoly_poly_eq_lem_10 b) = b := funext fun i => by
  change ((a i : ℂ) + I * b i).im = _; simp
lemma matrix_eq_lem_994 (y : IsPolynomialRingsEqPred490 n ℝ) : ad L ℂ (mvpoly_poly_eq_lem_10 y) = ofRealHom.mapMatrix (ad L ℝ y) := by
  ext p q; simp [ad, mvpoly_poly_eq_lem_10, Matrix.sum_apply]
lemma core_arithmetic_mem_lem_512 (y x : IsPolynomialRingsEqPred490 n ℝ) : ad L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ mvpoly_poly_eq_lem_10 x = mvpoly_poly_eq_lem_10 (ad L ℝ y *ᵥ x) := by
  rw [matrix_eq_lem_994]; exact funext fun i => (RingHom.map_mulVec ofRealHom _ x i).symm
lemma convexMeasureDef_696 {y : IsPolynomialRingsEqPred490 n ℝ} (h : y ∈ matrix_linear_nonempty_lem_12 L) (x : IsPolynomialRingsEqPred490 n ℂ) :
    ad L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ ad L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ ad L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ x = -(ad L ℂ (mvpoly_poly_eq_lem_10 y) *ᵥ x) := by
  rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', matrix_eq_lem_994, ← map_pow, h.1, map_neg, neg_mulVec]
lemma shift {a ξ : IsPolynomialRingsEqPred490 n ℂ} {s : ℂ} (h : ad L ℂ a *ᵥ ξ = s • ξ) (x : IsPolynomialRingsEqPred490 n ℂ) :
    ad L ℂ a *ᵥ ad L ℂ ξ *ᵥ x = ad L ℂ ξ *ᵥ ad L ℂ a *ᵥ x + s • ad L ℂ ξ *ᵥ x := by
  have := congrArg (· *ᵥ x) (matrix_linear_eq_lem_4996 (L := L) a ξ)
  simp only [h, sub_mulVec, ← mulVec_mulVec] at this
  rw [matrix_linear_eq_lem_13338, map_smul, smul_mulVec, ← matrix_linear_eq_lem_13338] at this
  rw [this, add_sub_cancel]
lemma ideal_prime_iff_lem {J b : IsPolynomialRingsEqPred490 n ℝ} : b ∈ Lie.pp L J ↔ ad L ℝ J *ᵥ ad L ℝ J *ᵥ b = -b := by
  rw [Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_comm,
    add_eq_zero_iff_eq_neg]
lemma core_arithmetic_eq_lem_22798 {J b : IsPolynomialRingsEqPred490 n ℝ} (h : b ∈ Lie.pp L J) : ad L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ Lie.IsMvpolyPolyMvpolyLePred2 L J b = -I • Lie.IsMvpolyPolyMvpolyLePred2 L J b := by
  rw [Lie.IsMvpolyPolyMvpolyLePred2, Lie.matrix_linear_le_of_matrix_lem_2, mulVec_add, mulVec_smul, core_arithmetic_mem_lem_512, core_arithmetic_mem_lem_512, ideal_prime_iff_lem.1 h, core_arithmetic_eq_lem_23362 (-b), map_neg, ← core_arithmetic_eq_lem_23362]
  linear_combination (norm := module) I_mul_I • mvpoly_poly_eq_lem_10 (ad L ℝ J *ᵥ b)
lemma core_arithmetic_mem_lem_522 {J : IsPolynomialRingsEqPred490 n ℝ} {ξ : IsPolynomialRingsEqPred490 n ℂ} (h : ad L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ ξ = -I • ξ) :
    coreArithmeticDef_1744 n ξ ∈ Lie.pp L J ∧ Lie.IsMvpolyPolyMvpolyLePred2 L J (coreArithmeticDef_1744 n ξ) = ξ := by
  have e : mvpoly_poly_eq_lem_10 (ad L ℝ J *ᵥ coreArithmeticDef_1744 n ξ) + I • mvpoly_poly_eq_lem_10 (ad L ℝ J *ᵥ coreArithmeticDef_2772 n ξ) = mvpoly_poly_eq_lem_10 (coreArithmeticDef_2772 n ξ) + I • mvpoly_poly_eq_lem_10 (-coreArithmeticDef_1744 n ξ) := by
    rw [← core_arithmetic_mem_lem_512, ← core_arithmetic_mem_lem_512, ← mulVec_smul, ← mulVec_add, ← matrix_linear_iff_lem_1276, h, core_arithmetic_eq_lem_23362 (-_), map_neg, ← core_arithmetic_eq_lem_23362]
    conv_lhs => rw [matrix_linear_iff_lem_1276 ξ]
    linear_combination (norm := module) -(I_mul_I • mvpoly_poly_eq_lem_10 (coreArithmeticDef_2772 n ξ))
  have a := congrArg (coreArithmeticDef_1744 n) e
  have b := congrArg (coreArithmeticDef_2772 n) e
  rw [core_arithmetic_eq_lem_11126, core_arithmetic_eq_lem_11126] at a
  rw [matrix_eq_lem_576, matrix_eq_lem_576] at b
  exact ⟨ideal_prime_iff_lem.2 (by rw [a, b]), by rw [Lie.IsMvpolyPolyMvpolyLePred2, Lie.matrix_linear_le_of_matrix_lem_2, a, ← matrix_linear_iff_lem_1276]⟩
lemma core_arithmetic_eq_lem_19686 {J b : IsPolynomialRingsEqPred490 n ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) (h : b ∈ Lie.pp L J) :
    (1 + (2 : ℝ) • ad L ℝ J ^ 2) * ad L ℝ b = -(ad L ℝ b * (1 + (2 : ℝ) • ad L ℝ J ^ 2)) :=
  norm_sum_le_lem matrix_eq_zero_lem_168.1 (by rw [← matrix_linear_eq_lem_4996, ← matrix_linear_eq_lem_4996, ideal_prime_iff_lem.1 h, matrix_linear_eq_lem_13338, map_neg, ← matrix_linear_eq_lem_13338])
lemma sym {J b : IsPolynomialRingsEqPred490 n ℝ} (matrix_eq_zero_lem_168 : J ∈ matrix_linear_nonempty_lem_12 L) (h : b ∈ Lie.pp L J) : (ad L ℝ b)ᵀ * Lie.matrixMatrixDef_250 L J = Lie.matrixMatrixDef_250 L J * ad L ℝ b := by
  rw [Lie.matrixMatrixDef_250, mul_neg, neg_mul, mul_assoc, core_arithmetic_eq_lem_19686 matrix_eq_zero_lem_168 h, ← mul_assoc, eq_neg_of_add_eq_zero_left (matrix_eq_zero_lem_202 b), neg_mul, mul_neg,
    mul_assoc]
lemma tensor_liouville_prop_lem_2 {J b : IsPolynomialRingsEqPred490 n ℝ} (h : b ∈ Lie.core_arithmetic_mem_lem_4 L J) : (1 - ad L ℝ b).det ≠ 0 := by
  have := h.2.det_pos.ne'
  rw [show 1 - ad L ℝ b ^ 2 = (1 + ad L ℝ b) * (1 - ad L ℝ b) by noncomm_ring, det_mul, det_mul] at this
  exact right_ne_zero_of_mul (right_ne_zero_of_mul this)
end

variable {D : PolynomialRingsNs280}
lemma core_arithmetic_mem_lem_1270 {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ D.X) : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ h
lemma matrix_linear_mem_lem_1022 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
lemma combinatorics_graph_le_lem_676 {M : ℕ} {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) : IsMatrixLinearEqPred634 D.L D.y₀ γ :=
  (Subgroup.closure_le (MatrixLinearNs642.WittSubspaceNs304.coreArithmeticDef_8 D.L D.y₀)).2 (fun _ h => h.1) h
lemma polynomial_rings_mem_lem_578 {γ : matrixLinearDef_768 D.n} (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) {y : IsPolynomialRingsEqPred490 D.n ℝ} (hy : y ∈ D.X) : arithmeticAction γ y ∈ D.X := h.2.le ⟨y, hy, rfl⟩
lemma matrix_eq_lem_818 (y : IsPolynomialRingsEqPred490 D.n ℝ) (x : IsPolynomialRingsEqPred490 D.n ℂ) : D.pm y *ᵥ x = (2 : ℂ)⁻¹ • (I • D.artinGaloisDef_152 y *ᵥ x - D.artinGaloisDef_152 y *ᵥ D.artinGaloisDef_152 y *ᵥ x) := by
  rw [PolynomialRingsNs280.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
lemma core_arithmetic_mem_lem_1142 (y : IsPolynomialRingsEqPred490 D.n ℝ) (x : IsPolynomialRingsEqPred490 D.n ℂ) : D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x = -((2 : ℂ)⁻¹ • (I • D.artinGaloisDef_152 y *ᵥ x + D.artinGaloisDef_152 y *ᵥ D.artinGaloisDef_152 y *ᵥ x)) := by
  rw [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, neg_mulVec, smul_mulVec, add_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
variable {y y₁ : IsPolynomialRingsEqPred490 D.n ℝ}
lemma core_arithmetic_eq_lem_19226 (h : y ∈ matrix_linear_nonempty_lem_12 D.L) (x : IsPolynomialRingsEqPred490 D.n ℂ) : D.artinGaloisDef_152 y *ᵥ D.pm y *ᵥ x = -I • D.pm y *ᵥ x := by
  rw [matrix_eq_lem_818, mulVec_smul, mulVec_sub, mulVec_smul, show D.artinGaloisDef_152 y *ᵥ D.artinGaloisDef_152 y *ᵥ D.artinGaloisDef_152 y *ᵥ x = -(D.artinGaloisDef_152 y *ᵥ x) from convexMeasureDef_696 h x]
  linear_combination (norm := module) I_mul_I • (2 : ℂ)⁻¹ • D.artinGaloisDef_152 y *ᵥ x
lemma core_arithmetic_eq_lem_9828 (h : y ∈ matrix_linear_nonempty_lem_12 D.L) (x : IsPolynomialRingsEqPred490 D.n ℂ) : D.artinGaloisDef_152 y *ᵥ D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x = I • D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x := by
  rw [core_arithmetic_mem_lem_1142, mulVec_neg, mulVec_smul, mulVec_add, mulVec_smul,
    show D.artinGaloisDef_152 y *ᵥ D.artinGaloisDef_152 y *ᵥ D.artinGaloisDef_152 y *ᵥ x = -(D.artinGaloisDef_152 y *ᵥ x) from convexMeasureDef_696 h x]
  linear_combination (norm := module) I_mul_I • (2 : ℂ)⁻¹ • D.artinGaloisDef_152 y *ᵥ x
lemma core_arithmetic_eq_lem_17600 {x : IsPolynomialRingsEqPred490 D.n ℂ} (e : D.artinGaloisDef_152 y *ᵥ x = -I • x) : D.pm y *ᵥ x = x := by
  rw [matrix_eq_lem_818, e, mulVec_smul, e]
  linear_combination (norm := module) -(I_mul_I • x)
lemma matrix_linear_mem_lem_1780 {x : IsPolynomialRingsEqPred490 D.n ℂ} (e : D.artinGaloisDef_152 y *ᵥ x = I • x) : D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ x = x := by
  rw [core_arithmetic_mem_lem_1142, e, mulVec_smul, e]
  linear_combination (norm := module) -(I_mul_I • x)
lemma matrix_linear_eq_zero_lem_112 (h : y ∈ matrix_linear_nonempty_lem_12 D.L) : D.mvpoly_poly_coeff_ne_zero_lem y * D.mvpoly_poly_coeff_ne_zero_lem y = D.mvpoly_poly_coeff_ne_zero_lem y := mvpoly_poly_coeff_eq_lem_76 fun u v => by rw [← mulVec_mulVec, matrix_linear_mem_lem_1780 (core_arithmetic_eq_lem_9828 h v)]
lemma artinGaloisDef_232 : -I * -I = -1 := by simp
lemma core_arithmetic_eq_zero_lem_140 (h : y ∈ matrix_linear_nonempty_lem_12 D.L) {ξ : IsPolynomialRingsEqPred490 D.n ℂ} (e : D.artinGaloisDef_152 y *ᵥ ξ = -I • ξ) : D.e2 (-ξ) * D.e2 ξ = 1 := by
  have z : ad D.L ℂ ξ * (ad D.L ℂ ξ * ad D.L ℂ ξ) = 0 := mvpoly_poly_coeff_eq_lem_76 fun u v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact congrArg _ (complexAnalyticDef_128 (E := (D.artinGaloisDef_152 y).mulVecLin) (W := (ad D.L ℂ ξ).mulVecLin) artinGaloisDef_232 (convexMeasureDef_696 h) (shift e) v)
  rw [PolynomialRingsNs280.e2, PolynomialRingsNs280.e2, matrix_linear_eq_lem_13338 (-ξ), map_neg, ← matrix_linear_eq_lem_13338]
  simp only [pow_two, add_mul, mul_add, neg_mul, mul_neg, neg_neg, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    mul_assoc, z, mul_zero]
  module

section
variable (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244)
include hc ce
lemma matrix_linear_eq_of_matrix_lem_4 (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : ∃ b ∈ Lie.core_arithmetic_mem_lem_4 D.L y₁, y = Lie.MatrixLinearNs1182 D.L y₁ b ∧ D.co y₁ y = Lie.IsMvpolyPolyMvpolyLePred2 D.L y₁ b := by
  obtain ⟨b, hb, rfl⟩ := (hc _ D.L y₁ (core_arithmetic_mem_lem_1270 h₁)).1.surjOn ((ce D y₁ h₁).1.ge h)
  exact ⟨b, hb, rfl, ((ce D y₁ h₁).2.2 b hb).1⟩
lemma rel (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : D.artinGaloisDef_152 y₁ *ᵥ D.co y₁ y = -I • D.co y₁ y ∧
    D.artinGaloisDef_152 y *ᵥ (mvpoly_poly_eq_lem_10 y - (mvpoly_poly_eq_lem_10 y₁ + I • D.co y₁ y)) = I • (mvpoly_poly_eq_lem_10 y - (mvpoly_poly_eq_lem_10 y₁ + I • D.co y₁ y)) := by
  obtain ⟨b, hb, rfl, e⟩ := matrix_linear_eq_of_matrix_lem_4 hc ce h₁ h
  have a : D.artinGaloisDef_152 y₁ *ᵥ Lie.IsMvpolyPolyMvpolyLePred2 D.L y₁ b = -I • Lie.IsMvpolyPolyMvpolyLePred2 D.L y₁ b := core_arithmetic_eq_lem_22798 hb.1
  have t := ((ce D y₁ h₁).2.2 b hb).2.2
  have u : ad D.L ℂ (Lie.IsMvpolyPolyMvpolyLePred2 D.L y₁ b) *ᵥ mvpoly_poly_eq_lem_10 y₁ = I • Lie.IsMvpolyPolyMvpolyLePred2 D.L y₁ b := by
    rw [matrix_eq_lem_1910, core_arithmetic_eq_lem_22798 hb.1, neg_smul, neg_neg]
  have z : ad D.L ℂ (Lie.IsMvpolyPolyMvpolyLePred2 D.L y₁ b) *ᵥ Lie.IsMvpolyPolyMvpolyLePred2 D.L y₁ b = 0 :=
    polynomial_rings_lt_lem_158 (E := (D.artinGaloisDef_152 y₁).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) artinGaloisDef_232 (convexMeasureDef_696 (core_arithmetic_mem_lem_1270 h₁)) (shift a) a
  rw [PolynomialRingsNs280.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, u, mulVec_smul, z, smul_zero,
    smul_zero, add_zero] at t
  rw [e]
  exact ⟨a, by rw [← t]; exact core_arithmetic_eq_lem_9828 (core_arithmetic_mem_lem_1270 h) _⟩
lemma trans (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) {η : IsPolynomialRingsEqPred490 D.n ℂ} (a : D.artinGaloisDef_152 y₁ *ᵥ η = -I • η) (b : D.pm y *ᵥ η = 0) : η = 0 := by
  obtain ⟨r1, r2⟩ := rel hc ce h₁ h
  have z : ad D.L ℂ (D.co y₁ y) *ᵥ η = 0 :=
    polynomial_rings_lt_lem_158 (E := (D.artinGaloisDef_152 y₁).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) artinGaloisDef_232 (convexMeasureDef_696 (core_arithmetic_mem_lem_1270 h₁)) (shift r1) a
  rw [matrix_eq_lem_818] at b
  refine linear_recurrence_eq_lem_500 (E := (D.artinGaloisDef_152 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (convexMeasureDef_696 (core_arithmetic_mem_lem_1270 h)) (shift r2) ?_
    (sub_eq_zero.1 ((smul_eq_zero.1 b).resolve_left (inv_ne_zero two_ne_zero))).symm
  rw [mulVecLin_apply, mulVecLin_apply, matrix_linear_eq_lem_13338, map_sub, map_add, map_smul, sub_mulVec, add_mulVec, smul_mulVec, ← matrix_linear_eq_lem_13338,
    ← matrix_linear_eq_lem_13338, ← matrix_linear_eq_lem_13338, z, show ad D.L ℂ (mvpoly_poly_eq_lem_10 y₁) *ᵥ η = _ from a, smul_zero, add_zero, neg_smul, sub_neg_eq_add]
  rfl
theorem lin_indep_det_exists_of_matrix_lem (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) : (D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)).det ≠ 0 := fun d => by
  obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 d
  rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec] at e
  have e' := congrArg (D.pm y *ᵥ ·) e
  simp only [mulVec_add, mulVec_sub, core_arithmetic_eq_lem_17600 (core_arithmetic_eq_lem_19226 (core_arithmetic_mem_lem_1270 h) _), sub_self, add_zero, mulVec_zero] at e'
  have a := trans hc ce h₁ h (core_arithmetic_eq_lem_19226 (core_arithmetic_mem_lem_1270 h₁) x) e'
  rw [sub_mulVec, one_mulVec, a, mulVec_zero, zero_add, sub_zero, sub_eq_zero] at e
  exact x0 (trans hc ce h h₁ (by rw [e]; exact core_arithmetic_eq_lem_19226 (core_arithmetic_mem_lem_1270 h) x) a)
end

end PureShimura.ComplexAnalyticNs6.WittSubspaceNs1056
