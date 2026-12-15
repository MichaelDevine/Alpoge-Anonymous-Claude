module
public import Proofs.CoreArithmetic.ConvexMeasureNs62DetMatrix4

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {X X' : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ τ₃ : ℍ}

private lemma abelian_heights_iff_lem_96 {τ : ℍ} {x : ℂ} :
    x ∈ (abelianHeightsDef_192 τ).lattice ↔ ∃ m n : ℤ, (m : ℂ) + n * τ = x := by
  rw [PeriodPair.mem_lattice]
  simp [abelianHeightsDef_192]

private lemma matrix_linear_ne_zero_lem_462 (hX : CoreArithmeticNs3616 X τ₁ τ₂) : (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := by
  intro h
  have core_arithmetic_eq_of_has_deriv_lem := congrArg Complex.im h
  have core_arithmetic_eq_of_has_deriv_lem_2 := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, coe_re,
    coe_im, zero_mul, add_zero, Complex.zero_im, mul_eq_zero] at core_arithmetic_eq_of_has_deriv_lem
  have hc : X 1 0 = 0 := by
    rcases core_arithmetic_eq_of_has_deriv_lem with h | h
    · exact_mod_cast h
    · exact absurd h τ₁.im_pos.ne'
  have hd : X 1 1 = 0 := by simpa [hc] using core_arithmetic_eq_of_has_deriv_lem_2
  have diff_det_eq_of_matrix_lem_6 := hX.1
  rw [Matrix.det_fin_two, hc, hd] at diff_det_eq_of_matrix_lem_6
  simp at diff_det_eq_of_matrix_lem_6

private lemma matrix_linear_eq_lem_13128 (hX : CoreArithmeticNs3616 X τ₁ τ₂) :
    detMatrixDef_4 X τ₁ = X 0 0 - X 1 0 * τ₂ := by
  rw [detMatrixDef_4, div_eq_iff (matrix_linear_ne_zero_lem_462 hX), Matrix.det_fin_two]
  push_cast
  linear_combination (-(X 1 0 : ℂ)) * hX.2

private lemma matrix_linear_eq_lem_10540 (hX : CoreArithmeticNs3616 X τ₁ τ₂) :
    detMatrixDef_4 X τ₁ * τ₁ = X 1 1 * τ₂ - X 0 1 := by
  rw [detMatrixDef_4, div_mul_eq_mul_div, div_eq_iff (matrix_linear_ne_zero_lem_462 hX),
    Matrix.det_fin_two]
  push_cast
  linear_combination (X 1 1 : ℂ) * hX.2

theorem matrix_linear_ne_zero_lem_400 (hX : CoreArithmeticNs3616 X τ₁ τ₂) : detMatrixDef_4 X τ₁ ≠ 0 :=
  div_ne_zero (by exact_mod_cast hX.1.ne') (matrix_linear_ne_zero_lem_462 hX)

theorem matrix_linear_mem_lem_2306 (hX : CoreArithmeticNs3616 X τ₁ τ₂) :
    detMatrixDef_4 X τ₁ ∈ convexMeasureDef_76 (abelianHeightsDef_192 τ₁) (abelianHeightsDef_192 τ₂) := by
  intro ω hω
  obtain ⟨m, n, rfl⟩ := abelian_heights_iff_lem_96.1 hω
  refine abelian_heights_iff_lem_96.2 ⟨m * X 0 0 - n * X 0 1, n * X 1 1 - m * X 1 0, ?_⟩
  push_cast
  linear_combination (-(m : ℂ)) * matrix_linear_eq_lem_13128 hX - (n : ℂ) * matrix_linear_eq_lem_10540 hX

theorem zmod_mem_of_prime_lem_6 (hX : CoreArithmeticNs3616 X τ₁ τ₂) (p : ℕ) [Fact p.Prime]
    (v : Fin 2 → ZMod p) :
    detMatrixDef_4 X τ₁ * polynomialRingsDef_88 p v τ₁ -
      polynomialRingsDef_88 p (X.map ((↑) : ℤ → ZMod p) *ᵥ v) τ₂ ∈ (abelianHeightsDef_192 τ₂).lattice := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
  set w := X.map ((↑) : ℤ → ZMod p) *ᵥ v with hw
  have h0 : ((X 0 0 * (v 0).val + X 0 1 * (v 1).val : ℤ) : ZMod p) = (((w 0).val : ℤ) : ZMod p) := by
    simp [hw]
  have h1 : ((X 1 0 * (v 0).val + X 1 1 * (v 1).val : ℤ) : ZMod p) = (((w 1).val : ℤ) : ZMod p) := by
    simp [hw]
  obtain ⟨k₀, hk₀⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h0
  obtain ⟨k₁, hk₁⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have hk₀' := congrArg (Int.cast : ℤ → ℂ) hk₀
  have h_ne_zero_hyp_200 := congrArg (Int.cast : ℤ → ℂ) hk₁
  push_cast at hk₀' h_ne_zero_hyp_200
  refine abelian_heights_iff_lem_96.2 ⟨-k₀, k₁, ?_⟩
  rw [polynomialRingsDef_88, polynomialRingsDef_88, mul_div_assoc', div_sub_div_same, eq_div_iff hp]
  push_cast
  linear_combination hk₀' - (τ₂ : ℂ) * h_ne_zero_hyp_200 - ((v 0).val : ℂ) * matrix_linear_eq_lem_13128 hX +
    ((v 1).val : ℂ) * matrix_linear_eq_lem_10540 hX

theorem core_arithmetic_iff_lem_136 (h₁ : CoreArithmeticNs3616 X τ₁ τ₂) (h₂ : CoreArithmeticNs3616 X' τ₂ τ₃) : CoreArithmeticNs3616 (X' * X) τ₁ τ₃ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos h₂.1 h₁.1, ?_⟩
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ₁ + X 1 1) * h₂.2 + ((X' 0 0 : ℂ) - X' 1 0 * τ₃) * h₁.2

theorem matrix_linear_eq_lem_1950 (h₁ : CoreArithmeticNs3616 X τ₁ τ₂) :
    detMatrixDef_4 (X' * X) τ₁ = detMatrixDef_4 X' τ₂ * detMatrixDef_4 X τ₁ := by
  have hc : ((X' * X) 1 0 : ℂ) * τ₁ + (X' * X) 1 1 =
      ((X 1 0 : ℂ) * τ₁ + X 1 1) * ((X' 1 0 : ℂ) * τ₂ + X' 1 1) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
    linear_combination (X' 1 0 : ℂ) * h₁.2
  rw [detMatrixDef_4, detMatrixDef_4, detMatrixDef_4, hc, Matrix.det_mul, Int.cast_mul,
    mul_comm ((X 1 0 : ℂ) * τ₁ + X 1 1), mul_div_mul_comm]

end Corollaries.ConvexMeasureNs62
