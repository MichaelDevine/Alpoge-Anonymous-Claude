module
public import Proofs.NumberField.NumberFieldMatrixDet47

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {X X' : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ τ₃ : ℍ}

private lemma iff_of_complex_lem_65 {τ : ℍ} {x : ℂ} :
    x ∈ (aux_sym_2315 τ).lattice ↔ ∃ m n : ℤ, (m : ℂ) + n * τ = x := by
  rw [PeriodPair.mem_lattice]
  simp [aux_sym_2315]

private lemma complex_ne_zero_lem_43 (hX : aux_sym_9908 X τ₁ τ₂) : (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := by
  intro h
  have aux_sym_6739 := congrArg Complex.im h
  have aux_sym_8919 := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, coe_re,
    coe_im, zero_mul, add_zero, Complex.zero_im, mul_eq_zero] at aux_sym_6739
  have hc : X 1 0 = 0 := by
    rcases aux_sym_6739 with h | h
    · exact_mod_cast h
    · exact absurd h τ₁.im_pos.ne'
  have hd : X 1 1 = 0 := by simpa [hc] using aux_sym_8919
  have aux_sym_6395 := hX.1
  rw [Matrix.det_fin_two, hc, hd] at aux_sym_6395
  simp at aux_sym_6395

private lemma aux_eq_lem_15524 (hX : aux_sym_9908 X τ₁ τ₂) :
    matrixDetComplexDef_48 X τ₁ = X 0 0 - X 1 0 * τ₂ := by
  rw [matrixDetComplexDef_48, div_eq_iff (complex_ne_zero_lem_43 hX), Matrix.det_fin_two]
  push_cast
  linear_combination (-(X 1 0 : ℂ)) * hX.2

private lemma aux_eq_lem_12389 (hX : aux_sym_9908 X τ₁ τ₂) :
    matrixDetComplexDef_48 X τ₁ * τ₁ = X 1 1 * τ₂ - X 0 1 := by
  rw [matrixDetComplexDef_48, div_mul_eq_mul_div, div_eq_iff (complex_ne_zero_lem_43 hX),
    Matrix.det_fin_two]
  push_cast
  linear_combination (X 1 1 : ℂ) * hX.2

theorem aux_ne_zero_lem_525 (hX : aux_sym_9908 X τ₁ τ₂) : matrixDetComplexDef_48 X τ₁ ≠ 0 :=
  div_ne_zero (by exact_mod_cast hX.1.ne') (complex_ne_zero_lem_43 hX)

theorem aux_mem_lem_2280 (hX : aux_sym_9908 X τ₁ τ₂) :
    matrixDetComplexDef_48 X τ₁ ∈ aux_decl_480 (aux_sym_2315 τ₁) (aux_sym_2315 τ₂) := by
  intro ω hω
  obtain ⟨m, n, rfl⟩ := iff_of_complex_lem_65.1 hω
  refine iff_of_complex_lem_65.2 ⟨m * X 0 0 - n * X 0 1, n * X 1 1 - m * X 1 0, ?_⟩
  push_cast
  linear_combination (-(m : ℂ)) * aux_eq_lem_15524 hX - (n : ℂ) * aux_eq_lem_12389 hX

theorem zmod_mem_of_prime_lem_3 (hX : aux_sym_9908 X τ₁ τ₂) (p : ℕ) [Fact p.Prime]
    (v : Fin 2 → ZMod p) :
    matrixDetComplexDef_48 X τ₁ * aux_sym_728 p v τ₁ -
      aux_sym_728 p (X.map ((↑) : ℤ → ZMod p) *ᵥ v) τ₂ ∈ (aux_sym_2315 τ₂).lattice := by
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
  have h_step_5959 := congrArg (Int.cast : ℤ → ℂ) hk₁
  push_cast at hk₀' h_step_5959
  refine iff_of_complex_lem_65.2 ⟨-k₀, k₁, ?_⟩
  rw [aux_sym_728, aux_sym_728, mul_div_assoc', div_sub_div_same, eq_div_iff hp]
  push_cast
  linear_combination hk₀' - (τ₂ : ℂ) * h_step_5959 - ((v 0).val : ℂ) * aux_eq_lem_15524 hX +
    ((v 1).val : ℂ) * aux_eq_lem_12389 hX

theorem aux_lem_3749 (h₁ : aux_sym_9908 X τ₁ τ₂) (h₂ : aux_sym_9908 X' τ₂ τ₃) : aux_sym_9908 (X' * X) τ₁ τ₃ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos h₂.1 h₁.1, ?_⟩
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ₁ + X 1 1) * h₂.2 + ((X' 0 0 : ℂ) - X' 1 0 * τ₃) * h₁.2

theorem aux_eq_lem_2433 (h₁ : aux_sym_9908 X τ₁ τ₂) :
    matrixDetComplexDef_48 (X' * X) τ₁ = matrixDetComplexDef_48 X' τ₂ * matrixDetComplexDef_48 X τ₁ := by
  have hc : ((X' * X) 1 0 : ℂ) * τ₁ + (X' * X) 1 1 =
      ((X 1 0 : ℂ) * τ₁ + X 1 1) * ((X' 1 0 : ℂ) * τ₂ + X' 1 1) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
    linear_combination (X' 1 0 : ℂ) * h₁.2
  rw [matrixDetComplexDef_48, matrixDetComplexDef_48, matrixDetComplexDef_48, hc, Matrix.det_mul, Int.cast_mul,
    mul_comm ((X 1 0 : ℂ) * τ₁ + X 1 1), mul_div_mul_comm]

end AuxNs3019.AuxNs273
