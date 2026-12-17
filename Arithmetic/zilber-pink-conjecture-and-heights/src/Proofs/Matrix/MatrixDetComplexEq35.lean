import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.Matrix.MatrixDetComplex13

noncomputable section
namespace aux_sym_9078.MatrixDetNs53
open Matrix Complex
variable {g : ℕ}

theorem aux_sym_1751 (A B : AuxNs196 g ℝ) : toC (A * B) = toC A * toC B := by
  simp only [toC]; exact Matrix.map_mul (f := Complex.ofRealHom)

theorem aux_eq_lem_1686 (A B : AuxNs196 g ℝ) : toC (A + B) = toC A + toC B := by
  ext i j; simp [toC]

theorem aux_sym_10480 (A B : AuxNs196 g ℝ) : toC (A - B) = toC A - toC B := by
  ext i j; simp [toC]

theorem aux_eq_lem_3985 : toC (1 : AuxNs196 g ℝ) = 1 := by
  ext i j; simp [toC, one_apply]; split_ifs <;> simp

theorem aux_eq_lem_12793 (A : AuxNs196 g ℝ) : toC Aᵀ = (toC A)ᵀ := by
  ext i j; simp [toC]

theorem complex_eq_lem_141 : toC (J (Fin g) ℝ) = J (Fin g) ℂ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [toC, Matrix.J, one_apply] <;> split_ifs <;> simp

theorem complex_injective_lem_3 : Function.Injective (toC : AuxNs196 g ℝ → AuxNs196 g ℂ) :=
  Matrix.map_injective Complex.ofReal_injective

theorem complex_eq_lem_231 (A : AuxNs196 g ℝ) : (toC A).map (starRingEnd ℂ) = toC A := by
  ext i j; simp [toC]

theorem aux_eq_lem_9094 (τ : aux_sym_3628 g) : aux_sym_2528 (aux_sym_2528 τ) = τ := by
  ext i j; simp [aux_sym_2528]

theorem complex_eq_lem_340 (τ : aux_sym_3628 g) : (aux_sym_1179 τ).map (starRingEnd ℂ) = aux_sym_1179 (aux_sym_2528 τ) := by
  ext i j; rcases i with i | i <;> simp [aux_sym_1179, aux_sym_2528]
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem complex_eq_lem_759 (τ : aux_sym_3628 g) : (aux_sym_9036 τ).map (starRingEnd ℂ) = aux_sym_9036 (aux_sym_2528 τ) := by
  ext i j; rcases j with j | j <;> simp [aux_sym_9036, aux_sym_2528]
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem aux_eq_zero_lem_913 (τ : aux_sym_3628 g) : aux_sym_9036 τ * aux_sym_1179 τ = 0 := by
  simp [aux_sym_9036, aux_sym_1179, fromCols_mul_fromRows]

theorem aux_eq_lem_6691 (τ : aux_sym_3628 g) : aux_sym_9036 (aux_sym_2528 τ) * aux_sym_1179 τ = (2 * I) • (τ.map im).map ofReal := by
  simp only [aux_sym_9036, aux_sym_1179, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one]
  ext i j; simp [aux_sym_2528, Complex.ext_iff]; ring

theorem aux_eq_lem_10109 (τ : aux_sym_3628 g) : aux_sym_9036 τ * aux_sym_1179 (aux_sym_2528 τ) = -((2 * I) • (τ.map im).map ofReal) := by
  simp only [aux_sym_9036, aux_sym_1179, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one]
  ext i j; simp [aux_sym_2528, Complex.ext_iff]; ring

private theorem complex_eq_lem_649 {κ : Type} [Fintype κ] (A : AuxNs196 g ℝ) (M : Matrix (aux_sym_6975 g) κ ℂ) :
    (toC A * M).map (starRingEnd ℂ) = toC A * M.map (starRingEnd ℂ) := by
  rw [Matrix.map_mul, complex_eq_lem_231]

private theorem complex_eq_lem_603 {κ ι : Type} (c : ℂ) (M : Matrix κ ι ℂ) :
    (c • M).map (starRingEnd ℂ) = (starRingEnd ℂ c) • M.map (starRingEnd ℂ) := by
  ext i j; simp

private theorem aux_eq_lem_2069 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) :
    ((τ.map im)⁻¹).map ofReal * (τ.map im).map ofReal = 1 := by
  have hu : IsUnit (τ.map im).det := h.2.det_pos.ne'.isUnit
  calc _ = ((τ.map im)⁻¹ * τ.map im).map ofReal := (Matrix.map_mul (f := Complex.ofRealHom)).symm
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hu]; exact Matrix.map_one _ (by simp) (by simp)

private theorem aux_eq_lem_11292 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) :
    (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal = 1 := by
  have hu : IsUnit (τ.map im).det := h.2.det_pos.ne'.isUnit
  calc _ = (τ.map im * (τ.map im)⁻¹).map ofReal := (Matrix.map_mul (f := Complex.ofRealHom)).symm
    _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu]; exact Matrix.map_one _ (by simp) (by simp)

private theorem aux_lem_29184 (τ : aux_sym_3628 g) : aux_sym_2528 τ = τ - (2 * I) • (τ.map im).map ofReal := by
  ext i j; simp [aux_sym_2528, Complex.ext_iff]; ring

theorem split {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) :
    aux_sym_1179 τ * ((τ.map im)⁻¹).map ofReal * aux_sym_9036 (aux_sym_2528 τ) -
      aux_sym_1179 (aux_sym_2528 τ) * ((τ.map im)⁻¹).map ofReal * aux_sym_9036 τ = (2 * I) • 1 := by
  have hWY := aux_eq_lem_2069 h
  have hYW := aux_eq_lem_11292 h
  have h_step_16766 : ∀ M : aux_sym_3628 g, (τ.map im).map ofReal * (((τ.map im)⁻¹).map ofReal * M) = M := fun M => by
    rw [← Matrix.mul_assoc, hYW, Matrix.one_mul]
  simp only [aux_sym_1179, aux_sym_9036, Matrix.mul_assoc, Matrix.mul_fromCols, fromRows_mul, Matrix.one_mul,
    Matrix.mul_one, fromCols_fromRows_eq_fromBlocks]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, sub_eq_add_neg, Matrix.fromBlocks_neg,
    Matrix.fromBlocks_add, Matrix.fromBlocks_inj]
  rw [aux_lem_29184 τ]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_assoc, hWY, hYW, h_step_16766, Matrix.mul_one, smul_zero] <;> abel

theorem aux_eq_lem_7686 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : toC (aux_sym_822 τ) * aux_sym_1179 τ = I • aux_sym_1179 τ :=
  (((aux_lem_18853 g).1 τ h).2.2.2.2 (aux_sym_822 τ)).2 rfl

theorem aux_eq_lem_13884 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : toC (aux_sym_822 τ) * aux_sym_1179 (aux_sym_2528 τ) = (-I) • aux_sym_1179 (aux_sym_2528 τ) := by
  have e := congrArg (Matrix.map · (starRingEnd ℂ)) (aux_eq_lem_7686 h)
  simp only [complex_eq_lem_649, complex_eq_lem_603, complex_eq_lem_340, Complex.conj_I] at e
  exact e

theorem aux_eq_lem_3436 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_9036 (aux_sym_2528 τ) * toC (aux_sym_822 τ) = I • aux_sym_9036 (aux_sym_2528 τ) := by
  have key : (2 * I) • (aux_sym_9036 (aux_sym_2528 τ) * toC (aux_sym_822 τ)) = (2 * I) • (I • aux_sym_9036 (aux_sym_2528 τ)) := by
    rw [← Matrix.mul_one (aux_sym_9036 (aux_sym_2528 τ) * toC (aux_sym_822 τ)), ← Matrix.mul_smul, ← split h]
    have e1 : aux_sym_9036 (aux_sym_2528 τ) * toC (aux_sym_822 τ) * (aux_sym_1179 τ * ((τ.map im)⁻¹).map ofReal * aux_sym_9036 (aux_sym_2528 τ)) =
        I • ((2 * I) • aux_sym_9036 (aux_sym_2528 τ)) := by
      rw [show aux_sym_9036 (aux_sym_2528 τ) * toC (aux_sym_822 τ) * (aux_sym_1179 τ * ((τ.map im)⁻¹).map ofReal * aux_sym_9036 (aux_sym_2528 τ)) =
        aux_sym_9036 (aux_sym_2528 τ) * (toC (aux_sym_822 τ) * aux_sym_1179 τ) * ((τ.map im)⁻¹).map ofReal * aux_sym_9036 (aux_sym_2528 τ) by
          simp only [Matrix.mul_assoc]]
      rw [aux_eq_lem_7686 h, Matrix.mul_smul, aux_eq_lem_6691, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, aux_eq_lem_11292 h]; simp
    have e2 : aux_sym_9036 (aux_sym_2528 τ) * toC (aux_sym_822 τ) * (aux_sym_1179 (aux_sym_2528 τ) * ((τ.map im)⁻¹).map ofReal * aux_sym_9036 τ) = 0 := by
      rw [show aux_sym_9036 (aux_sym_2528 τ) * toC (aux_sym_822 τ) * (aux_sym_1179 (aux_sym_2528 τ) * ((τ.map im)⁻¹).map ofReal * aux_sym_9036 τ) =
        aux_sym_9036 (aux_sym_2528 τ) * (toC (aux_sym_822 τ) * aux_sym_1179 (aux_sym_2528 τ)) * ((τ.map im)⁻¹).map ofReal * aux_sym_9036 τ by
          simp only [Matrix.mul_assoc]]
      rw [aux_eq_lem_13884 h, Matrix.mul_smul, aux_eq_zero_lem_913]; simp
    rw [Matrix.mul_sub, e1, e2, sub_zero, smul_comm]
  exact smul_right_injective _ (by simp) key

theorem aux_eq_lem_14745 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_9036 τ * toC (aux_sym_822 τ) = (-I) • aux_sym_9036 τ := by
  have e := congrArg (Matrix.map · (starRingEnd ℂ)) (aux_eq_lem_3436 h)
  simp only [Matrix.map_mul, complex_eq_lem_231, complex_eq_lem_603, complex_eq_lem_759, aux_eq_lem_9094,
    Complex.conj_I] at e
  exact e

theorem aux_eq_lem_6828 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) {A B : AuxNs196 g ℝ}
    (hAB : toC A * aux_sym_1179 τ = toC B * aux_sym_1179 τ) : A = B := by
  have hc : toC A * aux_sym_1179 (aux_sym_2528 τ) = toC B * aux_sym_1179 (aux_sym_2528 τ) := by
    have e := congrArg (Matrix.map · (starRingEnd ℂ)) hAB
    simp only [complex_eq_lem_649, complex_eq_lem_340] at e
    exact e
  apply complex_injective_lem_3
  have key : (2 * I) • toC A = (2 * I) • toC B := by
    rw [← Matrix.mul_one (toC A), ← Matrix.mul_one (toC B), ← Matrix.mul_smul, ← Matrix.mul_smul,
      ← split h]
    simp only [Matrix.mul_sub, ← Matrix.mul_assoc, hAB, hc]
  exact smul_right_injective _ (by simp) key

theorem complex_eq_lem_374 (τ s : aux_sym_3628 g) : toC (auxDef_3694 τ s) = aux_sym_6817 τ s + (aux_sym_6817 τ s).map (starRingEnd ℂ) := by
  ext i j; simp [toC, auxDef_3694, Complex.add_conj]

theorem complex_eq_lem_45 (τ s : aux_sym_3628 g) :
    (aux_sym_6817 τ s).map (starRingEnd ℂ) = aux_sym_1179 τ * s.map (starRingEnd ℂ) * aux_sym_9036 τ := by
  simp only [aux_sym_6817, Matrix.map_mul, complex_eq_lem_340, complex_eq_lem_759, aux_eq_lem_9094]

theorem aux_lem_20450 (τ s : aux_sym_3628 g) : aux_sym_9036 τ * toC (auxDef_3694 τ s) * aux_sym_1179 τ =
    (4 : ℂ) • ((τ.map im).map ofReal * s * (τ.map im).map ofReal) := by
  rw [complex_eq_lem_374, complex_eq_lem_45, Matrix.mul_add, Matrix.add_mul]
  have e1 : aux_sym_9036 τ * aux_sym_6817 τ s * aux_sym_1179 τ =
      (aux_sym_9036 τ * aux_sym_1179 (aux_sym_2528 τ)) * s * (aux_sym_9036 (aux_sym_2528 τ) * aux_sym_1179 τ) := by simp only [aux_sym_6817, Matrix.mul_assoc]
  have e2 : aux_sym_9036 τ * (aux_sym_1179 τ * s.map (starRingEnd ℂ) * aux_sym_9036 τ) * aux_sym_1179 τ =
      (aux_sym_9036 τ * aux_sym_1179 τ) * s.map (starRingEnd ℂ) * (aux_sym_9036 τ * aux_sym_1179 τ) := by simp only [Matrix.mul_assoc]
  rw [e1, e2, aux_eq_zero_lem_913, aux_eq_lem_10109, aux_eq_lem_6691]
  simp only [Matrix.zero_mul, add_zero, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_smul]
  rw [smul_neg, smul_smul, ← neg_smul]; congr 1; linear_combination (-4 : ℂ) * Complex.I_sq

theorem aux_eq_lem_14298 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (s : aux_sym_3628 g) : toC (aux_sym_822 τ) * aux_sym_6817 τ s = (-I) • aux_sym_6817 τ s := by
  simp only [aux_sym_6817, ← Matrix.mul_assoc, aux_eq_lem_13884 h, Matrix.smul_mul]

theorem aux_eq_lem_10331 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (s : aux_sym_3628 g) : aux_sym_6817 τ s * toC (aux_sym_822 τ) = I • aux_sym_6817 τ s := by
  simp only [aux_sym_6817, Matrix.mul_assoc, aux_eq_lem_3436 h, Matrix.mul_smul]

theorem aux_eq_lem_321 (τ s t : aux_sym_3628 g) : aux_sym_6817 τ (s + t) = aux_sym_6817 τ s + aux_sym_6817 τ t := by
  simp only [aux_sym_6817, Matrix.mul_add, Matrix.add_mul]

theorem eq_of_complex_lem_398 (τ s : aux_sym_3628 g) (c : ℂ) : aux_sym_6817 τ (c • s) = c • aux_sym_6817 τ s := by
  simp only [aux_sym_6817, Matrix.mul_smul, Matrix.smul_mul]

end aux_sym_9078.MatrixDetNs53
