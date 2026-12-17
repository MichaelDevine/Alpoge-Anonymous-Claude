import Mathlib
import Proofs.Convex.ConvexMvpolyPoly4
import Proofs.Convex.ConvexMatrixDetIff
import Proofs.Matrix.MatrixDetComplexEq35

noncomputable section
namespace aux_sym_9078.MatrixDetNs33
open Matrix Complex
variable {g : ℕ}

private theorem aux_lem_8691 (τ : aux_sym_3628 g) : aux_sym_9036 (aux_sym_2528 τ) * aux_sym_1179 τ = τ - aux_sym_2528 τ := by
  simp [aux_sym_9036, aux_sym_1179, fromCols_mul_fromRows, sub_eq_add_neg]

private theorem aux_eq_lem_12030 {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : (τ - aux_sym_2528 τ)⁻¹ * (τ - aux_sym_2528 τ) = 1 := by
  have hy : IsUnit (τ.map im).det := (Matrix.isUnit_iff_isUnit_det _).mp h.2.isUnit
  have h_step_17688 : (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal = 1 := by
    have e : ((τ.map im) * (τ.map im)⁻¹).map ofReal =
        (τ.map im).map ofReal * ((τ.map im)⁻¹).map ofReal := Matrix.map_mul (f := Complex.ofRealHom)
    rw [← e, Matrix.mul_nonsing_inv _ hy]
    simp
  have hw : (τ - aux_sym_2528 τ) * ((2 * I)⁻¹ • ((τ.map im)⁻¹).map ofReal) = 1 := by
    rw [← aux_lem_8691, MatrixDetNs53.aux_eq_lem_6691, Matrix.smul_mul, Matrix.mul_smul, h_step_17688, smul_smul,
      mul_inv_cancel₀ (by simp), one_smul]
  exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse hw)

private theorem aux_eq_lem_5014 (τ₀ s : aux_sym_3628 g) :
    toC (auxDef_3694 τ₀ s) * aux_sym_1179 τ₀ = aux_sym_1179 (aux_sym_2528 τ₀) * (s * (τ₀ - aux_sym_2528 τ₀)) := by
  rw [MatrixDetNs53.complex_eq_lem_374, Matrix.add_mul, MatrixDetNs53.complex_eq_lem_45]
  simp only [aux_sym_6817, Matrix.mul_assoc, MatrixDetNs53.aux_eq_zero_lem_913, Matrix.mul_zero, add_zero, aux_lem_8691]

private theorem eq_of_det_lem_26 {τ₀ s : aux_sym_3628 g} (h : τ₀ ∈ aux_sym_5808 g)
    (hd : ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s).det ≠ 0) :
    toC (1 + auxDef_3694 τ₀ s) * aux_sym_1179 τ₀ = aux_sym_1179 (auxDef_12087 τ₀ s) * (1 + s * (τ₀ - aux_sym_2528 τ₀)) := by
  have h1 := aux_eq_lem_12030 h
  have h2 : ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s)⁻¹ * ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s) = 1 :=
    Matrix.nonsing_inv_mul _ (Ne.isUnit hd)
  have h3 : ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s)⁻¹ * (1 + s * (τ₀ - aux_sym_2528 τ₀)) = τ₀ - aux_sym_2528 τ₀ := by
    have : 1 + s * (τ₀ - aux_sym_2528 τ₀) = ((τ₀ - aux_sym_2528 τ₀)⁻¹ + s) * (τ₀ - aux_sym_2528 τ₀) := by
      rw [Matrix.add_mul, h1]
    rw [this, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  have top : auxDef_12087 τ₀ s * (1 + s * (τ₀ - aux_sym_2528 τ₀)) = τ₀ + aux_sym_2528 τ₀ * (s * (τ₀ - aux_sym_2528 τ₀)) := by
    rw [auxDef_12087, Matrix.add_mul, h3, Matrix.mul_add, Matrix.mul_one]
    abel
  rw [MatrixDetNs53.aux_eq_lem_1686, MatrixDetNs53.aux_eq_lem_3985, Matrix.add_mul, Matrix.one_mul, aux_eq_lem_5014]
  simp only [aux_sym_1179, fromRows_mul, Matrix.one_mul, top]
  ext i j
  rcases i with i | i <;> simp

theorem aux_eq_lem_1764 {τ₀ : aux_sym_3628 g} (h : τ₀ ∈ aux_sym_5808 g) {s : aux_sym_3628 g} (hs : s ∈ aux_sym_8326 τ₀) :
    aux_sym_822 (auxDef_12087 τ₀ s) * (1 + auxDef_3694 τ₀ s) = (1 + auxDef_3694 τ₀ s) * aux_sym_822 τ₀ := by
  obtain ⟨hu, -, hd⟩ := (aux_lem_3374 g τ₀ h).2.1 s hs
  have key := eq_of_det_lem_26 h hd
  apply MatrixDetNs53.aux_eq_lem_6828 h
  have lhs : toC (aux_sym_822 (auxDef_12087 τ₀ s) * (1 + auxDef_3694 τ₀ s)) * aux_sym_1179 τ₀ =
      I • (aux_sym_1179 (auxDef_12087 τ₀ s) * (1 + s * (τ₀ - aux_sym_2528 τ₀))) := by
    rw [MatrixDetNs53.aux_sym_1751, Matrix.mul_assoc, key, ← Matrix.mul_assoc, MatrixDetNs53.aux_eq_lem_7686 hu,
      Matrix.smul_mul]
  have rhs : toC ((1 + auxDef_3694 τ₀ s) * aux_sym_822 τ₀) * aux_sym_1179 τ₀ =
      I • (aux_sym_1179 (auxDef_12087 τ₀ s) * (1 + s * (τ₀ - aux_sym_2528 τ₀))) := by
    rw [MatrixDetNs53.aux_sym_1751, Matrix.mul_assoc, MatrixDetNs53.aux_eq_lem_7686 h, Matrix.mul_smul, key]
  rw [lhs, rhs]

end aux_sym_9078.MatrixDetNs33
