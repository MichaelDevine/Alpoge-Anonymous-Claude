import Mathlib
import Proofs.MvPolynomial.MvpolyPolyMatrix59

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078.aux_sym_5475.MatrixComplexNs
open Matrix

variable {g : ℕ}

lemma aux_lem_21210 (v : complexDef_360 g) : (sym v).IsSymm := by
  ext i j
  simp only [sym, transpose_apply, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [dite_eq_right (not_le.mpr h), dite_eq_left h.le]
  · rfl
  · rw [dite_eq_left h.le, dite_eq_right (not_le.mpr h)]

lemma aux_eq_lem_14727 (v w : complexDef_360 g) : sym (v + w) = sym v + sym w := by
  ext i j
  simp only [sym, of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> rfl

lemma eq_of_complex_lem_64 (c : ℂ) (v : complexDef_360 g) : sym (c • v) = c • sym v := by
  ext i j
  simp only [sym, of_apply, Matrix.smul_apply, Pi.smul_apply]
  split_ifs <;> rfl

lemma aux_eq_zero_lem_1419 : sym (0 : complexDef_360 g) = 0 := by
  ext i j
  simp only [sym, of_apply, Pi.zero_apply, Matrix.zero_apply]
  split_ifs <;> rfl

lemma norm_le_lem_247 (w : complexDef_360 g) (i j : Fin g) : ‖sym w i j‖ ≤ ‖w‖ := by
  simp only [sym, of_apply]
  split_ifs <;> exact norm_le_pi_norm w _

lemma norm_le_lem_264 (x y : Fin g → ℂ) : ‖x ⬝ᵥ y‖ ≤ g * (‖x‖ * ‖y‖) :=
  calc ‖x ⬝ᵥ y‖ = ‖∑ i, x i * y i‖ := rfl
    _ ≤ ∑ i, ‖x i * y i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin g, ‖x‖ * ‖y‖ := Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg _)
    _ = g * (‖x‖ * ‖y‖) := by simp

lemma norm_le_of_complex_lem_108 (w : complexDef_360 g) (x : Fin g → ℂ) : ‖sym w *ᵥ x‖ ≤ g * (‖w‖ * ‖x‖) :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    calc ‖(sym w *ᵥ x) i‖ = ‖∑ j, sym w i j * x j‖ := rfl
      _ ≤ ∑ j, ‖sym w i j * x j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin g, ‖w‖ * ‖x‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (norm_le_lem_247 w i j) (norm_le_pi_norm x j) (norm_nonneg _)
          (norm_nonneg _)
      _ = g * (‖w‖ * ‖x‖) := by simp

lemma eq_of_complex_lem_152 {τ : aux_sym_3628 g} (hτ : τ.IsSymm) (x z : Fin g → ℂ) :
    x ⬝ᵥ τ *ᵥ z = z ⬝ᵥ τ *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]

end aux_sym_9078.aux_sym_5475.MatrixComplexNs
