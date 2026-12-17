import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix3

set_option autoImplicit false
noncomputable section
open Matrix Complex

namespace aux_sym_9078.MatrixDetNs30
variable {g : ℕ}

private theorem det_complex_of_matrix_lem_7 {n : Type} [Fintype n] [DecidableEq n] {f : ℂ → Matrix n n ℂ} {z : ℂ}
    (hf : ∀ i j, DifferentiableAt ℂ (fun w => f w i j) z) :
    DifferentiableAt ℂ (fun w => (f w).det) z := by
  simp only [Matrix.det_apply']
  fun_prop

private theorem complex_deriv_of_matrix_lem_29 {n : Type} [Fintype n] [DecidableEq n] {f : ℂ → Matrix n n ℂ} {z : ℂ}
    (hf : ∀ i j, DifferentiableAt ℂ (fun w => f w i j) z) (hz : (f z).det ≠ 0) (i j : n) :
    DifferentiableAt ℂ (fun w => (f w)⁻¹ i j) z := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (DifferentiableAt.inv (det_complex_of_matrix_lem_7 hf) hz).mul (det_complex_of_matrix_lem_7 fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact hf a b

private theorem complex_deriv_lem_124 (γ : AuxNs196 g ℤ) (σ S : aux_sym_3628 g) (z : ℂ) (i j : Fin g) :
    DifferentiableAt ℂ (fun w : ℂ => den γ (σ + w • S) i j) z := by
  simp only [den, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem det_complex_lem (γ : AuxNs196 g ℤ) (σ S : aux_sym_3628 g) (z : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => (den γ (σ + w • S)).det) z :=
  det_complex_of_matrix_lem_7 (complex_deriv_lem_124 γ σ S z)

private theorem complex_deriv_of_det_lem_2 (γ : AuxNs196 g ℤ) (σ S : aux_sym_3628 g) {z : ℂ} (hz : (den γ (σ + z • S)).det ≠ 0)
    (i j : Fin g) : DifferentiableAt ℂ (fun w : ℂ => aux_sym_47 γ (σ + w • S) i j) z := by
  have hinv := complex_deriv_of_matrix_lem_29 (complex_deriv_lem_124 γ σ S z) hz
  simp only [aux_sym_47, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.mul ?_ (hinv k j)
  fun_prop

theorem complex_deriv_of_eventually_lem_13 (hL2 : AuxNs459) (γ : aux_sym_5458 g) (σ S : aux_sym_3628 g) {u : aux_sym_3628 g → ℂ}
    (hu : matrixComplexDerivDef_4 u) {z : ℂ} (hz : ∀ᶠ w in nhds z, σ + w • S ∈ aux_sym_5808 g) :
    DifferentiableAt ℂ (fun w : ℂ => u (aux_sym_47 γ.1 (σ + w • S))) z := by
  obtain ⟨hact, aux_sym_2720, -, hQ⟩ := hL2 g
  have hmem : ∀ τ ∈ aux_sym_5808 g, aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := fun τ hτ => by
    rw [hact]; exact ((hQ _ (aux_sym_2720 γ).1).2 τ hτ).1
  have h_step_18726 : σ + z • S ∈ aux_sym_5808 g := hz.self_of_nhds
  have aux_sym_6395 : (den γ.1 (σ + z • S)).det ≠ 0 := ((aux_sym_2720 γ).2 _ h_step_18726).1
  have hh : DifferentiableAt ℂ (fun w : ℂ => fun i j => aux_sym_47 γ.1 (σ + w • S) i j) z :=
    differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => complex_deriv_of_det_lem_2 γ.1 σ S aux_sym_6395 i j
  have hmaps : Set.MapsTo (fun w : ℂ => fun i j => aux_sym_47 γ.1 (σ + w • S) i j)
      {w | σ + w • S ∈ aux_sym_5808 g} {τ | Matrix.of τ ∈ aux_sym_5808 g} := fun w hw => hmem _ hw
  have h_step_28351 := (hu _ (hmaps h_step_18726)).comp z hh.differentiableWithinAt hmaps
  exact h_step_28351.differentiableAt hz

theorem of_finset_lem_114 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hB : Base g M c 𝒯)
    (T : Finset (aux_sym_6119 g M)) : matrixComplexDerivDef_4 (aux_sym_4076 M T) := by
  intro τ hτ
  show DifferentiableWithinAt ℂ (fun τ => ∏ i ∈ T, aux_sym_9136 M (Matrix.of τ) i) _ τ
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableWithinAt_const _
  | insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hB.aux_sym_5811 a τ hτ).mul ih

theorem of_complex_lem_570 {u v : aux_sym_3628 g → ℂ} (hu : matrixComplexDerivDef_4 u) (aux_sym_6589 : matrixComplexDerivDef_4 v) : matrixComplexDerivDef_4 (fun τ => u τ * v τ) :=
  fun τ hτ => (hu τ hτ).mul (aux_sym_6589 τ hτ)

theorem of_complex_lem_426 {u : aux_sym_3628 g → ℂ} (hu : matrixComplexDerivDef_4 u) (n : ℕ) : matrixComplexDerivDef_4 (fun τ => u τ ^ n) :=
  fun τ hτ => (hu τ hτ).pow n

end aux_sym_9078.MatrixDetNs30
