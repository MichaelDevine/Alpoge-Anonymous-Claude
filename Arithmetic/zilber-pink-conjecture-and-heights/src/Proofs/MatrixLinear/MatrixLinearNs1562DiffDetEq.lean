import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372DiffOnDiff

set_option autoImplicit false
noncomputable section
open Matrix Complex

namespace MatrixLinearNs2372.MatrixLinearNs1562
variable {g : ℕ}

private theorem diff_det_eq_of_matrix_lem_4 {n : Type} [Fintype n] [DecidableEq n] {f : ℂ → Matrix n n ℂ} {z : ℂ}
    (hf : ∀ i j, DifferentiableAt ℂ (fun w => f w i j) z) :
    DifferentiableAt ℂ (fun w => (f w).det) z := by
  simp only [Matrix.det_apply']
  fun_prop

private theorem diff_eq_of_matrix_lem_24 {n : Type} [Fintype n] [DecidableEq n] {f : ℂ → Matrix n n ℂ} {z : ℂ}
    (hf : ∀ i j, DifferentiableAt ℂ (fun w => f w i j) z) (hz : (f z).det ≠ 0) (i j : n) :
    DifferentiableAt ℂ (fun w => (f w)⁻¹ i j) z := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (DifferentiableAt.inv (diff_det_eq_of_matrix_lem_4 hf) hz).mul (diff_det_eq_of_matrix_lem_4 fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact hf a b

private theorem diff_eq_lem_62 (γ : AbelianHeightsNs14 g ℤ) (σ S : ArtinGaloisNs1088 g) (z : ℂ) (i j : Fin g) :
    DifferentiableAt ℂ (fun w : ℂ => den γ (σ + w • S) i j) z := by
  simp only [den, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem diff_det_eq_lem (γ : AbelianHeightsNs14 g ℤ) (σ S : ArtinGaloisNs1088 g) (z : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => (den γ (σ + w • S)).det) z :=
  diff_det_eq_of_matrix_lem_4 (diff_eq_lem_62 γ σ S z)

private theorem diff_eq_of_det_lem (γ : AbelianHeightsNs14 g ℤ) (σ S : ArtinGaloisNs1088 g) {z : ℂ} (hz : (den γ (σ + z • S)).det ≠ 0)
    (i j : Fin g) : DifferentiableAt ℂ (fun w : ℂ => arithmeticAction γ (σ + w • S) i j) z := by
  have hinv := diff_eq_of_matrix_lem_24 (diff_eq_lem_62 γ σ S z) hz
  simp only [arithmeticAction, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.mul ?_ (hinv k j)
  fun_prop

theorem diff_eq_lem_108 (hL2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) (σ S : ArtinGaloisNs1088 g) {u : ArtinGaloisNs1088 g → ℂ}
    (hu : IsDiffOnDiffMatrixMemPred u) {z : ℂ} (hz : ∀ᶠ w in nhds z, σ + w • S ∈ absDef_314 g) :
    DifferentiableAt ℂ (fun w : ℂ => u (arithmeticAction γ.1 (σ + w • S))) z := by
  obtain ⟨hact, mvpoly_poly_submodule_exists_lem_6, -, hQ⟩ := hL2 g
  have hmem : ∀ τ ∈ absDef_314 g, arithmeticAction γ.1 τ ∈ absDef_314 g := fun τ hτ => by
    rw [hact]; exact ((hQ _ (mvpoly_poly_submodule_exists_lem_6 γ).1).2 τ hτ).1
  have h_step_hyp_21172 : σ + z • S ∈ absDef_314 g := hz.self_of_nhds
  have diff_det_eq_of_matrix_lem_6 : (den γ.1 (σ + z • S)).det ≠ 0 := ((mvpoly_poly_submodule_exists_lem_6 γ).2 _ h_step_hyp_21172).1
  have hh : DifferentiableAt ℂ (fun w : ℂ => fun i j => arithmeticAction γ.1 (σ + w • S) i j) z :=
    differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => diff_eq_of_det_lem γ.1 σ S diff_det_eq_of_matrix_lem_6 i j
  have hmaps : Set.MapsTo (fun w : ℂ => fun i j => arithmeticAction γ.1 (σ + w • S) i j)
      {w | σ + w • S ∈ absDef_314 g} {τ | Matrix.of τ ∈ absDef_314 g} := fun w hw => hmem _ hw
  have h_eq_hyp_4898 := (hu _ (hmaps h_step_hyp_21172)).comp z hh.differentiableWithinAt hmaps
  exact h_eq_hyp_4898.differentiableAt hz

theorem matrix_linear_prop_lem_698 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (hB : Base g M c 𝒯)
    (T : Finset (MatrixLinearNs1568 g M)) : IsDiffOnDiffMatrixMemPred (polynomial_rings_prop_of_mvpoly_poly_lem_412 M T) := by
  intro τ hτ
  show DifferentiableWithinAt ℂ (fun τ => ∏ i ∈ T, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (Matrix.of τ) i) _ τ
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableWithinAt_const _
  | insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hB.artin_galois_prop_lem_1672 a τ hτ).mul ih

theorem matrix_linear_eq_lem_8878 {u v : ArtinGaloisNs1088 g → ℂ} (hu : IsDiffOnDiffMatrixMemPred u) (core_arithmetic_eq_lem_15176 : IsDiffOnDiffMatrixMemPred v) : IsDiffOnDiffMatrixMemPred (fun τ => u τ * v τ) :=
  fun τ hτ => (hu τ hτ).mul (core_arithmetic_eq_lem_15176 τ hτ)

theorem matrix_linear_eq_lem_6936 {u : ArtinGaloisNs1088 g → ℂ} (hu : IsDiffOnDiffMatrixMemPred u) (n : ℕ) : IsDiffOnDiffMatrixMemPred (fun τ => u τ ^ n) :=
  fun τ hτ => (hu τ hτ).pow n

end MatrixLinearNs2372.MatrixLinearNs1562
