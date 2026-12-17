import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixSubmodule28
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace aux_sym_2832.aux_sym_5475.aux_sym_2937
open Matrix Complex Filter Topology Metric aux_sym_9078 aux_sym_9078.aux_sym_5475 aux_sym_2832.aux_sym_5475

theorem aux_eq_lem_7322 {g : ℕ} (γ : aux_sym_5458 g) : aux_sym_2041 ℝ γ⁻¹ * aux_sym_2041 ℝ γ = 1 := by
  have h : ((γ⁻¹ * γ : aux_sym_5458 g) : AuxNs196 g ℤ) = 1 := by rw [inv_mul_cancel]; rfl
  have h2 : (((γ⁻¹ : aux_sym_5458 g) : AuxNs196 g ℤ) * (γ : AuxNs196 g ℤ)).map (Int.castRingHom ℝ) = 1 := by
    rw [show ((γ⁻¹ : aux_sym_5458 g) : AuxNs196 g ℤ) * (γ : AuxNs196 g ℤ) = ((γ⁻¹ * γ : aux_sym_5458 g) : AuxNs196 g ℤ) from rfl, h]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [Matrix.map_mul] at h2
  exact h2

theorem matrix_eq_lem_276 (g : ℕ) : (Matrix.J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = Matrix.J (Fin g) ℝ := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.J, Matrix.one_apply, apply_ite]

theorem matrix_eq_lem_259 {g : ℕ} (γ : aux_sym_5458 g) : (aux_sym_2041 ℝ γ)ᵀ * Matrix.J (Fin g) ℝ * aux_sym_2041 ℝ γ = Matrix.J (Fin g) ℝ := by
  have h : (γ : AuxNs196 g ℤ)ᵀ * Matrix.J (Fin g) ℤ * (γ : AuxNs196 g ℤ) = Matrix.J (Fin g) ℤ :=
    SymplecticGroup.mem_iff'.1 γ.2
  have h2 := congrArg (fun M : AuxNs196 g ℤ => M.map (Int.castRingHom ℝ)) h
  simp only [Matrix.map_mul] at h2
  rw [Matrix.transpose_map] at h2
  have aux_sym_5952 : (Matrix.J (Fin g) ℤ).map (Int.castRingHom ℝ) = Matrix.J (Fin g) ℝ := matrix_eq_lem_276 g
  rw [aux_sym_5952] at h2
  exact h2

def aux_sym_10432 (g : ℕ) : aux_sym_8611 g → aux_sym_8611 g → MvPolynomial (aux_sym_8611 g × aux_sym_8611 g) ℝ :=
  fun i j => ∑ k, MvPolynomial.C ((-Matrix.J (Fin g) ℝ) i k) * MvPolynomial.X (k, j)

theorem matrix_eq_lem_260 {g : ℕ} (J : AuxNs196 g ℝ) : mvpolyMatrixDef_2 (aux_sym_10432 g) J = -Matrix.J (Fin g) ℝ * J := by
  ext i j
  simp [mvpolyMatrixDef_2, aux_sym_10432, Matrix.mul_apply, map_sum]

theorem aux_lem_25183 : auxDef_12559 := by
  intro u1 aux_sym_7167 aux_sym_725 aux_sym_5151 g
  have h_step_16957 : ∀ v ∈ aux_sym_7103 g, aux_sym_10930 v * aux_sym_10930 v = -1 := fun v aux_sym_6589 => (aux_sym_7167 g (sym v) aux_sym_6589).2.1.1
  have hpos : ∀ v ∈ aux_sym_7103 g, (-(Matrix.J (Fin g) ℝ * aux_sym_10930 v)).PosDef := fun v aux_sym_6589 => (aux_sym_7167 g (sym v) aux_sym_6589).2.1.2.2
  refine ⟨⟨MvpolyMatrixLinearMapStruct.mk (MonoidHom.mk (OneHom.mk (fun γ : aux_sym_5458 g => (γ : AuxNs196 g ℤ)) rfl) fun _ _ => rfl) LinearMap.id
      (aux_sym_10432 g) ?_ ?_ ?_, fun _ => rfl, fun _ => rfl, fun v => ?_⟩,
    ⟨MvpolyMatrixLinearMapStruct.mk 1 0 (fun _ _ => 1) ?_ ?_ ?_, fun _ => rfl, fun _ => rfl⟩⟩
  · intro v aux_sym_6589
    rw [matrix_eq_lem_260, neg_mul]
    exact hpos v aux_sym_6589
  · intro γ v aux_sym_6589
    change (aux_sym_2041 ℝ γ)ᵀ * mvpolyMatrixDef_2 (aux_sym_10432 g) (aux_sym_10930 (auxDef_2809 γ v)) * aux_sym_2041 ℝ γ = mvpolyMatrixDef_2 (aux_sym_10432 g) (aux_sym_10930 v)
    rw [matrix_eq_lem_260, matrix_eq_lem_260, ((aux_sym_725 g).2.2 γ).2 v aux_sym_6589]
    unfold auxDef_13176
    have e : (aux_sym_2041 ℝ γ)ᵀ * (-Matrix.J (Fin g) ℝ * (aux_sym_2041 ℝ γ * aux_sym_10930 v * aux_sym_2041 ℝ γ⁻¹)) * aux_sym_2041 ℝ γ =
        -((aux_sym_2041 ℝ γ)ᵀ * Matrix.J (Fin g) ℝ * aux_sym_2041 ℝ γ) * aux_sym_10930 v * (aux_sym_2041 ℝ γ⁻¹ * aux_sym_2041 ℝ γ) := by noncomm_ring
    rw [e, matrix_eq_lem_259, aux_eq_lem_7322, mul_one]
  · intro v aux_sym_6589 w
    have hf : ∀ y, mvpolyMatrixDef_2 (aux_sym_10432 g) (aux_sym_10930 y) = -Matrix.J (Fin g) ℝ * aux_sym_10930 y := fun y => matrix_eq_lem_260 _
    simp only [hf]
    obtain ⟨-, hd⟩ := (u1 ℝ (complexDef_360 g) (aux_sym_7103 g)).1 (aux_sym_8611 g) (aux_sym_8611 g) (aux_sym_8611 g) (fun _ => -Matrix.J (Fin g) ℝ) aux_sym_10930
      (fun i j => analyticOnNhd_const) (aux_sym_725 g).2.1
    rw [hd v aux_sym_6589 w, (aux_sym_5151 g v aux_sym_6589 w).1]
    have h0 : aux_sym_1133 ℝ (fun _ : complexDef_360 g => -Matrix.J (Fin g) ℝ) v w = 0 := by
      ext i j
      simp [aux_sym_1133]
    rw [h0, zero_mul, zero_add]
    change -Matrix.J (Fin g) ℝ * aux_sym_1133 ℝ aux_sym_10930 v w = -Matrix.J (Fin g) ℝ * aux_sym_10930 v * -(aux_sym_10930 v * aux_sym_1133 ℝ aux_sym_10930 v w)
    have e : -Matrix.J (Fin g) ℝ * aux_sym_10930 v * -(aux_sym_10930 v * aux_sym_1133 ℝ aux_sym_10930 v w) =
        Matrix.J (Fin g) ℝ * (aux_sym_10930 v * aux_sym_10930 v) * aux_sym_1133 ℝ aux_sym_10930 v w := by noncomm_ring
    rw [e, h_step_16957 v aux_sym_6589]
    noncomm_ring
  · exact matrix_eq_lem_260 _ |>.trans (neg_mul _ _)
  · intro v _
    have : mvpolyMatrixDef_2 (g := g) (fun _ _ : Unit => (1 : MvPolynomial (aux_sym_8611 g × aux_sym_8611 g) ℝ)) (aux_sym_10930 v) = 1 := by
      ext i j
      simp [mvpolyMatrixDef_2, Subsingleton.elim i j]
    rw [this]
    exact Matrix.PosDef.one
  · intro γ v _
    simp [mvpolyMatrixDef_2]
  · intro v _ w
    simp [mvpolyMatrixDef_2, aux_sym_1133] <;> rfl

end aux_sym_2832.aux_sym_5475.aux_sym_2937
