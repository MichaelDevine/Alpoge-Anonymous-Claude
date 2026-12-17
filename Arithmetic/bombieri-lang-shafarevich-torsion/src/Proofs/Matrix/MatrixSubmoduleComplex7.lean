import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet115

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace aux_sym_9078.aux_sym_5475

private lemma aux_lem_5338 {g : ℕ} (x y : AuxNs196 g ℚ) :
    (x * y - y * x).map (Rat.cast : ℚ → ℝ) =
      x.map (Rat.cast : ℚ → ℝ) * y.map (Rat.cast : ℚ → ℝ) -
        y.map (Rat.cast : ℚ → ℝ) * x.map (Rat.cast : ℚ → ℝ) := by
  rw [← Rat.coe_castHom, Matrix.map_sub, Matrix.map_mul, Matrix.map_mul]
  all_goals simp

private lemma aux_lem_14244 {g : ℕ} {x : AuxNs196 g ℚ} (hx : auxDef_7669 x) : auxDef_7669 (x.map (Rat.cast : ℚ → ℝ)) := by
  have h := congrArg (fun A : AuxNs196 g ℚ => A.map (Rat.castHom ℝ)) hx
  simp only [auxDef_7669] at h ⊢
  rw [Matrix.map_add, Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, Matrix.map_J,
    Matrix.map_zero] at h
  · simpa using h
  all_goals simp

theorem aux_lem_1468 : auxDef_10251 := by
  intro g 𝔫
  refine ⟨fun a ha b hb => ?_, fun h_step_32601 a ha => ?_⟩
  · refine Submodule.span_induction₂ (p := fun a b _ _ => a * b - b * a ∈
      submoduleDef_92 (𝔫 : Set (AuxNs196 g ℚ))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
    · rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      rw [← aux_lem_5338]
      refine Submodule.subset_span ⟨x * y - y * x, ?_, rfl⟩
      have := 𝔫.lie_mem hx hy
      rwa [Ring.lie_def] at this
    · intro y _
      simp
    · intro x _
      simp
    · intro x y z _ _ _ hxz hyz
      have e : (x + y) * z - z * (x + y) = (x * z - z * x) + (y * z - z * y) := by noncomm_ring
      rw [e]
      exact add_mem hxz hyz
    · intro x y z _ _ _ hxy hxz
      have e : x * (y + z) - (y + z) * x = (x * y - y * x) + (x * z - z * x) := by noncomm_ring
      rw [e]
      exact add_mem hxy hxz
    · intro r x y _ _ hxy
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
      exact Submodule.smul_mem _ r hxy
    · intro r x y _ _ hxy
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
      exact Submodule.smul_mem _ r hxy
  · refine Submodule.span_induction (p := fun a _ => auxDef_7669 a) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, hx, rfl⟩
      exact aux_lem_14244 (h_step_32601 x hx)
    · simp [auxDef_7669]
    · intro x y _ _ hx hy
      simp only [auxDef_7669] at hx hy ⊢
      rw [transpose_add, add_mul, mul_add,
        show xᵀ * Matrix.J (Fin g) ℝ + yᵀ * Matrix.J (Fin g) ℝ +
            (Matrix.J (Fin g) ℝ * x + Matrix.J (Fin g) ℝ * y) =
          (xᵀ * Matrix.J (Fin g) ℝ + Matrix.J (Fin g) ℝ * x) +
            (yᵀ * Matrix.J (Fin g) ℝ + Matrix.J (Fin g) ℝ * y) by abel, hx, hy, add_zero]
    · intro r x _ hx
      simp only [auxDef_7669] at hx ⊢
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, hx, smul_zero]

end aux_sym_9078.aux_sym_5475
