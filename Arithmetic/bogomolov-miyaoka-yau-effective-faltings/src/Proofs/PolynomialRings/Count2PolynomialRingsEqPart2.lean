import Proofs.MatrixLinear.Count2MvpolyPolySubmodule

noncomputable section

namespace Arithmetic2.MilnorWood.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space2 matrixNormSumDef)

theorem polynomial_rings_eq_zero_lem_188 (l : CoreArithmeticNs134) (X : Type) [TopologicalSpace X]
    (C : MatrixLinearNs626 X 1) (hC : C.IsMvpolyPolyAbsNeZeroPred2) : C.degree_2 0 = 0 := by
  set f : X → ℂ := fun x => MvPolynomial.eval (C.p x) (1 : MvPolynomial (Fin 1) ℂ) with hf
  have absDef_164 : C.MatrixLinearNs1264 f := (l.matrix_linear_prop_of_norm_lem_16 1 X C hC).1 1
  have coeff_ne_zero_of_val_lem : ∀ x ∈ C.Ω, f x ≠ 0 := fun x _ => by simp [f]
  have h := (l.degree X C hC).2.2.1 f absDef_164 coeff_ne_zero_of_val_lem
  have h_eq_hyp_9734 : (fun x => Real.log (‖f x‖ ^ 2)) = (0 : X → ℝ) := by
    funext x
    simp [f]
  rwa [h_eq_hyp_9734] at h

theorem polynomial_rings_eq_lem_2584 : IsMatrixLinearEqPred692 := by
  intro l hE X _ C B m hC hB hm
  obtain ⟨k, β, e, σ, r, h_mem_hyp_1056⟩ := l.coreArithmeticDef_324 X C hC
  have h1 := hE X C k β e σ r B m hC h_mem_hyp_1056 hB hm
  have h0 := hE X C k β e σ r 0 1 hC h_mem_hyp_1056 (l.matrix_linear_prop_of_norm_lem_16 1 X C hC).2.2.2.2.2.1 le_rfl
  have hz := polynomial_rings_eq_zero_lem_188 l X C hC
  have hα : (0 : X → ℝ) + ((1 : ℕ) : ℝ) • C.α = C.α := by simp
  rw [hα, hz] at h0
  simp only [MatrixLinearNs626.genus]
  push_cast at h0 ⊢
  linarith

end Arithmetic2.MilnorWood.Count2
