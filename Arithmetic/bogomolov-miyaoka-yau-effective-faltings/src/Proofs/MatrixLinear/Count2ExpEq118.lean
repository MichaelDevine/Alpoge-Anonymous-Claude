import Proofs.MatrixLinear.Count2MvpolyPolySubmodule

noncomputable section

namespace Arithmetic2.MilnorWood.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic (Space2 matrixNormSumDef)

namespace MatrixLinearNs2378

theorem exp_eq_lem_118 {X : Type} {n : ℕ} (U : MatrixLinearNs626 X n) (m : ℕ) (x : X) :
    U.convexMeasureDef_24 (fun (_ : Unit) (_ : X) => (1 : ℂ)) 0 m x =
      ENNReal.ofReal (Real.exp (-(((m : ℕ) : ℝ) • U.α) x)) := by
  have hpos : 0 < 1 + matrixNormSumDef (U.p x) := by
    have : 0 ≤ matrixNormSumDef (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  simp only [MatrixLinearNs626.convexMeasureDef_24, neg_zero, ENNReal.rpow_zero, one_mul, Pi.smul_apply, smul_eq_mul,
    MatrixLinearNs626.α]
  congr 1
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpos]

end MatrixLinearNs2378

theorem MatrixLinearNs2378 : IsMatrixLinearEqPred796 := by
  intro l hP n X _ U hU
  obtain ⟨C, hC⟩ := hP n
  obtain ⟨E, c', hE⟩ := l.pointwise n X U Unit (fun _ => U.α) hU
    (fun _ => Submodule.subset_span (l.matrix_linear_prop_of_norm_lem_16 n X U hU).2.2.2.2.2.2.1)
  refine ⟨n + 1 + c', fun x₀ hx₀ => ?_⟩
  have hg : 0 < cont_measurable_norm_eq_lem (fun (_ : Unit) (_ : X) => (1 : ℂ)) x₀ := by
    simp [cont_measurable_norm_eq_lem, matrixNormSumDef]
  obtain ⟨F, hF, hF0, val_fld_1424, -⟩ := hC X U Unit (fun _ _ => 1) 0 hU
    (fun _ O _ _ => (differentiableOn_const (1 : ℂ) : DifferentiableOn ℂ (fun _ => (1 : ℂ)) O))
    le_rfl x₀ hx₀ hg
  set φ : X → ℝ := ((n + 1 : ℕ) : ℝ) • U.α with hφ
  have h_mem_hyp_1132 : F ∈ U.matrix_linear_eventually_lem_2 φ := by
    have hd : U.convexMeasureDef_24 (fun (_ : Unit) (_ : X) => (1 : ℂ)) 0 (n + 1) =
        fun x => ENNReal.ofReal (Real.exp (-φ x)) :=
      funext (MatrixLinearNs2378.exp_eq_lem_118 U (n + 1))
    show F ∈ U.submoduleDef_2 _
    rw [← hd]
    exact hF
  have h_surj_hyp_32 : φ ∈ Submodule.span ℝ (range fun (_ : Unit) => U.α) :=
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
  have hh := hE φ h_surj_hyp_32 F h_mem_hyp_1132
  set h : X → ℂ := fun x => MvPolynomial.eval (U.p x) U.Δ ^ E * F x with h_step_hyp_46598
  set k : ℂ := (MvPolynomial.eval (U.p x₀) U.Δ ^ E)⁻¹ with hk
  have coeff_ne_zero_of_val_lem : MvPolynomial.eval (U.p x₀) U.Δ ^ E ≠ 0 := pow_ne_zero _ (hU.2.1 x₀ hx₀)
  have h_mem_hyp_2074 := (l.mass n X U hU).2.2.1 (φ + (c' : ℝ) • U.α)
  have hf : k • h ∈ U.core_arithmetic_eq_lem_244 (φ + (c' : ℝ) • U.α) := by
    rw [← h_mem_hyp_2074]
    exact Submodule.smul_mem _ k (Submodule.subset_span hh)
  have hψ : (((n + 1 + c' : ℕ) : ℝ) • U.α) = φ + (c' : ℝ) • U.α := by
    funext x
    simp only [hφ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  refine ⟨k • h, hψ ▸ hf, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, h_step_hyp_46598, hF0, mul_one, hk]
    exact inv_mul_cancel₀ coeff_ne_zero_of_val_lem
  · intro x hx h_step_hyp_18298
    simp only [Pi.smul_apply, smul_eq_mul, h_step_hyp_46598, val_fld_1424 x hx h_step_hyp_18298, mul_zero]

end Arithmetic2.MilnorWood.Count2
