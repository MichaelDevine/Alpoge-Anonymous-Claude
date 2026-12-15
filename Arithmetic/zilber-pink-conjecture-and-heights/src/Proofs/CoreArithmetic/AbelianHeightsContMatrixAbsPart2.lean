module

public import Proofs.CoreArithmetic.AbelianHeightsMatrixExistsPred196
public import Proofs.MatrixLinear.AbelianHeightsAbsSumLePart3
public import Proofs.CoreArithmetic.AbelianHeightsMatrixMatrix178

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

variable {g : ℕ}

private theorem cont_matrix_abs_eq_lem_4 (M : ℕ) (c : CoreArithmeticNs3768 g M) :
    ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => matrixDef_362 M p.1 p.2 c)
      {p | Siegel p.1} := by
  rintro ⟨τ₀, z₀⟩ h_step_hyp_15398
  obtain ⟨ε, hε, -, hC⟩ := matrix_linear_eq_lem_914 g M τ₀ h_step_hyp_15398
  have hF := ((hC c).continuousOn).continuousAt (x := ((0 : matrixDef_580 g → ℂ), z₀))
    (prod_mem_nhds (Metric.ball_mem_nhds 0 hε) Filter.univ_mem)
  have hφ : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      (matrixMatrixDef_178 (p.1 - τ₀), p.2) := by
    refine Continuous.prodMk (continuous_pi fun q => ?_) continuous_snd
    simp only [matrixMatrixDef_178, Matrix.sub_apply]
    split_ifs <;> fun_prop
  have h0 : (matrixMatrixDef_178 (τ₀ - τ₀), z₀) = ((0 : matrixDef_580 g → ℂ), z₀) := by
    congr 1
    funext q
    simp [matrixMatrixDef_178]
  refine ((hF.comp_of_eq hφ.continuousAt h0).continuousWithinAt).congr (fun p hp => ?_) ?_
  · change matrixDef_362 M p.1 p.2 c =
      matrixDef_362 M (τ₀ + IsMatrixSumLePred2 (matrixMatrixDef_178 (p.1 - τ₀))) p.2 c
    rw [core_arithmetic_eq_of_matrix_lem_454 (hp.1.sub h_step_hyp_15398.1), add_sub_cancel]
  · change matrixDef_362 M τ₀ z₀ c =
      matrixDef_362 M (τ₀ + IsMatrixSumLePred2 (matrixMatrixDef_178 (τ₀ - τ₀))) z₀ c
    rw [core_arithmetic_eq_of_matrix_lem_454 (h_step_hyp_15398.1.sub h_step_hyp_15398.1), add_sub_cancel]

theorem cont_matrix_abs_eq_lem_8 : IsContMatrixAbsEqPred := by
  intro g M
  have hθ : ∀ c : CoreArithmeticNs3768 g M, ContinuousOn
      (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => matrixDef_362 M p.1 p.2.1 c)
      {p | Siegel p.1} := fun c =>
    (cont_matrix_abs_eq_lem_4 M c).comp (f := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (p.1, p.2.1))
      (s := {p | Siegel p.1}) (by fun_prop : Continuous _).continuousOn fun _ hp => hp
  have hθ₀ : ∀ c : CoreArithmeticNs3768 g M, ContinuousOn
      (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => matrixDef_362 M p.1 0 c)
      {p | Siegel p.1} := fun c =>
    (cont_matrix_abs_eq_lem_4 M c).comp (f := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (p.1, (0 : Fin g → ℂ)))
      (s := {p | Siegel p.1}) (by fun_prop : Continuous _).continuousOn fun _ hp => hp
  have hs : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => p.2.2.1 := by
    fun_prop
  have hr : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => p.2.2.2 := by
    fun_prop
  refine continuousOn_pi.2 fun x => ?_
  rcases x with c | c
  · exact (hs.continuousOn.mul (hθ₀ c)).congr fun p _ => by
      simp [matrixDef_34, matrixDef_484, matrixDef_668]
  · exact (hr.continuousOn.mul (hθ c)).congr fun p _ => by simp [matrixDef_34]

end Arithmetic2.AbelianHeights
