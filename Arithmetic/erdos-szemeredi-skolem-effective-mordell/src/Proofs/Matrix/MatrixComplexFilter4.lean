module

public import Proofs.Matrix.MatrixComplexEventually3
public import Proofs.Matrix.MatrixComplexDerivLe9
public import Proofs.Matrix.MatrixComplex12

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

variable {g : ℕ}

private theorem matrix_complex_lem_16 (M : ℕ) (c : aux_sym_10374 g M) :
    ContinuousOn (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => aux_sym_3667 M p.1 p.2 c)
      {p | AuxNs1421 p.1} := by
  rintro ⟨τ₀, z₀⟩ h_step_13602
  obtain ⟨ε, hε, -, hC⟩ := aux_lem_2214 g M τ₀ h_step_13602
  have hF := ((hC c).continuousOn).continuousAt (x := ((0 : auxDef_8359 g → ℂ), z₀))
    (prod_mem_nhds (Metric.ball_mem_nhds 0 hε) Filter.univ_mem)
  have hφ : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      (matrixComplexDef_112 (p.1 - τ₀), p.2) := by
    refine Continuous.prodMk (continuous_pi fun q => ?_) continuous_snd
    simp only [matrixComplexDef_112, Matrix.sub_apply]
    split_ifs <;> fun_prop
  have h0 : (matrixComplexDef_112 (τ₀ - τ₀), z₀) = ((0 : auxDef_8359 g → ℂ), z₀) := by
    congr 1
    funext q
    simp [matrixComplexDef_112]
  refine ((hF.comp_of_eq hφ.continuousAt h0).continuousWithinAt).congr (fun p hp => ?_) ?_
  · change aux_sym_3667 M p.1 p.2 c =
      aux_sym_3667 M (τ₀ + matrixComplexSumDef_14 (matrixComplexDef_112 (p.1 - τ₀))) p.2 c
    rw [eq_of_matrix_complex_lem_151 (hp.1.sub h_step_13602.1), add_sub_cancel]
  · change aux_sym_3667 M τ₀ z₀ c =
      aux_sym_3667 M (τ₀ + matrixComplexSumDef_14 (matrixComplexDef_112 (τ₀ - τ₀))) z₀ c
    rw [eq_of_matrix_complex_lem_151 (h_step_13602.1.sub h_step_13602.1), add_sub_cancel]

theorem aux_lem_16347 : matrixComplexContinuousDef_3 := by
  intro g M
  have hθ : ∀ c : aux_sym_10374 g M, ContinuousOn
      (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => aux_sym_3667 M p.1 p.2.1 c)
      {p | AuxNs1421 p.1} := fun c =>
    (matrix_complex_lem_16 M c).comp (f := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (p.1, p.2.1))
      (s := {p | AuxNs1421 p.1}) (by fun_prop : Continuous _).continuousOn fun _ hp => hp
  have hθ₀ : ∀ c : aux_sym_10374 g M, ContinuousOn
      (fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => aux_sym_3667 M p.1 0 c)
      {p | AuxNs1421 p.1} := fun c =>
    (matrix_complex_lem_16 M c).comp (f := fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => (p.1, (0 : Fin g → ℂ)))
      (s := {p | AuxNs1421 p.1}) (by fun_prop : Continuous _).continuousOn fun _ hp => hp
  have hs : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => p.2.2.1 := by
    fun_prop
  have hr : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ => p.2.2.2 := by
    fun_prop
  refine continuousOn_pi.2 fun x => ?_
  rcases x with c | c
  · exact (hs.continuousOn.mul (hθ₀ c)).congr fun p _ => by
      simp [aux_sym_534, aux_sym_5297, matrixComplexDef_138]
  · exact (hr.continuousOn.mul (hθ c)).congr fun p _ => by simp [aux_sym_534]

end aux_sym_5167.aux_sym_6953
