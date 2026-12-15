module

public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic318
import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart14
import Proofs.MatrixLinear.AbelianHeightsAbsSumLePart3
import Proofs.ConvexMeasure.AbelianHeightsSumLeMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex CoreArithmeticNs3868

variable {g : ℕ}

private lemma core_arithmetic_eq_of_matrix_lem_108 {τ τ₀ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (h_step_hyp_15398 : τ₀.IsSymm) : matrixSumMatrixDef_22 τ₀ (matrixMatrixDef_178 (τ - τ₀)) = τ := by
  change τ₀ + IsMatrixSumLePred2 (matrixMatrixDef_178 (τ - τ₀)) = τ
  rw [core_arithmetic_eq_of_matrix_lem_454 (hτ.sub h_step_hyp_15398)]
  abel

private lemma cont_matrix_abs_lt_lem : Continuous (matrixMatrixDef_178 (g := g)) := by
  refine continuous_pi fun p => ?_
  unfold matrixMatrixDef_178
  split_ifs <;> fun_prop

private theorem cont_matrix_abs_eq_lem_10 (M : ℕ) (c : CoreArithmeticNs3768 g M) :
    ContinuousOn (fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => matrixDef_362 M x.1 x.2 c)
      {x | Siegel x.1} := by
  intro x₀ hx₀
  have h_step_hyp_14928 : Siegel x₀.1 := hx₀
  obtain ⟨ε, hε, -, hsmooth⟩ := matrix_linear_eq_lem_914 g M x₀.1 h_step_hyp_14928
  let φ : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → (matrixDef_580 g → ℂ) × (Fin g → ℂ) :=
    fun x => (matrixMatrixDef_178 (x.1 - x₀.1), x.2)
  have hφ : Continuous φ :=
    (cont_matrix_abs_lt_lem.comp (continuous_fst.sub continuous_const)).prodMk continuous_snd
  have h0 : matrixMatrixDef_178 (0 : Matrix (Fin g) (Fin g) ℂ) = 0 := by
    funext p
    simp [matrixMatrixDef_178]
  have hmem : φ x₀ ∈ Metric.ball (0 : matrixDef_580 g → ℂ) ε ×ˢ (Set.univ : Set (Fin g → ℂ)) := by
    refine ⟨?_, Set.mem_univ _⟩
    simpa [φ, h0] using hε
  have hG := ((hsmooth c).continuousOn.continuousAt
    ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds hmem)).comp hφ.continuousAt
  refine hG.continuousWithinAt.congr (fun x hx => ?_) ?_
  · have hx' : Siegel x.1 := hx
    simp only [Function.comp_apply, φ, core_arithmetic_eq_of_matrix_lem_108 hx'.1 h_step_hyp_14928.1]
  · simp only [Function.comp_apply, φ, core_arithmetic_eq_of_matrix_lem_108 h_step_hyp_14928.1 h_step_hyp_14928.1]

private lemma cont_eq_of_matrix_lem_6 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_15398 : Siegel τ₀) :
    ContinuousAt (fun τ => (matrixMatrixDef_46 γ τ)⁻¹) τ₀ := by
  have hu := (matrix_linear_eq_lem_14128 g γ hγ τ₀ h_step_hyp_15398).1
  have hd : Continuous (matrixMatrixDef_46 γ) := by
    unfold matrixMatrixDef_46
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  refine (continuousAt_matrix_inv _ ?_).comp hd.continuousAt
  simpa using NormedRing.inverse_continuousAt hu.unit

private lemma cont_eq_of_matrix_lem_4
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_15398 : Siegel τ₀) :
    ContinuousAt (fun τ => (matrixMatrixDef_46 γ τ)⁻¹ᵀ) τ₀ :=
  continuous_id.matrix_transpose.continuousAt.comp (cont_eq_of_matrix_lem_6 hγ h_step_hyp_15398)

private lemma cont_prop_of_matrix_lem_10 {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) {τ₀ : Matrix (Fin g) (Fin g) ℂ} (h_step_hyp_15398 : Siegel τ₀) :
    ContinuousAt (matrixMatrixDef_20 γ) τ₀ := by
  have hn : Continuous (matrixMatrixDef_42 γ) := by
    unfold matrixMatrixDef_42
    exact (continuous_const.matrix_mul continuous_id).add continuous_const
  have hm : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × Matrix (Fin g) (Fin g) ℂ => p.1 * p.2 :=
    continuous_fst.matrix_mul continuous_snd
  exact hm.continuousAt.comp (hn.continuousAt.prodMk (cont_eq_of_matrix_lem_6 hγ h_step_hyp_15398))

private theorem cont_prop_of_matrix_lem_8 {M : ℕ} (hM : 0 < M)
    {γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ} (hγ : γ ∈ symplecticGroup (Fin g) ℤ)
    {ε : CoreArithmeticNs3768 g M → ℂ} (hε : ∀ c, ε c ≠ 0) {S : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hS : ∀ τ, Siegel τ → ∀ z c,
      matrixDef_362 M (matrixMatrixDef_20 γ τ) ((matrixMatrixDef_46 γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (matrixMatrixDef_46 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * matrixDef_362 M τ z c) :
    ContinuousOn S {τ | Siegel τ} := by
  intro τ₀ h_step_hyp_15398
  have h_step_hyp_60550 : Siegel τ₀ := h_step_hyp_15398
  let c₀ : CoreArithmeticNs3768 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)
  obtain ⟨z₀, hz₀⟩ := convex_measure_eq_lem_7588 g M τ₀ h_step_hyp_60550 c₀
  have hθ := cont_matrix_abs_eq_lem_10 M c₀
  have hP := cont_eq_of_matrix_lem_4 hγ h_step_hyp_60550
  have hden : ContinuousWithinAt (fun τ => matrixDef_362 M τ z₀ c₀) {τ | Siegel τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => matrixDef_362 M x.1 x.2 c₀)
      (f := fun τ => (τ, z₀)) (hθ (τ₀, z₀) h_step_hyp_60550)
      (continuous_id.prodMk continuous_const).continuousWithinAt (fun τ hτ => hτ)
  have h_cont_hyp_126 : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => X *ᵥ z₀ :=
    continuous_id.matrix_mulVec continuous_const
  have mvpoly_poly_coeff_eq_lem_106 : ContinuousAt (fun τ => (matrixMatrixDef_20 γ τ, (matrixMatrixDef_46 γ τ)⁻¹ᵀ *ᵥ z₀))
      τ₀ :=
    (cont_prop_of_matrix_lem_10 hγ h_step_hyp_60550).prodMk (h_cont_hyp_126.continuousAt.comp hP)
  have hnum : ContinuousWithinAt
      (fun τ => matrixDef_362 M (matrixMatrixDef_20 γ τ) ((matrixMatrixDef_46 γ τ)⁻¹ᵀ *ᵥ z₀) c₀)
      {τ | Siegel τ} τ₀ :=
    ContinuousWithinAt.comp
      (g := fun x : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) => matrixDef_362 M x.1 x.2 c₀)
      (f := fun τ => (matrixMatrixDef_20 γ τ, (matrixMatrixDef_46 γ τ)⁻¹ᵀ *ᵥ z₀))
      (hθ _ (matrix_linear_eq_lem_14128 g γ hγ τ₀ h_step_hyp_60550).2.1) mvpoly_poly_coeff_eq_lem_106.continuousWithinAt
      (fun τ (hτ : Siegel τ) => (matrix_linear_eq_lem_14128 g γ hγ τ hτ).2.1)
  have hq : Continuous fun X : Matrix (Fin g) (Fin g) ℂ => exp (Real.pi * I *
      (z₀ ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * X) *ᵥ z₀)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_const.dotProduct
      ((continuous_const.matrix_mul continuous_id).matrix_mulVec continuous_const)))
  have matrix_linear_eq_lem_5150 := (hq.continuousAt.comp hP).continuousWithinAt (s := {τ | Siegel τ})
  have coeff_ne_zero_of_val_lem : ∀ᶠ τ in nhdsWithin τ₀ {τ | Siegel τ}, matrixDef_362 M τ z₀ c₀ ≠ 0 :=
    hden.tendsto.eventually_ne hz₀
  have hR := hnum.div ((matrix_linear_eq_lem_5150.mul continuousWithinAt_const).mul hden)
    (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)
  refine hR.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [coeff_ne_zero_of_val_lem, self_mem_nhdsWithin] with τ hτ h_mem_hyp_1942
    simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ h_mem_hyp_1942 z₀ c₀, eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hτ)]
    ring
  · simp only [Pi.div_apply, Pi.mul_apply, Function.comp_apply]
    rw [hS τ₀ h_step_hyp_60550 z₀ c₀,
      eq_div_iff (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (hε c₀)) hz₀)]
    ring


theorem core_arithmetic_prop_lem_3726 :
    IsCoreArithmeticEqPred576 := by
  intro hT g N hN M hM hKM hNM γ hγ hcong
  obtain ⟨ε, hε0, hε, hτ⟩ := hT g N hN M hM hKM hNM γ hγ hcong
  classical
  let S : Matrix (Fin g) (Fin g) ℂ → ℂ := fun τ => if h : Siegel τ then (hτ τ h).choose else 0
  have hS : ∀ τ, Siegel τ → S τ ≠ 0 ∧ ∀ z c,
      matrixDef_362 M (matrixMatrixDef_20 γ τ) ((matrixMatrixDef_46 γ τ)⁻¹ᵀ *ᵥ z) c =
        S τ * exp (Real.pi * I * (z ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
          (matrixMatrixDef_46 γ τ)⁻¹ᵀ) *ᵥ z)) * ε c * matrixDef_362 M τ z c := by
    intro τ h
    simp only [S, h, ↓reduceDIte]
    exact (hτ τ h).choose_spec
  have hSc := cont_prop_of_matrix_lem_8 hM hγ hε0 (fun τ h => (hS τ h).2)
  have hq : Continuous fun p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) =>
      exp (Real.pi * I * (p.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ * p.1) *ᵥ p.2)) :=
    Complex.continuous_exp.comp (continuous_const.mul (continuous_snd.dotProduct
      ((continuous_const.matrix_mul continuous_fst).matrix_mulVec continuous_snd)))
  refine ⟨ε, fun τ => (matrixMatrixDef_46 γ τ)⁻¹ᵀ,
    fun x => S x.1 * exp (Real.pi * I * (x.2 ⬝ᵥ ((γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ))ᵀ *
      (matrixMatrixDef_46 γ x.1)⁻¹ᵀ) *ᵥ x.2)),
    hε, fun τ h => (cont_eq_of_matrix_lem_4 hγ h).continuousWithinAt,
    fun x hx => ?_, fun τ hτ' z => ⟨mul_ne_zero (hS τ hτ').1 (Complex.exp_ne_zero _), fun c => ?_⟩⟩
  · have hE := hq.continuousAt.comp
      (((cont_eq_of_matrix_lem_4 hγ hx).comp continuousAt_fst).prodMk
        continuousAt_snd)
    exact ((hSc x.1 hx).comp continuousWithinAt_fst (fun y hy => hy)).mul hE.continuousWithinAt
  · exact (hS τ hτ').2 z c

end Arithmetic2.AbelianHeights
