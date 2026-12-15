module
public import Proofs.CoreArithmetic.AbelianHeightsMatrixDetExists
import Proofs.TorusFourier.AbelianHeightsNormLeMatrix
import Proofs.MatrixLinear.AbelianHeightsMatrixLinearAbsPart5
import Proofs.ConvexMeasure.AbelianHeightsSumLeMatrix
import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart14

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex Filter Topology

private lemma core_arithmetic_eq_of_matrix_lem_884 {g M : ℕ} (hM : 0 < M) (σ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) :
    matrixDef_362 M σ z ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : CoreArithmeticNs3768 g M) =
      sumMatrixDef_6 σ 0 0 z := by
  rw [matrix_linear_eq_of_matrix_lem_1186]
  have h0 : matrixDef_872 M (fun _ : Fin g => (⟨0, hM⟩ : Fin M)) = 0 := by
    funext j; simp [matrixDef_872]
  simp only [h0]

theorem core_arithmetic_prop_lem_272 (hL : IsMatrixDetExistsPred16)
    (hS : IsMatrixDetExistsPred74) : IsMatrixDetExistsPred22 := by
  intro g
  obtain ⟨K₁, hK₁, hL'⟩ := hL g
  obtain ⟨K₂, hK₂, hS'⟩ := hS g
  refine ⟨2 * K₁ * K₂, by positivity, fun M hM log_height_le_lem_26 γ hγ hcong τ hτ A h hθ => ?_⟩
  obtain ⟨-, rfl⟩ := hL' M hM (dvd_trans ⟨2 * K₂, by ring⟩ log_height_le_lem_26) γ hγ hcong τ hτ A h hθ
  have h_step_hyp_24656 : CoreArithmeticNs3394 K₂ γ := fun i j =>
    dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans ⟨2 * K₁, by ring⟩ log_height_le_lem_26)) (hcong i j)
  have h_ne_hyp_404 : 2 ∣ M := dvd_trans ⟨K₁ * K₂, by ring⟩ log_height_le_lem_26
  have hsq := hS' γ hγ h_step_hyp_24656 τ hτ
  have hτ' : Siegel (matrixMatrixDef_20 γ τ) := (matrix_linear_eq_lem_14128 g γ hγ τ hτ).2.1
  set P := (matrixMatrixDef_60 γ τ)⁻¹ᵀ with hP
  set d := (matrixMatrixDef_60 γ τ).det with hd
  set E : (Fin g → ℂ) → ℂ := fun z => exp (2 * Real.pi * I * (z ⬝ᵥ
    ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * P) *ᵥ z)) with hE
  set c₀ : CoreArithmeticNs3768 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) with hc₀
  have linear_recurrence_eq_lem_476 : ∀ z, (h z ^ 2 - d * E z) * sumMatrixDef_6 τ 0 0 z ^ 2 = 0 := by
    intro z
    have e := hθ z c₀
    rw [hc₀, core_arithmetic_eq_of_matrix_lem_884, core_arithmetic_eq_of_matrix_lem_884] at e
    have e2 := hsq z
    rw [e] at e2
    simp only [hE]
    linear_combination e2
  obtain ⟨c₁, hc₁⟩ := torus_fourier_eq_lem_50 g M h_ne_hyp_404 hM τ hτ
  set Φ : (Fin g → ℂ) → ℂ := fun z => matrixDef_362 M (matrixMatrixDef_20 γ τ) (P *ᵥ z) c₁ ^ 2 -
    d * E z * matrixDef_362 M τ z c₁ ^ 2 with hΦ
  have h_step_hyp_57206 : ∀ z, Φ z * sumMatrixDef_6 τ 0 0 z ^ 2 = 0 := by
    intro z
    simp only [hΦ]
    rw [hθ z c₁]
    linear_combination matrixDef_362 M τ z c₁ ^ 2 * linear_recurrence_eq_lem_476 z
  have h_cont_hyp_42 : Continuous Φ := by
    have h1 : Continuous fun w => matrixDef_362 M (matrixMatrixDef_20 γ τ) w c₁ :=
      continuousOn_univ.mp (matrix_linear_eq_lem_6734 g M _ hτ' c₁).continuousOn
    have h2 : Continuous fun w => matrixDef_362 M τ w c₁ :=
      continuousOn_univ.mp (matrix_linear_eq_lem_6734 g M _ hτ c₁).continuousOn
    have h3 : Continuous E := by
      simp only [hE]
      exact Complex.continuous_exp.comp (continuous_const.mul
        (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)))
    exact ((h1.comp (continuous_const.matrix_mulVec continuous_id)).pow 2).sub
      ((continuous_const.mul h3).mul (h2.pow 2))
  have h_frequently_hyp : ∃ᶠ z in 𝓝 (0 : Fin g → ℂ), sumMatrixDef_6 τ 0 0 z ≠ 0 := by
    by_contra coeff_ne_zero_of_val_lem
    rw [Filter.not_frequently] at coeff_ne_zero_of_val_lem
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun z => matrixDef_362 M τ z c₀) =ᶠ[𝓝 0] 0 :=
      coeff_ne_zero_of_val_lem.mono fun z hz => by simpa [hc₀, core_arithmetic_eq_of_matrix_lem_884] using hz
    have witt_subspace_eq_zero_lem_174 := (matrix_linear_eq_lem_6734 g M τ hτ c₀).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ 0) matrix_linear_eq_of_mvpoly_poly_lem_12
    obtain ⟨z, hz⟩ := convex_measure_eq_lem_7588 g M τ hτ c₀
    exact hz (witt_subspace_eq_zero_lem_174 (Set.mem_univ z))
  have h_step_hyp_7622 : Φ 0 = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ z in 𝓝 (0 : Fin g → ℂ), Φ z ≠ 0 := h_cont_hyp_42.continuousAt.eventually_ne coeff_ne_zero_of_val_lem
    obtain ⟨z, hz₁, hz₂⟩ := (h_frequently_hyp.and_eventually matrix_linear_eq_of_mvpoly_poly_lem_12).exists
    exact mul_ne_zero hz₂ (pow_ne_zero 2 hz₁) (h_step_hyp_57206 z)
  have h_step_hyp_4904 : E 0 = 1 := by simp [hE]
  have e1 := hθ 0 c₁
  rw [mulVec_zero] at e1
  simp only [hΦ, h_step_hyp_4904, mulVec_zero, mul_one] at h_step_hyp_7622
  have h_lt_hyp_970 : matrixDef_362 M τ 0 c₁ ≠ 0 := hc₁
  have key : (h 0 ^ 2 - d) * matrixDef_362 M τ 0 c₁ ^ 2 = 0 := by
    linear_combination h_step_hyp_7622 -
      (matrixDef_362 M (matrixMatrixDef_20 γ τ) 0 c₁ + h 0 * matrixDef_362 M τ 0 c₁) * e1
  rcases mul_eq_zero.mp key with h' | h'
  · exact sub_eq_zero.mp h'
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h') h_lt_hyp_970

end Arithmetic2.AbelianHeights

