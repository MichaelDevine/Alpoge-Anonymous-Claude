module
public import Proofs.Matrix.MatrixDetComplex24
import Proofs.Measure.MeasureIntegrableIntegralLe
import Proofs.Matrix.MatrixComplexContinuousLe2
import Proofs.Measure.MeasureIntegrableIntegralLe11
import Proofs.Matrix.MatrixDetComplexEq19

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex Filter Topology

private lemma of_matrix_complex_lem_133 {g M : ℕ} (hM : 0 < M) (σ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) :
    aux_sym_3667 M σ z ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : aux_sym_10374 g M) =
      matrixComplexExpDef_12 σ 0 0 z := by
  rw [eq_of_matrix_complex_lem_252]
  have h0 : complexDef_611 M (fun _ : Fin g => (⟨0, hM⟩ : Fin M)) = 0 := by
    funext j; simp [complexDef_611]
  simp only [h0]

theorem aux_lem_1931 (hL : matrixDetComplexDef_17)
    (hS : matrixDetComplexDef_72) : matrixDetComplexDef_25 := by
  intro g
  obtain ⟨K₁, hK₁, hL'⟩ := hL g
  obtain ⟨K₂, hK₂, hS'⟩ := hS g
  refine ⟨2 * K₁ * K₂, by positivity, fun M hM aux_sym_2075 γ hγ hcong τ hτ A h hθ => ?_⟩
  obtain ⟨-, rfl⟩ := hL' M hM (dvd_trans ⟨2 * K₂, by ring⟩ aux_sym_2075) γ hγ hcong τ hτ A h hθ
  have h_step_21821 : AuxNs5772 K₂ γ := fun i j =>
    dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_trans ⟨2 * K₁, by ring⟩ aux_sym_2075)) (hcong i j)
  have h_step_50112 : 2 ∣ M := dvd_trans ⟨K₁ * K₂, by ring⟩ aux_sym_2075
  have hsq := hS' γ hγ h_step_21821 τ hτ
  have hτ' : AuxNs1421 (matrixComplexDef_3 γ τ) := (aux_lem_33507 g γ hγ τ hτ).2.1
  set P := (matrixComplexDef_27 γ τ)⁻¹ᵀ with hP
  set d := (matrixComplexDef_27 γ τ).det with hd
  set E : (Fin g → ℂ) → ℂ := fun z => exp (2 * Real.pi * I * (z ⬝ᵥ
    ((γ.map (Int.cast : ℤ → ℂ)).toBlocks₂₁ᵀ * P) *ᵥ z)) with hE
  set c₀ : aux_sym_10374 g M := (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) with hc₀
  have aux_sym_5270 : ∀ z, (h z ^ 2 - d * E z) * matrixComplexExpDef_12 τ 0 0 z ^ 2 = 0 := by
    intro z
    have e := hθ z c₀
    rw [hc₀, of_matrix_complex_lem_133, of_matrix_complex_lem_133] at e
    have e2 := hsq z
    rw [e] at e2
    simp only [hE]
    linear_combination e2
  obtain ⟨c₁, hc₁⟩ := aux_lem_33120 g M h_step_50112 hM τ hτ
  set Φ : (Fin g → ℂ) → ℂ := fun z => aux_sym_3667 M (matrixComplexDef_3 γ τ) (P *ᵥ z) c₁ ^ 2 -
    d * E z * aux_sym_3667 M τ z c₁ ^ 2 with hΦ
  have h_step_50637 : ∀ z, Φ z * matrixComplexExpDef_12 τ 0 0 z ^ 2 = 0 := by
    intro z
    simp only [hΦ]
    rw [hθ z c₁]
    linear_combination aux_sym_3667 M τ z c₁ ^ 2 * aux_sym_5270 z
  have h_step_7858 : Continuous Φ := by
    have h1 : Continuous fun w => aux_sym_3667 M (matrixComplexDef_3 γ τ) w c₁ :=
      continuousOn_univ.mp (aux_lem_15788 g M _ hτ' c₁).continuousOn
    have h2 : Continuous fun w => aux_sym_3667 M τ w c₁ :=
      continuousOn_univ.mp (aux_lem_15788 g M _ hτ c₁).continuousOn
    have h3 : Continuous E := by
      simp only [hE]
      exact Complex.continuous_exp.comp (continuous_const.mul
        (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)))
    exact ((h1.comp (continuous_const.matrix_mulVec continuous_id)).pow 2).sub
      ((continuous_const.mul h3).mul (h2.pow 2))
  have h_step_25427 : ∃ᶠ z in 𝓝 (0 : Fin g → ℂ), matrixComplexExpDef_12 τ 0 0 z ≠ 0 := by
    by_contra aux_sym_8036
    rw [Filter.not_frequently] at aux_sym_8036
    have aux_sym_398 : (fun z => aux_sym_3667 M τ z c₀) =ᶠ[𝓝 0] 0 :=
      aux_sym_8036.mono fun z hz => by simpa [hc₀, of_matrix_complex_lem_133] using hz
    have aux_sym_6647 := (aux_lem_15788 g M τ hτ c₀).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ 0) aux_sym_398
    obtain ⟨z, hz⟩ := aux_lem_32920 g M τ hτ c₀
    exact hz (aux_sym_6647 (Set.mem_univ z))
  have h_step_6692 : Φ 0 = 0 := by
    by_contra aux_sym_8036
    have aux_sym_398 : ∀ᶠ z in 𝓝 (0 : Fin g → ℂ), Φ z ≠ 0 := h_step_7858.continuousAt.eventually_ne aux_sym_8036
    obtain ⟨z, hz₁, hz₂⟩ := (h_step_25427.and_eventually aux_sym_398).exists
    exact mul_ne_zero hz₂ (pow_ne_zero 2 hz₁) (h_step_50637 z)
  have h_step_4308 : E 0 = 1 := by simp [hE]
  have e1 := hθ 0 c₁
  rw [mulVec_zero] at e1
  simp only [hΦ, h_step_4308, mulVec_zero, mul_one] at h_step_6692
  have h_step_24320 : aux_sym_3667 M τ 0 c₁ ≠ 0 := hc₁
  have key : (h 0 ^ 2 - d) * aux_sym_3667 M τ 0 c₁ ^ 2 = 0 := by
    linear_combination h_step_6692 -
      (aux_sym_3667 M (matrixComplexDef_3 γ τ) 0 c₁ + h 0 * aux_sym_3667 M τ 0 c₁) * e1
  rcases mul_eq_zero.mp key with h' | h'
  · exact sub_eq_zero.mp h'
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h') h_step_24320

end aux_sym_5167.aux_sym_6953

