module
public import Proofs.MvPolynomial.MvpolyMatrixSubmodule14
public import Proofs.Matrix.MatrixSubmonoidComplex

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix

def matrixComplexDef_74 : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      AuxNs5772 (M * N) γ → ∃ ε : aux_sym_10374 g M → ℂ,
        (∀ c c', auxDef_3789 M N c c' → ε c = ε c') ∧
        ∀ τ, AuxNs1421 τ → ∃ (A : Matrix (Fin g) (Fin g) ℂ) (h : (Fin g → ℂ) → ℂ), (∀ z, h z ≠ 0) ∧
          ∀ z c, aux_sym_3667 M (matrixComplexDef_3 γ τ) (A *ᵥ z) c = h z * ε c * aux_sym_3667 M τ z c

theorem aux_lem_8734 (hB : matrixComplexDef_192)
    (hE : matrixComplexDef_118) (h_step_51950 : matrixComplexDerivDef_8) (h_step_8240 : matrixComplexContinuousDef_4)
    (h_step_43811 : matrixComplexDerivDef_30) (hInj : matrixComplexDef_117) (aux_sym_5952 : matrixComplexDef_80)
    (hT : matrixComplexDef_74) (hC : matrixComplexDef_154) :
    matrixComplexDef_125 := by
  intro g
  obtain ⟨K, hK, h_step_21196⟩ := matrix_complex_lt_lem_2 hB hE h_step_51950 h_step_8240 h_step_43811 hInj aux_sym_5952 g
  obtain ⟨K₂, hK₂, hT'⟩ := hT g 2 le_rfl
  refine ⟨2 * K * K₂, by positivity, fun M hM aux_sym_2075 τ₁ τ₂ h₁ h₂ h_step_1732 z => ?_⟩
  obtain ⟨γ, hγ, hcong, hτ⟩ := h_step_21196 M hM (dvd_trans ⟨K₂, rfl⟩ aux_sym_2075) τ₁ τ₂ h₁ h₂ h_step_1732
  have h_step_50112 : 2 ∣ M := dvd_trans ⟨K * K₂, by ring⟩ aux_sym_2075
  obtain ⟨ε, h_step_9407, h_step_20134⟩ := hT' M hM (dvd_trans ⟨2 * K, by ring⟩ aux_sym_2075) h_step_50112 γ hγ hcong
  obtain ⟨A, h, hh, hθ⟩ := h_step_20134 τ₁ h₁
  obtain ⟨κ, hκ, h_step_19575⟩ := h_step_1732
  subst hτ
  have key : ∀ c, h 0 * ε c = κ := by
    intro c
    obtain ⟨c', h_step_44515, aux_sym_8036⟩ := hC g 2 M τ₁ c le_rfl hM h_step_50112 h₁
    have e₁ := congrFun h_step_19575 c'
    have e₂ := hθ 0 c'
    rw [mulVec_zero] at e₂
    simp only [matrixComplexDef_138, Pi.smul_apply, smul_eq_mul] at e₁ aux_sym_8036
    rw [h_step_9407 c c' h_step_44515]
    apply mul_right_cancel₀ aux_sym_8036
    rw [← e₁, e₂]
  refine ⟨A *ᵥ z, h z * (κ / h 0), mul_ne_zero (hh z) (div_ne_zero hκ (hh 0)), ?_⟩
  funext c
  simp only [matrixComplexDef_77, Pi.smul_apply, smul_eq_mul]
  rw [hθ z c, ← key c]
  field_simp [hh 0]

end aux_sym_5167.aux_sym_6953
