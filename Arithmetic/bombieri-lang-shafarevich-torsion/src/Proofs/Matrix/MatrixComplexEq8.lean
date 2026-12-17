module
public import Proofs.MvPolynomial.MvpolyMatrixDet27

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix AuxNs6654

private theorem eq_of_matrix_complex_lem_26 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixComplexDef_22 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have h_step_11541 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₁₁]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₁₂]
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₂₁]
  have h_step_11716 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₂₂]
  simp [matrixComplexDef_22, matrixComplexDef_17, matrixComplexDef_19, h_step_11541, h12, h21, h_step_11716]

private theorem matrix_eq_lem_170 {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (((⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹ : symplecticGroup (Fin g) ℤ) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 :=
  congrArg Subtype.val (inv_mul_cancel (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ))

theorem aux_lem_11173 : auxDef_12495 := by
  intro c M₁ hact h_step_23599 h_step_4656 aux_sym_6778 g
  obtain ⟨hc, hτ⟩ := h_step_23599 g
  refine ⟨by positivity, ?_⟩
  intro M hM hdvd τ h_step_52148
  simp only at hdvd
  have h2 : 2 ∣ M := (dvd_mul_right 2 _).trans hdvd
  have hle : M₁ g (c g) ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    have := le_max_left (M₁ g (c g)) 1
    omega
  obtain ⟨γ, hγ, hr⟩ := hτ τ h_step_52148
  obtain ⟨-, hs, hcomp⟩ := hact g γ hγ τ h_step_52148
  obtain ⟨f, hf⟩ := h_step_4656 g (c g) hc M hle _ hs hr
  set γ' : symplecticGroup (Fin g) ℤ :=
    (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹ with hγ'
  have h_step_11660 := aux_sym_6778 g M h2 γ'.1 γ'.2 _ hs ⟨f, hf⟩
  rwa [← hcomp γ'.1 γ'.2, hγ', matrix_eq_lem_170, eq_of_matrix_complex_lem_26] at h_step_11660

end aux_sym_5167.aux_sym_6953
