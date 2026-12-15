module
public import Proofs.MatrixLinear.CoreArithmeticNs3868MatrixDetProd

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix CoreArithmeticNs3868

private theorem matrix_eq_lem_352 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_50 (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) τ = τ := by
  have h_step_hyp_13094 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₁ = 1 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₁₁]
  have h12 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₁₂ = 0 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₁₂]
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₂₁]
  have h_step_hyp_13280 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    rw [← fromBlocks_one, toBlocks_fromBlocks₂₂]
  simp [matrixMatrixDef_50, matrixMatrixDef_42, matrixMatrixDef_46, h_step_hyp_13094, h12, h21, h_step_hyp_13280]

private theorem matrix_eq_lem_1526 {g : ℕ} (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (hγ : γ ∈ symplecticGroup (Fin g) ℤ) :
    (((⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹ : symplecticGroup (Fin g) ℤ) :
      Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) * γ = 1 :=
  congrArg Subtype.val (inv_mul_cancel (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ))

theorem core_arithmetic_eq_lem_8640 : IsMatrixLinearEqPred1752 := by
  intro c M₁ hact h_step_hyp_26672 h_step_hyp_5298 matrix_linear_mem_lem_1702 g
  obtain ⟨hc, hτ⟩ := h_step_hyp_26672 g
  refine ⟨by positivity, ?_⟩
  intro M hM hdvd τ h_mem_hyp_4058
  simp only at hdvd
  have h2 : 2 ∣ M := (dvd_mul_right 2 _).trans hdvd
  have hle : M₁ g (c g) ≤ M := by
    have := Nat.le_of_dvd hM hdvd
    have := le_max_left (M₁ g (c g)) 1
    omega
  obtain ⟨γ, hγ, hr⟩ := hτ τ h_mem_hyp_4058
  obtain ⟨-, hs, hcomp⟩ := hact g γ hγ τ h_mem_hyp_4058
  obtain ⟨f, hf⟩ := h_step_hyp_5298 g (c g) hc M hle _ hs hr
  set γ' : symplecticGroup (Fin g) ℤ :=
    (⟨γ, hγ⟩ : symplecticGroup (Fin g) ℤ)⁻¹ with hγ'
  have h_not_hyp_46 := matrix_linear_mem_lem_1702 g M h2 γ'.1 γ'.2 _ hs ⟨f, hf⟩
  rwa [← hcomp γ'.1 γ'.2, hγ', matrix_eq_lem_1526, matrix_eq_lem_352] at h_not_hyp_46

end Arithmetic2.AbelianHeights
