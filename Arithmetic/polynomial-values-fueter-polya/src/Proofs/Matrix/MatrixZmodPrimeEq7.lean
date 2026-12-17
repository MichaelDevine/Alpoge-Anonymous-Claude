module
public import Proofs.Matrix.MatrixZmodPrime16

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 Real Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace MatrixZmodNs6

variable {p : ℕ} [Fact p.Prime]

theorem prod_eq_of_zmod_lem_2 (x : Fin 3 → ZMod p) :
    ∏ i, zmodComplexDef_9 (1 * 1 * x i ^ 2) = zmodComplexDef_9 (x ⬝ᵥ x) := by
  unfold zmodComplexDef_9
  rw [Fin.prod_univ_three, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [dotProduct, Fin.sum_univ_three]
  ring

theorem zmod_of_matrix_complex_lem (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (hρ : matrixZmodComplexDef_7 ρ)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) :
    aux_sym_9481 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T) φ x =
      zmodComplexDef_9 (x ⬝ᵥ x) * φ x := by
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T
  have h_step_42554 : g 1 0 = 0 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
    simp [ModularGroup.coe_T]
  have h_step_44196 : g 0 0 = 1 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1
    simp [ModularGroup.coe_T]
  have aux_sym_3145 : g 0 1 = 1 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1
    simp [ModularGroup.coe_T]
  obtain ⟨c, hc, h_step_31962⟩ := hρ.2.2.2 g h_step_42554
  have hc1 : c = 1 := hc h_step_44196
  have hentry : ∀ a b, ρ g a b = if b = a then zmodComplexDef_9 (1 * 1 * a ^ 2) else 0 := by
    intro a b
    rw [h_step_31962, hc1, h_step_44196, aux_sym_3145, one_mul, one_mul]
  unfold aux_sym_9481
  rw [Finset.sum_eq_single x]
  · simp only [hentry, ite_true]
    rw [prod_eq_of_zmod_lem_2]
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra h
      exact hy (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hentry, hi]), zero_mul]
  · simp

end MatrixZmodNs6

theorem aux_lem_8188 : auxDef_10126 := by
  intro hT hS h_step_40647 h_step_5814 h_step_14940 p n s k _ κ ρ hp hType h_step_54171 hρ
  refine ⟨?_, h_step_40647 p n s k κ hp hType h_step_54171⟩
  obtain ⟨C, hC⟩ := hS p n s k κ ρ hp hType h_step_54171 hρ
  have h_step_43374 := h_step_14940 p k ρ (fun x τ => aux_sym_4133 κ s τ x) C ?_ ?_ ?_
  · intro γ τ x
    exact h_step_43374 γ x τ
  · obtain ⟨x, τ, hx⟩ := h_step_5814 p n κ hp hType.1 h_step_54171
    refine ⟨x, τ, ?_⟩
    exact mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2))
  · intro x τ
    rw [hT p n s k κ hp hType h_step_54171 τ x, MatrixZmodNs6.zmod_of_matrix_complex_lem ρ hρ]
  · intro x τ
    exact hC τ x

end aux_sym_5167.AuxNs105.aux_sym_66
