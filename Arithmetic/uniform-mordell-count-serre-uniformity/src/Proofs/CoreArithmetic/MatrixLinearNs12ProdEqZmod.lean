module
public import Proofs.CoreArithmetic.MatrixLinearNs12SumZmodZmod

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries Real Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace CoreArithmeticNs3304

variable {p : ℕ} [Fact p.Prime]

theorem prod_eq_of_zmod_lem_4 (x : Fin 3 → ZMod p) :
    ∏ i, primeZmodZmodDef_2 (1 * 1 * x i ^ 2) = primeZmodZmodDef_2 (x ⬝ᵥ x) := by
  unfold primeZmodZmodDef_2
  rw [Fin.prod_univ_three, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [dotProduct, Fin.sum_univ_three]
  ring

theorem zmod_eq_of_matrix_lem_4 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (hρ : IsMatrixZmodMatrixExistsPred2 ρ)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) :
    matrixZmodDef_28 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T) φ x =
      primeZmodZmodDef_2 (x ⬝ᵥ x) * φ x := by
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T
  have h_step_hyp_48100 : g 1 0 = 0 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
    simp [ModularGroup.coe_T]
  have h_step_hyp_49946 : g 0 0 = 1 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1
    simp [ModularGroup.coe_T]
  have matrix_linear_le_lem_662 : g 0 1 = 1 := by
    change (Int.castRingHom (ZMod p)).mapMatrix (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 1
    simp [ModularGroup.coe_T]
  obtain ⟨c, hc, h_step_hyp_36242⟩ := hρ.2.2.2 g h_step_hyp_48100
  have hc1 : c = 1 := hc h_step_hyp_49946
  have hentry : ∀ a b, ρ g a b = if b = a then primeZmodZmodDef_2 (1 * 1 * a ^ 2) else 0 := by
    intro a b
    rw [h_step_hyp_36242, hc1, h_step_hyp_49946, matrix_linear_le_lem_662, one_mul, one_mul]
  unfold matrixZmodDef_28
  rw [Finset.sum_eq_single x]
  · simp only [hentry, ite_true]
    rw [prod_eq_of_zmod_lem_4]
  · intro y _ hy
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
      by_contra h
      exact hy (funext fun i => not_not.mp fun hi => h ⟨i, hi⟩)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hentry, hi]), zero_mul]
  · simp

end CoreArithmeticNs3304

theorem core_arithmetic_eq_lem_6324 : IsCoreArithmeticEqPred2132 := by
  intro hT hS h_computable_hyp_72 h_step_hyp_6658 h_step_hyp_16950 p n s k _ κ ρ hp hType h_step_hyp_61222 hρ
  refine ⟨?_, h_computable_hyp_72 p n s k κ hp hType h_step_hyp_61222⟩
  obtain ⟨C, hC⟩ := hS p n s k κ ρ hp hType h_step_hyp_61222 hρ
  have h_eq_hyp_7568 := h_step_hyp_16950 p k ρ (fun x τ => contDef_28 κ s τ x) C ?_ ?_ ?_
  · intro γ τ x
    exact h_eq_hyp_7568 γ x τ
  · obtain ⟨x, τ, hx⟩ := h_step_hyp_6658 p n κ hp hType.1 h_step_hyp_61222
    refine ⟨x, τ, ?_⟩
    exact mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2))
  · intro x τ
    rw [hT p n s k κ hp hType h_step_hyp_61222 τ x, CoreArithmeticNs3304.zmod_eq_of_matrix_lem_4 ρ hρ]
  · intro x τ
    exact hC τ x

end Arithmetic2.Variants.MatrixLinearNs12
