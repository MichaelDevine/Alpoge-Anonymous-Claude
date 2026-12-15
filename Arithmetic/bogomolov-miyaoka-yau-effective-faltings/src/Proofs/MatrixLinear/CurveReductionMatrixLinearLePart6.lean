module
public import Proofs.CoreArithmetic.CurveReductionPointCoreArithmeticLt
public import Proofs.MatrixLinear.CurveReductionLinIndepSubmodule
import all Proofs.MatrixLinear.CurveReductionFieldSumEqMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm NumberField Matrix

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ}
  {m n : Type*} [Finite m] [Fintype n]
include hG

theorem matrix_linear_le_of_lin_indep_matrix_lem_2 {A : Matrix m n F} {v : m → F} {c : n → F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (coreArithmeticDef_1356 F J).size (A k l) ≤ G^[i] b) (core_arithmetic_eq_lem_15176 : ∀ k, (coreArithmeticDef_1356 F J).size (v k) ≤ G^[i] b)
    (hli : LinearIndependent F A.col) (h : A *ᵥ c = v) (l : n) : (coreArithmeticDef_1356 F J).size (c l) ≤ G^[i + 5] b := by
  classical
  obtain ⟨I, hI⟩ := matrix_det_ne_zero_of_sum_lem_12 A hli
  have hM : ∀ k l, (coreArithmeticDef_1356 F J).size ((A.submatrix I id) k l) ≤ G^[i] b := fun k l => hA (I k) l
  have h_ne_zero_hyp_806 : A.submatrix I id *ᵥ c = v ∘ I := by
    funext k
    simpa [Matrix.mulVec, dotProduct] using congr_fun h (I k)
  have h_step_hyp_41694 : (A.submatrix I id).cramer (v ∘ I) = (A.submatrix I id).det • c := by
    rw [← h_ne_zero_hyp_806, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have polynomial_rings_eq_lem_148 : c l = (A.submatrix I id).cramer (v ∘ I) l / (A.submatrix I id).det := by
    rw [h_step_hyp_41694, Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hI]
  have h₁ := (coreArithmeticDef_1356 F J).combinatorics_graph_le_of_matrix_card_lem_4 hG hn hM (fun k => core_arithmetic_eq_lem_15176 (I k)) l
  have h₂ := (coreArithmeticDef_1356 F J).det_card_le_of_matrix_lem hG hn hM
  rw [polynomial_rings_eq_lem_148]
  exact hG.up ((core_arithmetic_le_lem_986 _ _).trans (hG.log_le_lem_14 h₁ h₂)) (by omega)

theorem matrix_linear_le_of_matrix_card_lem_2 {A : Matrix m n F} {v : m → F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (coreArithmeticDef_1356 F J).size (A k l) ≤ G^[i] b) (core_arithmetic_eq_lem_15176 : ∀ k, (coreArithmeticDef_1356 F J).size (v k) ≤ G^[i] b)
    (h : ∃ c, A *ᵥ c = v) : ∃ c : n → F, (∀ l, (coreArithmeticDef_1356 F J).size (c l) ≤ G^[i + 5] b) ∧ A *ᵥ c = v := by
  classical
  obtain ⟨c₀, hc₀⟩ := h
  obtain ⟨t, hli, hcols⟩ := matrix_linear_eq_of_lin_indep_matrix_lem_12 A
  obtain ⟨y, hy⟩ := matrix_linear_exists_of_matrix_lem_42 hcols hc₀
  have ht : Nat.card t ≤ G^[i] b := by
    refine le_trans ?_ hn
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_univ t
  have hy' := matrix_linear_le_of_lin_indep_matrix_lem_2 hG ht (fun k l => hA k l) core_arithmetic_eq_lem_15176 hli hy
  refine ⟨IsWittSubspaceLtPred40 t y, fun l => ?_, by rw [matrix_linear_eq_of_matrix_lem_230, hy]⟩
  by_cases hl : l ∈ t
  · simpa [IsWittSubspaceLtPred40, hl] using hy' ⟨l, hl⟩
  · simp only [IsWittSubspaceLtPred40, hl, dite_false]
    exact (coreArithmeticDef_1356 F J).convex_measure_le_lem_52 hG (i := i + 5) (b := b)

end Arithmetic2.CurveReduction
