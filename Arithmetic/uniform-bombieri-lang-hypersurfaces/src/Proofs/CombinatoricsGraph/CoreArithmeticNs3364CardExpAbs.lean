import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticEqPart7

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights Arithmetic2.E

theorem card_prop_of_exp_abs_lem (h_step_hyp_1214 : ExpAbsStruct4) {σ : Type} [Fintype σ] [DecidableEq σ] {B : Type} [Fintype B]
    (top bot : B → σ) (c : B → ℤ) (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (π ε : ℝ) (hs : CoreArithmeticNs82 top bot) (IsConvexMeasureExistsPred82 : ConvexMeasureNs2086 Z z π)
    (hc : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ ε) :
    ConvexMeasureNs2086 (matrix_linear_exists_lem_20 (sumDef_428 top bot c) Z) z (π + Fintype.card B * ε) := by
  classical
  have key : ∀ s : Finset B,
      ConvexMeasureNs2086 (matrix_linear_exists_lem_20 (sumDef_428 top bot fun β => if β ∈ s then c β else 0) Z) z (π + ∑ _β ∈ s, ε) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · rw [core_arithmetic_eq_lem_14954 top bot _ Z fun β => by simp, Finset.sum_empty, add_zero]
      exact IsConvexMeasureExistsPred82
    · intro b s hb ih
      rw [core_arithmetic_mem_lem_412 top bot hs c Z hb, Finset.sum_insert hb]
      have h := h_step_hyp_1214 _ z _ ih (top b) (bot b) (hs.2 b b) (c b)
      exact ⟨h.1, h.2.trans (by linarith [hc b])⟩
  simpa [core_arithmetic_mem_lem_668, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using key Finset.univ

theorem combinatorics_graph_eq_lem_1132 : IsCoreArithmeticEqPred158 := by
  intro core_arithmetic_prop_lem_3032 A d n K hK σ _ _ B _ top bot c Z z hs hcard IsConvexMeasureExistsPred82 h_step_hyp_47216
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_1214, h_step_hyp_61964⟩ := core_arithmetic_prop_lem_3032.var
  have he : 0 < Real.exp (-K.val_fld_6270) := Real.exp_pos _
  have hc : ∀ β, 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β)) ≤ 2 * Real.exp (-K.val_fld_6270) := by
    intro β
    have e1 : Real.exp (z (bot β) - z (top β)) = Real.exp (z (bot β) + K.val_fld_6270) * Real.exp (-K.val_fld_6270 - z (top β)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have e2 : Real.exp (z (top β)) * Real.exp (-K.val_fld_6270 - z (top β)) = Real.exp (-K.val_fld_6270) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc 2 * |(c β : ℝ)| * Real.exp (z (bot β) - z (top β))
        = 2 * (|(c β : ℝ)| * Real.exp (z (bot β) + K.val_fld_6270) * Real.exp (-K.val_fld_6270 - z (top β))) := by rw [e1]; ring
      _ ≤ 2 * (Real.exp (z (top β)) * Real.exp (-K.val_fld_6270 - z (top β))) := by gcongr; exact h_step_hyp_47216 β
      _ = 2 * Real.exp (-K.val_fld_6270) := by rw [e2]
  obtain ⟨g, hg⟩ := h_step_hyp_61964 Z _ z 0 _ IsConvexMeasureExistsPred82 (card_prop_of_exp_abs_lem h_step_hyp_1214 top bot c Z z 0 _ hs IsConvexMeasureExistsPred82 hc)
  refine ⟨g, ?_⟩
  unfold MatrixLinearNs2764 at hg ⊢
  refine hg.trans ?_
  have hB : (Fintype.card B : ℝ) ≤ K.Q := by exact_mod_cast hcard
  have h_le_hyp_11280 : 100 * (K.Q : ℝ) ^ 1 ≤ (K.Q : ℝ) ^ 60 := hK.witt_subspace_le_of_submodule_lem_4 (by norm_num)
  rw [pow_one] at h_le_hyp_11280
  have hp := hK.normDef_24.2.1
  have hQ := hK.core_arithmetic_le_lem_6550
  have h1 : (Fintype.card B : ℝ) * (2 * Real.exp (-K.val_fld_6270)) ≤ K.Q * (2 * Real.exp (-K.val_fld_6270)) :=
    mul_le_mul_of_nonneg_right hB (by positivity)
  nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_11280 he.le]

end Arithmetic2.E.CoreArithmeticNs3364
