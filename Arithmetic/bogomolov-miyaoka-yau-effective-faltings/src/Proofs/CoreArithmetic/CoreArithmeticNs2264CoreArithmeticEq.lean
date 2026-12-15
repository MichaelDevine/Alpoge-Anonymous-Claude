import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_22832 : IsMatrixLinearEqPred1868 := by
  intro hA h_step_hyp_52054 combinatoricsGraphDef_90 h_le_hyp_5952 hC hP hD L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hs h_eq_hyp_6070 e he b
  obtain ⟨hu, ⟨w, hw, hwu⟩, -⟩ := (hA.mean L Ω t hb).deriv_norm_eventually_lem C.N b
  obtain ⟨q, c, hq⟩ := combinatoricsGraphDef_90 L Ω F t hb hg C b (r + 1) (by have := hs.card; omega)
  obtain ⟨p0, hδ, ht, h_step_hyp_23802⟩ := h_step_hyp_52054 L Ω F t hb hg C h_eq_hyp_6070 b _ q c hq
  have hdr := h_le_hyp_5952 L Ω F t hb hg C b _ q c hq
  have diff_det_eq_of_matrix_lem_6 := hD L Ω F t hb hg C r d₀ d a₀ a hs b q e c hq he
  obtain ⟨core_arithmetic_exists_lem_828, h_deg_hyp_22, -⟩ := hC L Ω t hb C.N b d₀ hs.mvpolyPolyDerivDef_50.1 hs.mvpolyPolyDerivDef_50.2 w hw hwu
  have h_ne_zero_hyp_1368 : 0 ≤ ∑ j, matrixLinearDef_900 (b.1 (c j)) := sum_nonneg fun j _ => (hq.size j).1
  have matrix_linear_eq_lem_5150 : ∀ x : Ω, x ≠ 0 → (b.1 x : ℝ) = Real.exp (-matrixLinearDef_900 (b.1 x)) := fun x hx => by
    rw [matrixLinearDef_900, neg_neg, Real.exp_log]
    exact_mod_cast pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hx)
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [map_zero, matrix_linear_eq_zero_lem_502] at hwu
    exact hu.ne hwu
  have key : ∀ (x : Ω) (s : ℝ), x ≠ 0 → matrixLinearDef_900 (b.1 x) ≤ s → ∀ y (n : ℝ≥0), b.1 (x / d₀ w * y) ≤ n →
      (b.1 y : ℝ) ≤ Real.exp (abelianHeightsDef_12 C.N b + s) * n := fun x s hx hxs y n h => by
    have e1 : y = d₀ w / x * (x / d₀ w * y) := by field_simp
    rw [e1, map_mul, NNReal.coe_mul]
    refine mul_le_mul ?_ (by exact_mod_cast h) (by positivity) (by positivity)
    rw [map_div₀, NNReal.coe_div, matrix_linear_eq_lem_5150 _ core_arithmetic_exists_lem_828, matrix_linear_eq_lem_5150 _ hx, ← Real.exp_sub, h_deg_hyp_22]
    exact Real.exp_le_exp.2 (by linarith)
  by_cases hG : C.CoreArithmeticNs3170 b
  · rw [if_pos hG] at diff_det_eq_of_matrix_lem_6
    refine ⟨p0 _ (by linarith), by linarith, fun y hy => ?_⟩
    have := (hP L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu y hy).1
    rw [if_pos hG] at this
    rw [add_sub_assoc]
    exact key 1 _ one_ne_zero (by rw [map_one, matrix_linear_eq_zero_lem_146]; linarith) _ _ this
  · rw [if_neg hG] at diff_det_eq_of_matrix_lem_6
    obtain ⟨p1, h2⟩ := h_step_hyp_23802 hG
    refine ⟨p1 _ diff_det_eq_of_matrix_lem_6, by linarith, fun y hy => ?_⟩
    have := (hP L Ω F t hb hg C r d₀ d a₀ a hs b w hw hwu y hy).1
    rw [if_neg hG] at this
    rw [add_sub_assoc]
    exact key w _ hw0 (by linarith) _ _ this

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
