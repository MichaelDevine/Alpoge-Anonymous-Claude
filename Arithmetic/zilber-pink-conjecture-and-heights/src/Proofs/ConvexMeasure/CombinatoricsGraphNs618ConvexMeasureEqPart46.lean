module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618AbsEqZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart21
public import Proofs.ConvexMeasure.ConvexMeasureNs198MeasurableLogEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.ConvexMeasureNs514
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] (D : ConvexMeasureNs90 W)

theorem convex_measure_eq_zero_of_zmod_lem_50 {e₁ e₂ : towerBound → ZMod p} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂)) (c : ZMod p)
    {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') :
    tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ fun ω => e₁ ω + c * e₂ ω) (D.zmod_eq_of_measurable_lem_2 γ' e₂) = 0 := by
  obtain ⟨B, -, hl⟩ := ConvexMeasureNs1870.log_zmod_eq_lem D he
  have h := ConvexMeasureFrameNs.integral_eq_lem_74 B hγ hγ' (c : OnePoint (ZMod p)) OnePoint.infty
  rw [(hl γ hγ).1, (hl γ' hγ').2] at h
  rw [h]
  simp

theorem matrix_linear_prop_of_zmod_lem_22 {e₁ e₂ : towerBound → ZMod p} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂)) (c : ZMod p) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => e₁ ω + c * e₂ ω) e₂) :=
  he.matrix_linear_eq_lem_2346 fun x => c * x

theorem integral_eq_of_zmod_lem_8 {e₁ e₂ : towerBound → ZMod p} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂)) (c : ZMod p)
    {γ γ' h_step_hyp_36504 : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') (h_step_hyp_40284 : ConvexMeasureNs1140 p h_step_hyp_36504) :
    tensorLiouvilleDef_126 (D.zmod_eq_of_measurable_lem_2 γ fun ω => e₁ ω + c * e₂ ω)
             ((D.zmod_eq_of_measurable_lem_2 γ' fun ω => e₁ ω + c * e₂ ω) ⊞₂ D.zmod_eq_of_measurable_lem_2 h_step_hyp_36504 e₂) =
      ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  have hu := matrix_linear_prop_of_zmod_lem_22 he c
  obtain ⟨K, hK, hmem, -, -⟩ := D.flat hu.matrix_linear_exists_lem_356
  have h1 := hmem γ 0 hγ
  have h2 := hmem γ' 0 hγ'
  have h3 := hmem h_step_hyp_36504 1 h_step_hyp_40284
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2 h3
  rw [hK.add _ h2 _ h3 _ h1, D.integral_eq_lem_164 hγ hγ' hu.computable_eq_lem_10, convex_measure_eq_zero_of_zmod_lem_50 D he c hγ h_step_hyp_40284, add_zero]

theorem integral_eq_of_zmod_lem_6 {e₁ e₂ : towerBound → ZMod p} (he : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 e₁ e₂)) (c : ZMod p)
    {γ' h_step_hyp_36504 : ℝ → ℝ≥0} (hγ' : ConvexMeasureNs1140 p γ') (h_step_hyp_40284 : ConvexMeasureNs1140 p h_step_hyp_36504) :
    norm_integral_eq_of_measurable_lem ((D.zmod_eq_of_measurable_lem_2 γ' fun ω => e₁ ω + c * e₂ ω) ⊞₂ D.zmod_eq_of_measurable_lem_2 h_step_hyp_36504 e₂) ^ 2 =
      ∫ μ, (γ' μ : ℝ) ^ 2 ∂D.m + ∫ μ, (h_step_hyp_36504 μ : ℝ) ^ 2 ∂D.m := by
  have hu := matrix_linear_prop_of_zmod_lem_22 he c
  rw [convex_measure_le_lem_3988, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, D.integral_eq_lem_164 hγ' hγ' hu.computable_eq_lem_10, D.integral_eq_lem_164 h_step_hyp_40284 h_step_hyp_40284 hu.snd,
    convex_measure_eq_zero_of_zmod_lem_50 D he c hγ' h_step_hyp_40284]
  simp only [sq, mul_zero, add_zero]

end AnalyticZeroFree.ConvexMeasureNs514
