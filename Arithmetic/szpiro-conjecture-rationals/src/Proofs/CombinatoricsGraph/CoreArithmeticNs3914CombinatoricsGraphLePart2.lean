import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666
open PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64 (coreArithmeticDef_22)

namespace CombinatoricsGraphNs304

variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X]

theorem combinatorics_graph_le_lem_1850 (x y : X) : norm_integral_eq_of_measurable_lem x ≤ norm_integral_eq_of_measurable_lem y + dist x y := by
  unfold norm_integral_eq_of_measurable_lem
  linarith [dist_triangle x y 0]

theorem combinatorics_graph_le_lem_1292 (x y : X) : tensorLiouvilleDef_126 x y ≤ norm_integral_eq_of_measurable_lem x * norm_integral_eq_of_measurable_lem y := by
  have h₁ := combinatorics_graph_le_lem_1850 x y
  have h₂ := combinatorics_graph_le_lem_1850 y x
  rw [dist_comm] at h₂
  have h₃ : 0 ≤ (dist x y - (norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y)) * (dist x y + (norm_integral_eq_of_measurable_lem x - norm_integral_eq_of_measurable_lem y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold tensorLiouvilleDef_126
  nlinarith

end CombinatoricsGraphNs304

open CombinatoricsGraphNs304 in
theorem combinatorics_graph_eq_lem_894 : CombinatoricsGraphNs304 := by
  intro hT hH p _ _ V n t η l ν r e r₀ q y a σ hR hν hq he core_arithmetic_eq_lem_15176
  obtain ⟨γ, μ, hγ⟩ := hT hR (by linarith) hq
  have h_lt_hyp_462 : (0 : ℝ) < t := by linarith [hR.matrix_linear_mem_of_mvpoly_poly_lem_134]
  have h_step_hyp_30752 : 3 / t ≤ 1 := by rw [div_le_one h_lt_hyp_462]; linarith [hR.matrix_linear_mem_of_mvpoly_poly_lem_134]
  have h_le_hyp_8976 : 0 ≤ 3 / t := by positivity
  have hμ : ν - 3 / t ≤ μ := by
    have h := combinatorics_graph_le_lem_1850 (q σ) (γ σ)
    rw [(hq σ).1, (hγ σ).1, dist_comm] at h
    linarith [(hγ σ).2.1]
  have h_lt_hyp_1674 : 0 < μ := by linarith
  have hS : ∑ v, (μ - dist (a v) (γ (coreArithmeticDef_22 _ v))) - coreArithmeticDef_1446 η l / (ν - 1) ≤
      norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred82 p (coreArithmeticDef_22 _) a σ) := by
    have h := ((hγ σ).2.2 a fun v => (core_arithmetic_eq_lem_15176 v).2.2.1).trans (combinatorics_graph_le_lem_1292 _ _)
    rw [(hγ σ).1, mul_comm (norm_integral_eq_of_measurable_lem _)] at h
    exact le_of_mul_le_mul_left h h_lt_hyp_1674
  have coreArithmeticDef_2740 : ∀ v, norm_integral_eq_of_measurable_lem (a v) - μ + dist (a v) (γ (coreArithmeticDef_22 _ v)) ≤
      if (v : ℕ) < 2 then 2 * e + 2 * r₀ else e ^ 2 / ν + 2 * r₀ := by
    intro v
    obtain ⟨hy, polynomial_rings_eq_lem_3176, -, ha⟩ := core_arithmetic_eq_lem_15176 v
    obtain ⟨h_sum_lt_hyp, h_step_hyp_6636, -⟩ := hγ (coreArithmeticDef_22 _ v)
    have matrix_linear_lt_lem_254 := (hq (coreArithmeticDef_22 _ v)).1
    have h_step_hyp_11960 : dist (y v) (γ (coreArithmeticDef_22 _ v)) ≤ e - 1 + 3 / t := by
      linarith [dist_triangle (y v) (q (coreArithmeticDef_22 _ v)) (γ (coreArithmeticDef_22 _ v)), dist_comm (q (coreArithmeticDef_22 _ v)) (γ (coreArithmeticDef_22 _ v))]
    have hay := combinatorics_graph_le_lem_1850 (a v) (tendstoCardNcardDef v • y v)
    have h_eq_hyp_6114 := dist_triangle (a v) (tendstoCardNcardDef v • y v) (γ (coreArithmeticDef_22 _ v))
    unfold tendstoCardNcardDef at hay h_eq_hyp_6114 ha
    split_ifs at hay h_eq_hyp_6114 ha ⊢ with matrix_linear_eq_lem_4296
    · rw [one_smul] at hay h_eq_hyp_6114 ha
      have hr := combinatorics_graph_le_lem_1850 (y v) (q (coreArithmeticDef_22 _ v))
      rw [hy, matrix_linear_lt_lem_254] at hr
      rw [hy] at hay
      linarith
    · have h_le_hyp_1738 := hH (γ (coreArithmeticDef_22 _ v)) (y v) e ν (by linarith) (by linarith) (by rw [h_sum_lt_hyp]; linarith)
      rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, hy] at hay
      rw [hy] at h_le_hyp_1738
      push_cast at hay h_le_hyp_1738
      linarith
  have hsum : ∑ v : Fin (sum_exists_lem_32 t + 2), (norm_integral_eq_of_measurable_lem (a v) - μ + dist (a v) (γ (coreArithmeticDef_22 _ v))) ≤
      2 * (2 * e + 2 * r₀) + sum_exists_lem_32 t * (e ^ 2 / ν + 2 * r₀) := by
    refine (Finset.sum_le_sum fun v _ => coreArithmeticDef_2740 v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsplit : ∑ v, norm_integral_eq_of_measurable_lem (a v) - ∑ v, (μ - dist (a v) (γ (coreArithmeticDef_22 _ v))) =
      ∑ v, (norm_integral_eq_of_measurable_lem (a v) - μ + dist (a v) (γ (coreArithmeticDef_22 _ v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h_step_hyp_22378 : coreArithmeticDef_262 t η l ν e (2 * r₀) =
      coreArithmeticDef_1446 η l / (ν - 1) + (2 * (2 * e + 2 * r₀) + sum_exists_lem_32 t * (e ^ 2 / ν + 2 * r₀)) := by
    unfold coreArithmeticDef_262
    ring
  rw [h_step_hyp_22378]
  linarith

end Arithmetic2.E.CoreArithmeticNs3914
