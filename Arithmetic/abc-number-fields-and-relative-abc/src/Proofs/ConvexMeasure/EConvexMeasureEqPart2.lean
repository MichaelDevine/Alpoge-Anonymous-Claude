import Proofs.ConvexMeasure.EConvexMeasureStruct124Part2

open MeasureTheory
noncomputable section
namespace Arithmetic2.E
open PlacedTensorLiouville PlacedTensorLiouville.Heights

theorem convex_measure_eq_lem_4252 : ConvexMeasureStruct142 := by
  intro σ _ Z z π π' h le
  exact ⟨h.1, h.2.trans le⟩

theorem convex_measure_eq_lem_2718 (matrix_linear_le_lem_250 : ExpAbsStruct2) : ExpAbsStruct4 := by
  intro σ _ _ Z z π h α γ coeff_ne_zero_of_val_lem χ
  have key := matrix_linear_le_lem_250 Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr coeff_ne_zero_of_val_lem.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) (fun v core_arithmetic_eq_lem_15176 => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (core_arithmetic_eq_lem_15176 γ) (abs_nonneg _))
  have e1 : convexMeasureDef_476 Z α γ 1 χ = Function.update Z α fun ω => Z α ω + (fun v : σ → ℤ => χ * v γ) fun β =>
      Z β ω := by
    simp [convexMeasureDef_476]
  rw [e1, show π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α) =
      π + 2 * (|(χ : ℝ)| * Real.exp (z γ)) / Real.exp (z α) by
    rw [Real.exp_sub]; ring]
  exact key

theorem convex_measure_eq_lem_7632 : ConvexMeasureStruct112 := by
  intro σ g g' Z
  rfl

theorem convex_measure_prop_lem_66 (h1 : ConvexMeasureStruct124) (h2 : ConvexMeasureStruct38) (h3 : ConvexMeasureStruct86) (h4 : ConvexMeasureStruct6) (h5 : ConvexMeasureStruct140)
    (core_arithmetic_eq_lem_23628 : IsExpAbsLePred4)
    (h7 : ExpAbsStruct2) (h_dvd_hyp_98 : DisjointStruct6) (h_eq_hyp_32 : ExpDisjointAbsStruct4) (h_step_hyp_48100 : ConvexMeasureStruct22) (h_step_hyp_13094 : ConvexMeasureStruct118)
    (h12 : ConvexMeasureStruct80)
    (h13 : IsConvexMeasureExistsPred130) (h_step_hyp_27294 : ExpSumStruct) (h_norm_lt_hyp_10 : ConvexMeasureStruct102) (h_norm_lt_hyp_22 : DisjointZmodStruct2) (h_le_hyp_4630 : ZmodStruct38)
    (h_step_hyp_41014 : ZmodStruct4)
    (h_eq_hyp_1574 : SurjZmodStruct2) (h_le_hyp_11598 : ZmodStruct2) (h21 : ZmodStruct14) (h_step_hyp_13280 : LogZmodStruct) (h23 : ConvexMeasureStruct108) (h_le_hyp_12202 : ConvexMeasureStruct92)
    (h_le_hyp_6742 : ZmodStruct18)
    (h_step_hyp_31432 : ZmodStruct36) (h_eq_hyp_3496 : ConvexMeasureStruct110) : IsConvexMeasureEqPred252 :=
  ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, h_step_hyp_48100, convex_measure_eq_lem_7632, h_step_hyp_13094, h12, h13, h_step_hyp_27294, h_norm_lt_hyp_10, h_norm_lt_hyp_22, h_le_hyp_4630, h_step_hyp_41014,
      h_eq_hyp_1574, h_le_hyp_11598, h21, h_step_hyp_13280, h23, h_le_hyp_12202,
    h_le_hyp_6742, h_step_hyp_31432, convex_measure_eq_lem_4252, convex_measure_eq_lem_2718 h7, h_eq_hyp_3496⟩

end Arithmetic2.E
