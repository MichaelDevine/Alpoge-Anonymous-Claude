module

public import Proofs.MatrixLinear.PlacedTensorLiouvilleClosed2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart6
import Proofs.MatrixLinear.ConvexMeasureNs842ConvexMeasureLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart54

@[expose] public section

open scoped NNReal
noncomputable section
namespace PlacedTensorLiouville.CoreArithmeticNs3288
open CoreArithmeticNs3666 ConvexMeasureNs262
universe u

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} {𝒲 h_step_hyp_38994 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem card_eq_lem_434 (hm : M.mass_2 = 1) (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (h : M.Indep 𝒲 h_step_hyp_38994) (c : CoreArithmeticNs170.Closed2 𝒲)
    (c' : CoreArithmeticNs170.Closed2 h_step_hyp_38994) {y : κ → M.F} {z : M.F} (hy : ∀ i a, (y i).step a ∈ 𝒲 Unit)
    (hz : ∀ a, z.step a ∈ h_step_hyp_38994 Unit)
    (β : κ → ℝ) : diff_matrix_det_eq_lem v (fun i => y i ⊞₂ z) β = diff_matrix_det_eq_lem v y β + Fintype.card ρ * z.integrable_integral_eq_of_tendsto_lem := by
  refine le_antisymm (by simpa [convex_measure_eq_lem_5090] using card_le_lem_308 hm core_arithmetic_eq_lem_15176 z y β) ?_
  rw [convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176, convex_measure_eq_lem_732 hm core_arithmetic_eq_lem_15176, ← ConvexMeasureNs842.card_le_lem_614, ← FilteredRingGrading.convex_measure_eq_lem_1062]
  refine FilteredRingGrading.integrable_le_lem_14 (FilteredRingGrading.convex_measure_le_lem_646 fun a b => ?_)
  rw [convex_measure_eq_lem_560, ConvexMeasureNs826.convex_measure_eq_lem_3978, convex_measure_eq_of_matrix_lem_132,
    ← ConvexMeasureNs826.Indep.convex_measure_eq_of_matrix_lem_114 h c c' _ (hy · _) (hz b), ← convex_measure_eq_of_matrix_lem_132]
  exact matrix_mono_eq_lem_2 v fun i => (FilteredRingGrading.convex_measure_le_lem_2472 _ _ _ _).trans_eq (by rw [add_sub_right_comm])

end PlacedTensorLiouville.CoreArithmeticNs3288
