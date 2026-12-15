module

public import Proofs.ConvexMeasure.HeightsAbsExists286
import Proofs.ConvexMeasure.PlacedTensorLiouvilleContAbsEq

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

open CoreArithmeticNs3666
namespace ConvexMeasureNs30
variable {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R)

private theorem log_eventually_lem_40 {u : ℕ → ℕ} (h : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R) :
    ∃ c : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ c * Real.log (u i) := by
  have pos : 0 < R.matrix_linear_le_lem_4 fun i => Real.log (u i) := h.2.2 u rfl
  refine ⟨2 / R.matrix_linear_le_lem_4 fun i => Real.log (u i), ?_⟩
  filter_upwards [S.convex_measure_eventually_lem_66, (ConvexMeasureNs2052.ConvexMeasureNs88.tendsto_log_le_lem_10 h.2.1).1.eventually_const_lt (half_lt_self pos),
    ConvexMeasureNs2052.tendsto_abs_eventually_lem_2.eventually_gt_atTop 0] with i hi diff_on_diff_exists_lem_8 matrix_eq_zero_lem_168
  refine (hi.1.trans hi.2).trans ?_
  rw [lt_div_iff₀ matrix_eq_zero_lem_168] at diff_on_diff_exists_lem_8
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  simp only [CoreArithmeticNs226.u] at diff_on_diff_exists_lem_8
  linarith

theorem convex_measure_eq_lem_1474 (u : ℕ → ℕ) : ∃ v : S.ConvexMeasureNs1254, (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R → v.CoreArithmeticNs134 ∧ TendstoLogAbsStruct u v := by
  by_cases h : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R
  · obtain ⟨P⟩ := S.d.tensor_liouville_nonempty_of_tendsto_log_lem R.U R.hU u S.lam (S.tendsto_eventually_lem_44.mono_left R.hU) (S.log_eventually_lem_40 h)
    obtain ⟨ι, hι, matrix_linear_eq_lem_3254, val⟩ := convex_measure_eq_lem_3862 P
    exact ⟨convexMeasureDef_376 P ι, fun _ => ⟨cont_eq_lem_194 hι matrix_linear_eq_lem_3254 val, convex_measure_eq_lem_3420 hι val⟩⟩
  · let : CoreArithmeticNs176 PUnit := { prop_fld_756 := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ProjectiveVarieties PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, convexMeasureDef_398 := fun _ _ => 0 }, fun h' => absurd h' h⟩
end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
