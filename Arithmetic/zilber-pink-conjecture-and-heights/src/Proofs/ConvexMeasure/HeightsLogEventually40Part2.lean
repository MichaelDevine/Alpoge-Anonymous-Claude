module
public import Proofs.ConvexMeasure.HeightsConvexMeasureExistsPart7
import Proofs.ConvexMeasure.PlacedTensorLiouvilleContAbsEqPart2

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
  have pos : 0 < (CoreArithmeticNs226.inf u).depth R := h.2.2 u rfl
  have lim := (h.2.1.tendsto_log_le_lem_10).1
  have h_eq_hyp_2528 := R.matrix_eq_zero_lem_168.mono_left R.hU
  refine ⟨2 / (CoreArithmeticNs226.inf u).depth R, ?_⟩
  filter_upwards [lim.eventually (lt_mem_nhds (half_lt_self pos)), R.hU S.exp_le_lem_62,
    h_eq_hyp_2528.eventually_ge_atTop 1] with i diff_on_diff_exists_lem_8 val_fld_4140 matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : (0 : ℝ) < R.J i := by linarith
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : (CoreArithmeticNs226.inf u).depth R / 2 * R.J i < Real.log (u i) := (lt_div_iff₀ h_lt_hyp_1466).1 diff_on_diff_exists_lem_8
  have sq : (S.lam i : ℝ) ^ 2 ≤ R.J i := by
    calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by gcongr
      _ = R.J i ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1466.le]
        norm_num
      _ ≤ R.J i ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le matrix_eq_zero_lem_168 (by norm_num)
      _ = R.J i := Real.rpow_one _
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  nlinarith

private theorem log_exists_lem_16 : Nonempty (S.d.ConvexMeasureNs446 R.U (fun i => 2 ^ S.lam i ^ 2) S.lam) := by
  refine S.d.tensor_liouville_nonempty_of_tendsto_log_lem R.U R.hU _ S.lam (S.tendsto_eventually_lem_44.mono_left R.hU)
    ⟨1 / Real.log 2, .of_forall fun i => ?_⟩
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_pow]
  field_simp
  rfl

theorem convex_measure_eq_lem_1474 (u : ℕ → ℕ) : ∃ v : S.ConvexMeasureNs1254, (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R → v.CoreArithmeticNs134 ∧ TendstoLogAbsStruct u v := by
  by_cases h : (CoreArithmeticNs226.inf u).ConvexMeasureSitesNs2 R
  · obtain ⟨c, hc⟩ := log_eventually_lem_40 S h
    obtain ⟨P⟩ := S.d.tensor_liouville_nonempty_of_tendsto_log_lem R.U R.hU u S.lam (S.tendsto_eventually_lem_44.mono_left R.hU) ⟨c, hc⟩
    obtain ⟨ι, hι, matrix_linear_eq_lem_3254, val⟩ := convex_measure_eq_lem_3862 P
    exact ⟨convexMeasureDef_376 P ι, fun _ => ⟨cont_eq_lem_194 hι matrix_linear_eq_lem_3254 val, convex_measure_eq_lem_3420 hι val⟩⟩
  · obtain ⟨P⟩ := log_exists_lem_16 S
    exact ⟨convexMeasureDef_376 P (convex_measure_eq_lem_3862 P).choose, fun h' => absurd h' h⟩

end ConvexMeasureNs30

end PlacedTensorLiouville.Heights
