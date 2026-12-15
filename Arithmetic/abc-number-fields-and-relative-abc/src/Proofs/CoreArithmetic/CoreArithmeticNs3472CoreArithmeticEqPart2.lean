import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart47
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
import Proofs.TensorLiouville.PlacedTensorLiouvilleCoreArithmetic2634

namespace Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CoreArithmeticNs3472
open PlacedTensorLiouville Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42 CoreArithmeticNs3666

theorem core_arithmetic_eq_lem_12014 : IsCoreArithmeticEqPred460 := by
  intro _ _ h_eq_hyp_4562 hNM
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' hy hy' h_step_hyp_60178 h_step_hyp_29024 hF hcard
  have h2 := (h_eq_hyp_4562 S Z a b y y' e e' p m m' m'' hy hy' h_step_hyp_60178 h_step_hyp_29024 hF hcard).2
  have hm0 : 0 ≤ m := by
    obtain ⟨B, hB, -⟩ := hy
    exact (Nat.cast_nonneg _).trans hB
  have h_ne_zero_hyp_428 : 0 ≤ m' := by
    obtain ⟨B, hB, -⟩ := hy'
    exact (Nat.cast_nonneg _).trans hB
  have h_le_hyp_4226 : 0 ≤ S.coreArithmeticDef_1400 := by
    have hD : 0 ≤ S.AbelianHeightsNs490 := (d.convex_measure_eq_zero_lem_348 h_step_hyp_60178.1).trans h_step_hyp_60178.2.2
    unfold ConvexMeasureNs412.coreArithmeticDef_1400
    exact div_nonneg (mul_nonneg (by norm_num)
        (add_nonneg hD (mul_nonneg S.hA.nonneg (by positivity))))
      S.val_fld_6058.le
  have h_step_hyp_56996 := (hNM S Z a y e p m m'' hy hF (by linarith)).2.2
  have h_eq_hyp_6142 := (hNM S Z b y' e' p m' m'' hy' hF (by linarith)).2.2
  have mvpoly_poly_tot_deg_le_lem_206 : |y.integrable_integral_eq_of_tendsto_lem * y'.integrable_integral_eq_of_tendsto_lem| ≤ e * e' := by
    rw [abs_mul]
    exact mul_le_mul h_step_hyp_56996 h_eq_hyp_6142 (abs_nonneg _) ((abs_nonneg _).trans h_step_hyp_56996)
  rw [FilteredRingGrading.convex_measure_eq_lem_3122 (show PlacedTensorLiouville.mass_2 (A.M.Sub Unit) = 1 from A.mass)]
  have a1 := abs_le.mp h2
  have a2 := abs_le.mp mvpoly_poly_tot_deg_le_lem_206
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

end Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CoreArithmeticNs3472
