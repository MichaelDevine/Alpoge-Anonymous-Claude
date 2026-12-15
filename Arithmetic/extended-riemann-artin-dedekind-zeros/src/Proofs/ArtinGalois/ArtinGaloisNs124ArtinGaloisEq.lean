module

public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart61
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.ConvexMeasureNs320ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs124
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_eq_zero_lem_212 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r q : ℕ) [NeZero q] (t : ℝ) (X : towerBound → convexMeasureDef_696 E.w.D q), 1 ≤ m → (r : ℝ) ≤ E.Z → 0 ≤ t →
      t ≤ E.g.β * E.Z → E.IsArtinGaloisLePred72 m r q → MatrixLinearNs1134 X →
      E.S.convex_measure_eq_lem_7024 (E.S.nu_2 (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r X))) = 0 ∧
        dist (E.S.nu_2 (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r X))) Chain2.o ≤ E.A * E.Z ^ 2 := by
  refine ⟨0, fun E _ m r q _ t X _ hr ht h_step_hyp_60990 _ hX => ⟨(E.S.norm_iff_lem.abs_eq_zero_lem_218 _ 0).2.1, ?_⟩⟩
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have IsConvexMeasureExistsPred82 : (1 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
  have hloc : Loc (E.tensor_liouville_le_lem_2 r X) := hX.1.convex_measure_eq_lem_7476 fun ω ω' h => by
    simp only [SchemesCurvesNs564.tensor_liouville_le_lem_2, Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, h]
  have hH : H (E.tensor_liouville_le_lem_2 r X) ≤ Real.log (Fintype.card (convexMeasureDef_696 E.w.D (E.P ^ r))) :=
    PlacedTensorLiouville.Heights.ConvexMeasureNs320.log_card_le_lem_28 hloc
  have hP : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.pos
  have hcard : (Fintype.card (convexMeasureDef_696 E.w.D (E.P ^ r)) : ℝ) = ((E.P : ℝ) ^ Fintype.card E.w.D) ^ r := by
    rw [show Fintype.card (convexMeasureDef_696 E.w.D (E.P ^ r)) = (E.P ^ r) ^ Fintype.card E.w.D by
      simp [convexMeasureDef_696, Fintype.card_fun, ZMod.card]]
    push_cast
    rw [← pow_mul, ← pow_mul, mul_comm]
  have h_log_card_le_hyp_24 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
    Real.log_le_log (pow_pos hP _) E.pow_le
  have h_log_le_hyp_792 : 0 ≤ Real.log E.Z := Real.log_nonneg IsConvexMeasureExistsPred82
  have h_zmod_ne_zero_hyp_6 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have diff_on_diff_exists_lem_8 : Real.log (Fintype.card (convexMeasureDef_696 E.w.D (E.P ^ r))) ≤ E.Z ^ 2 := by
    rw [hcard, Real.log_pow]
    calc (r : ℝ) * Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ E.Z * Real.log E.Z :=
          mul_le_mul hr h_log_card_le_hyp_24 (Real.log_nonneg (one_le_pow₀ (by exact_mod_cast E.p.1.P.prop.one_lt.le)))
            (by linarith)
      _ ≤ E.Z * E.Z := mul_le_mul_of_nonneg_left h_zmod_ne_zero_hyp_6 (by linarith)
      _ = E.Z ^ 2 := by ring
  have h1 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r X)) ^ 2 ≤ E.Z ^ 2 := by
    rw [convex_measure_eq_lem_5852 hloc]
    exact hH.trans diff_on_diff_exists_lem_8
  have h0 := convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r X))
  have hn : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r X)) ≤ E.Z := by nlinarith
  have hc' : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r X)).matrix_linear_eq_lem_3254 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r X)) := by
    have h2 := FilteredRingGrading.convex_measure_eq_lem_4926 (by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact E.w.W.mass) (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r X))
    have h3 := convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r X)).matrix_linear_eq_lem_3254
    nlinarith [sq_nonneg (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r X)).integrable_integral_eq_of_tendsto_lem]
  have htA : t ≤ (E.A : ℝ) := by
    simp only [SchemesCurvesNs564.A, Real.coe_toNNReal']
    exact h_step_hyp_60990.trans (le_max_left _ _)
  calc dist (E.S.nu_2 (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r X))) Chain2.o
        = norm_integral_eq_of_measurable_lem (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r X)).matrix_linear_eq_lem_3254 := E.S.norm_iff_lem.abs_eq_zero_lem_38 _
    _ = t * norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r X)).matrix_linear_eq_lem_3254 := by rw [FilteredRingGrading.abs_eq_lem_792, convex_measure_eq_lem_6884, Real.coe_toNNReal _ ht]
    _ ≤ t * E.Z ^ 2 := mul_le_mul_of_nonneg_left (hc'.trans (hn.trans (by nlinarith))) ht
    _ ≤ E.A * E.Z ^ 2 := mul_le_mul_of_nonneg_right htA (by positivity)

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs124

end
