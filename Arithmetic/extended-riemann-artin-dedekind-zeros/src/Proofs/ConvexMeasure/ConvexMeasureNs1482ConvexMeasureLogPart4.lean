module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem convex_measure_prop_of_log_lem_74 (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : w.ConvexMeasureNs1206 sc Q a)
    (ζ ζ' : ZmodLogZmodStruct w sc q a) : MatrixLinearExpansionNs ζ.toConvexMeasureNs1988 ζ'.toConvexMeasureNs1988 (2 / sc.T) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have log_height_finrank_eq_zero_of_mvpoly_poly_lem : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    have hs := Real.sq_sqrt (le_trans zero_le_one val_fld_5822)
    have hs0 := Real.sqrt_nonneg sc.T
    nlinarith
  have h_log_le_hyp_1100 : Real.log Q ≤ sc.T / 2 := h_step_hyp_55370.trans log_height_finrank_eq_zero_of_mvpoly_poly_lem
  intro X hX
  obtain ⟨B, h_ne_zero_hyp_2002, hBX⟩ := MatrixLinearNs370.sum_eq_zero_of_submodule_card_lem (ZMod Q) hX.1
  have h_step_hyp_44596 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X) := convex_measure_iff_lem_102.2 ⟨h_ne_zero_hyp_2002, hX, hBX⟩
  have h1 := ζ.cell Q hQ h_log_le_hyp_1100 _J B X h_step_hyp_44596
  have h2 := ζ'.cell Q hQ h_log_le_hyp_1100 _J B X h_step_hyp_44596
  have hm : (ζ.Y X).integrable_integral_eq_of_tendsto_lem = 0 := ζ.mean X hX
  have hm' : (ζ'.Y X).integrable_integral_eq_of_tendsto_lem = 0 := ζ'.mean X hX
  have hmm : (ζ.Y X ⊞₂ ζ'.Y X).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hm, hm', add_zero]
  have hc := ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_eq_lem_3472 w.A.toConvexMeasureNs210 hX.1 h_ne_zero_hyp_2002.1 hBX.symm (convex_measure_eq_lem_3976 (A := w.A) hm)
    (convex_measure_eq_lem_3976 (A := w.A) hm') (convex_measure_eq_lem_3976 (A := w.A) hmm) (ζ.fix X hX) (ζ'.fix X hX) 1
  simp only [one_smul] at hc
  show dist (ζ.Y X) (ζ'.Y X) ≤ 2 / sc.T
  rw [← hc]
  calc dist (ζ.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) (ζ'.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B)
      ≤ dist (ζ.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) (_J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) +
        dist (_J.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) (ζ'.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) :=
        dist_triangle _ _ _
    _ ≤ 1 / sc.T + 1 / sc.T := add_le_add (by rw [dist_comm]; exact h1) h2
    _ = 2 / sc.T := by ring

end ArtinDedekindLSeries.ConvexMeasureNs1482
