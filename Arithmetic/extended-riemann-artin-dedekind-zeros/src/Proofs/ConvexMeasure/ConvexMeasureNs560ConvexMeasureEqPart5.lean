module
public import Proofs.ConvexMeasure.ConvexMeasureNs560Iff8
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasure1488
public import Proofs.ConvexMeasure.ConvexMeasureNs1436ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.MatrixLinear.MatrixLinearNs2396SuppEq50Part2
public import Proofs.MatrixLinear.MatrixLinearNs1650MatrixLinearEqPart3
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart38
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem convex_measure_eq_lem_7598 (t : ℝ≥0) :
    primeIntegralPrimeDef p (t • artinGaloisDef_1432 U) (t • artinGaloisDef_1432 U) = (t : ℝ) ^ 2 * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  unfold primeIntegralPrimeDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem sum_eq_lem_2158 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (v : Node2) :
    norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (val_iff_lem_8 ι r) v) ^ 2 =
      (∑ i : Fin (r + 1), ((r : ℝ) - i) ^ 2) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  have hb := convex_measure_prop_lem_216 (p := p) (r := r) hW hUo hUI
  rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_1360 S hb hb (convex_measure_eq_lem_6850 (ι := ι)) v, primeSumPrimeDef, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : convexMeasureDef_56 r 1 (artinGaloisDef_1432 U) i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U) := by
    funext k μ
    simp only [convexMeasureDef_56, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  have e0 : (((r - (i : ℕ) : ℕ) : ℝ≥0) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U)) 0 = ((r - (i : ℕ) : ℕ) : ℝ≥0) • artinGaloisDef_1432 U := by
    funext μ
    simp [AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
  rw [e, AnalyticZeroFree.Cone.matrixMatrixDef_4, Finset.sum_range_one, e0, AnalyticZeroFree.Cone.ConvexMeasureNs2132.convex_measure_mem_lem_494 hUI, convex_measure_eq_lem_7598]
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_natCast, Nat.cast_sub hi]

theorem sum_eq_lem_268 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (v : Node2) :
    norm_integral_eq_of_measurable_lem (IsConvexMeasureExistsPred2 S U lam ι r v) ^ 2 = (∑ i, rho r i ^ 2) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) := by
  have h_eq_hyp_3362 := (S.matrix_linear_prop_lem_890 (ι := ι) h_step_hyp_7150 0 (r + 1)).1
  have h_witt_le_hyp := convex_measure_prop_lem_776 S (r := r) (ι := ι) hW hUo hUI h_step_hyp_7150 v
  have coreArithmeticDef_1500 := (h_eq_hyp_3362.symm.polynomial_rings_iff_lem_330 _).1 h_witt_le_hyp
  have hT := sum_eq_lem_2158 S (ι := ι) (r := r) hW hUo hUI v
  have h_le_hyp_10418 := ConvexMeasureNs1436.sum_eq_lem_2442 S (r := r) (ι := ι) hW hUo hUI h_step_hyp_7150 v
  have h_step_hyp_28710 := (convex_measure_eq_lem_916 (show S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) ⊞₂ S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1) = 0 from h_eq_hyp_3362)).1
  have IsConvexMeasureExistsPred82 := (S.matrix_linear_prop_lem_918 (ι := ι) (m := 0) h_step_hyp_7150).matrix_linear_eq_lem_11436 (matrix_linear_le_lem_1164 (r + 1))
  rw [S.matrix_linear_eq_lem_7706 (lam := lam) (matrix_linear_le_lem_1164 (r + 1)), MatrixLinearNs2396.supp_eq_lem_50, abs_sum_eq_lem_22 (fun _ => le_rfl),
    ← MatrixLinearNs2396.supp_eq_lem_50] at IsConvexMeasureExistsPred82
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at IsConvexMeasureExistsPred82
  unfold IsConvexMeasureExistsPred2
  rw [convex_measure_le_lem_3988, ← convex_measure_eq_zero_lem_266 (((r : ℝ≥0) / 2) • _), convex_measure_le_lem_1476, convex_measure_eq_zero_lem_266, convex_measure_eq_lem_5064, hT, h_step_hyp_28710, IsConvexMeasureExistsPred82]
  have h_le_hyp_10528 : tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (val_iff_lem_8 ι r) v) (S.matrixLinearDef_632 (artinGaloisDef_1432 U) lam ι 0 (r + 1)) =
      -((∑ i : Fin (r + 1), ((r : ℝ) - i)) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U)) := by
    linarith
  rw [h_le_hyp_10528]
  have hρ : ∑ i, rho r i ^ 2 =
      ∑ i : Fin (r + 1), ((r : ℝ) - i) ^ 2 - r * ∑ i : Fin (r + 1), ((r : ℝ) - i) + (r + 1) * ((r : ℝ) / 2) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hc : (r + 1 : ℝ) * ((r : ℝ) / 2) ^ 2 = ∑ _i : Fin (r + 1), ((r : ℝ) / 2) ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [rho]
    ring
  rw [hρ]
  push_cast
  ring

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs560
