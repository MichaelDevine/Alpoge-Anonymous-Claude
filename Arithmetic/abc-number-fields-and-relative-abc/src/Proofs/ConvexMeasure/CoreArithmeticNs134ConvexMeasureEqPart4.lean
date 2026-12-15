import Proofs.CoreArithmetic.CoreArithmeticNs134PrimeEqPred42Part2

open MeasureTheory
open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace ConvexMeasureNs220

theorem convex_measure_eq_lem_6866 (A : ConvexMeasureReductionNs) (T : A.M.Sub Unit) (x : ℝ≥0) :
    A.D (x • FilteredRingGrading.propIndicator T) = -(x * A.deg_ne_lem T) := by
  have h := A.convex_measure_eq_lem_1554 x 0 (FilteredRingGrading.propIndicator T)
  rw [FilteredRingGrading.convex_measure_eq_lem_2798, A.convex_measure_eq_lem_822] at h
  rw [h, mul_neg]

theorem convex_measure_eq_of_prime_lem_16 (A : ConvexMeasureReductionNs) (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) (h0 : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0) :
    (A.mvpoly_poly_coeff_ne_zero_lem q).b (FilteredRingGrading.propIndicator T) n = A.B.primePrimeDef_26 q T n := by
  rw [(A.mvpoly_poly_coeff_ne_zero_lem q).integral_eq_lem_404 _ (ConvexMeasureNs2080.convex_measure_eq_zero_lem_768 T) n h0]
  have htop : (A.mvpoly_poly_coeff_ne_zero_lem q).T.convexMeasureDef_562 ((A.mvpoly_poly_coeff_ne_zero_lem q).IsPolynomialRingsExistsPred102 ⊤) n.pt.1 = 0 := by
    have h := (A.mvpoly_poly_coeff_ne_zero_lem q).T.card_mem_lem_6 (ι := Unit) n.pt.2
    rw [CoreArithmeticNs170.Sub.matrix_mem_lem_262] at h
    rw [(A.mvpoly_poly_coeff_ne_zero_lem q).core_arithmetic_eq_lem_14748, h, show (A.mvpoly_poly_coeff_ne_zero_lem q).T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n.pt.1 = 0 from h0, mul_zero]
  have hbot : (A.mvpoly_poly_coeff_ne_zero_lem q).T.convexMeasureDef_562 ((A.mvpoly_poly_coeff_ne_zero_lem q).IsPolynomialRingsExistsPred102 ⊥) n.pt.1 = 0 := by
    rw [(A.mvpoly_poly_coeff_ne_zero_lem q).matrix_eq_lem_1346]
    exact (A.mvpoly_poly_coeff_ne_zero_lem q).T.card_abs_eq_zero_lem_12 n.pt.2
  have e : (fun β => (A.mvpoly_poly_coeff_ne_zero_lem q).T.convexMeasureDef_562 ((A.mvpoly_poly_coeff_ne_zero_lem q).IsPolynomialRingsExistsPred102 ((FilteredRingGrading.propIndicator T).step β)) n.pt.1) =
      (Set.Ioc 0 1).indicator fun _ => (A.mvpoly_poly_coeff_ne_zero_lem q).T.convexMeasureDef_562 ((A.mvpoly_poly_coeff_ne_zero_lem q).IsPolynomialRingsExistsPred102 T) n.pt.1 := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [FilteredRingGrading.convex_measure_le_lem_3596 T h₀, htop, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [FilteredRingGrading.convex_measure_lt_lem_182 T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [FilteredRingGrading.convex_measure_eq_lem_5914 T h₁, hbot, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [e, integral_indicator_const _ measurableSet_Ioc]
  simp [CoreArithmeticNs2482.primePrimeDef_26, A.B.prop_fld_2220]

end ConvexMeasureNs220

theorem convex_measure_eq_lem_5702 : ConvexMeasureNs220 := by
  intro A q n T x h0
  have hb := (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_1024 x 0 (FilteredRingGrading.propIndicator T) n
  rw [FilteredRingGrading.convex_measure_eq_lem_2798] at hb
  rw [ConvexMeasureReductionNs.logPrimeDef_12, ConvexMeasureReductionNs.MatrixLinearNs1182, ConvexMeasureNs220.convex_measure_eq_lem_6866, hb, ConvexMeasureNs220.convex_measure_eq_of_prime_lem_16 A q n T h0]
  ring

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
