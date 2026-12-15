import Proofs.ConvexMeasure.CoreArithmeticNs2056ConvexMeasureLePart2
import Proofs.ConvexMeasure.CoreArithmeticNs134ConvexMeasureEqPart4

open scoped NNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville CoreArithmeticNs3666 Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs3478

theorem mvpoly_poly_eq_lem_1076 (A : ConvexMeasureReductionNs) (q : Nat.Primes) (n : A.X q) : (A.mvpoly_poly_coeff_ne_zero_lem q).b 0 n = 0 := by
  have h := (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_1024 0 0 (0 : A.M.F) n
  rwa [FilteredRingGrading.convex_measure_eq_lem_2798, CoreArithmeticNs3666.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem log_abs_le_of_prime_lem_6 (A : ConvexMeasureReductionNs) (q : Nat.Primes) (n n' : A.X q) (T : A.M.Sub Unit) :
    |A.MatrixLinearNs1182 q n T - A.MatrixLinearNs1182 q n' T| ≤ Real.log q * dist n n' := by
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := Closed2.ConvexMeasureNs744.abs_le_lem_84 (T := (A.mvpoly_poly_coeff_ne_zero_lem q).T) (A.B.prop_fld_224 q T).1 n n'
  rw [ConvexMeasureReductionNs.MatrixLinearNs1182, ConvexMeasureReductionNs.MatrixLinearNs1182, show A.deg_ne_lem T + Real.log q * A.B.primePrimeDef_26 q T
      n - (A.deg_ne_lem T + Real.log q * A.B.primePrimeDef_26 q T n') =
      Real.log q * (A.B.primePrimeDef_26 q T n - A.B.primePrimeDef_26 q T n') by ring, abs_mul, abs_of_nonneg diff_on_diff_exists_lem_8]
  exact mul_le_mul_of_nonneg_left h diff_on_diff_exists_lem_8

theorem log_abs_le_of_prime_lem_4 (A : ConvexMeasureReductionNs) (q : Nat.Primes) (n n' : A.X q) (hn : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0)
    (hn' : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n' = 0) (y : A.M.F) :
    |A.logPrimeDef_12 q n y - A.logPrimeDef_12 q n' y| ≤ Real.log q * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist n n') := by
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have h := ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 y 0).2.2.2.2 n n' hn hn'
  rw [mvpoly_poly_eq_lem_1076, mvpoly_poly_eq_lem_1076, sub_zero, sub_zero, FilteredRingGrading.convex_measure_eq_zero_lem_720] at h
  rw [ConvexMeasureReductionNs.logPrimeDef_12, ConvexMeasureReductionNs.logPrimeDef_12, show A.D y - Real.log q *
      (A.mvpoly_poly_coeff_ne_zero_lem q).b y n - (A.D y - Real.log q * (A.mvpoly_poly_coeff_ne_zero_lem q).b y n') =
      -(Real.log q * ((A.mvpoly_poly_coeff_ne_zero_lem q).b y n - (A.mvpoly_poly_coeff_ne_zero_lem q).b y n')) by
        ring, abs_neg, abs_mul, abs_of_nonneg diff_on_diff_exists_lem_8]
  exact mul_le_mul_of_nonneg_left h diff_on_diff_exists_lem_8

theorem abs_le_of_prime_lem_14 (A : ConvexMeasureReductionNs) (q : Nat.Primes) (n : A.X q) (hn : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0)
    (S T : A.M.Sub Unit) :
    |A.B.primePrimeDef_26 q S n - A.B.primePrimeDef_26 q T n| ≤ √(ConvexMeasureNs2062.convexMeasureDef_34 S T) * dist n Chain2.o := by
  have h := ((A.mvpoly_poly_coeff_ne_zero_lem q).abs_eq_zero_lem_218 (FilteredRingGrading.propIndicator S) (FilteredRingGrading.propIndicator T)).2.2.2.2 n Chain2.o hn (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_570
  rw [(A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_268, (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_zero_lem_268, sub_zero, sub_zero, ConvexMeasureNs220.convex_measure_eq_of_prime_lem_16 A q n S hn,
    ConvexMeasureNs220.convex_measure_eq_of_prime_lem_16 A q n T hn] at h
  have hc : dist (FilteredRingGrading.propIndicator S).matrix_linear_eq_lem_3254 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 ≤ √(ConvexMeasureNs2062.convexMeasureDef_34 S T) := by
    refine (FilteredRingGrading.abs_le_lem_1176 (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_1214 _ _).trans_eq ?_
    rw [← FilteredRingGrading.tendsto_lt_lem_4, Real.sqrt_sq dist_nonneg]
  exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)

end CoreArithmeticNs3478

theorem core_arithmetic_eq_lem_24046 : CoreArithmeticNs3478 := fun A q n n' hn hn' =>
  ⟨CoreArithmeticNs3478.log_abs_le_of_prime_lem_6 A q n n', CoreArithmeticNs3478.log_abs_le_of_prime_lem_4 A q n n' hn hn',
      CoreArithmeticNs3478.abs_le_of_prime_lem_14 A q n hn⟩

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
