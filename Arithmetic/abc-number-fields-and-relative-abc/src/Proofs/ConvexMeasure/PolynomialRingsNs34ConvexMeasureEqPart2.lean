import Proofs.WittSubspace.PolynomialRingsNs34SchemesCurvesNs34Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart34

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.E.PolynomialRingsNs34
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 CoreArithmeticNs3666

theorem convex_measure_eq_of_prime_lem_28 {A : MatrixLinearNs110} (q : Nat.Primes) (T : A.M.Sub Unit) {n : A.X q}
    (hn : (A.pl q).convex_measure_eq_lem_7024 n = 0) :
    (A.pl q).b (FilteredRingGrading.propIndicator T) n = A.primePrimeDef_26 q T n := by
  have e : (fun a => A.primePrimeDef_26 q ((FilteredRingGrading.propIndicator T).step a) n) = (Set.Ioc 0 1).indicator fun _ =>
      A.primePrimeDef_26 q T n := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [FilteredRingGrading.convex_measure_le_lem_3596 T h₀, witt_subspace_eq_zero_of_prime_lem q hn, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [FilteredRingGrading.convex_measure_lt_lem_182 T h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [FilteredRingGrading.convex_measure_eq_lem_5914 T h₁, prime_eq_zero_lem_42 q n, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  have fin : (Set.range (FilteredRingGrading.propIndicator T).step).Finite := by
    refine (Set.toFinite ({⊤, T, ⊥} : Set (A.M.Sub Unit))).subset ?_
    rintro _ ⟨a, rfl⟩
    rcases le_or_gt a 0 with h₀ | h₀
    · simp [FilteredRingGrading.convex_measure_le_lem_3596 T h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · simp [FilteredRingGrading.convex_measure_lt_lem_182 T h₀ h₁]
    · simp [FilteredRingGrading.convex_measure_eq_lem_5914 T h₁]
  rw [integral_eq_of_prime_lem_2 q fin hn, e, integral_indicator_const _ measurableSet_Ioc]
  simp

theorem mvpoly_poly_eq_lem_1076 {A : MatrixLinearNs110} (q : Nat.Primes) (n : A.X q) : (A.pl q).b 0 n = 0 := by
  have h := (A.pl q).convex_measure_eq_lem_1024 0 0 (0 : A.M.F) n
  rwa [FilteredRingGrading.convex_measure_eq_lem_2798, CoreArithmeticNs3666.zero_smul', NNReal.coe_zero, zero_mul] at h

theorem log_le_lem_1220 : MatrixLinearNs352 := by
  intro A d q n n' hn hn'
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T => ?_, fun y => ?_, fun S T => ?_, fun y hy => ?_, fun y w => ?_⟩
  · have h := Closed2.ConvexMeasureNs744.abs_le_lem_84 (T := (A.pl q).T) (A.prop_fld_224 q T).1 n n'
    simp only [MatrixLinearNs1182, primePrimeDef_26]
    rw [show d.deg T + Real.log q * (A.pl q).T.convexMeasureDef_562 (A.IsPolynomialRingsExistsPred102 q T) n.pt.1 -
        (d.deg T + Real.log q * (A.pl q).T.convexMeasureDef_562 (A.IsPolynomialRingsExistsPred102 q T) n'.pt.1) =
        Real.log q * ((A.pl q).T.convexMeasureDef_562 (A.IsPolynomialRingsExistsPred102 q T) n.pt.1 - (A.pl q).T.convexMeasureDef_562
            (A.IsPolynomialRingsExistsPred102 q T) n'.pt.1) by ring,
      abs_mul, abs_of_nonneg diff_on_diff_exists_lem_8]
    exact mul_le_mul_of_nonneg_left h diff_on_diff_exists_lem_8
  · have h := ((A.pl q).abs_eq_zero_lem_218 y 0).2.2.2.2 n n' hn hn'
    rw [mvpoly_poly_eq_lem_1076, mvpoly_poly_eq_lem_1076, sub_zero, sub_zero, FilteredRingGrading.convex_measure_eq_zero_lem_720] at h
    simp only [logPrimeDef_12]
    rw [show d.D y - Real.log q * (A.pl q).b y n - (d.D y - Real.log q * (A.pl q).b y n') =
        -(Real.log q * ((A.pl q).b y n - (A.pl q).b y n')) by
          ring, abs_neg, abs_mul, abs_of_nonneg diff_on_diff_exists_lem_8]
    exact mul_le_mul_of_nonneg_left h diff_on_diff_exists_lem_8
  · have h := ((A.pl q).abs_eq_zero_lem_218 (FilteredRingGrading.propIndicator S) (FilteredRingGrading.propIndicator T)).2.2.2.2 n Chain2.o hn (A.pl q).convex_measure_eq_zero_lem_570
    rw [(A.pl q).convex_measure_eq_zero_lem_268, (A.pl q).convex_measure_eq_zero_lem_268, sub_zero, sub_zero, convex_measure_eq_of_prime_lem_28 q S hn,
        convex_measure_eq_of_prime_lem_28 q T hn] at h
    have hc : dist (FilteredRingGrading.propIndicator S).matrix_linear_eq_lem_3254 (FilteredRingGrading.propIndicator T).matrix_linear_eq_lem_3254 ≤ √(ConvexMeasureNs2062.convexMeasureDef_34 S T) := by
      refine (FilteredRingGrading.abs_le_lem_1176 (A.pl q).convex_measure_eq_lem_1214 _ _).trans_eq ?_
      rw [← FilteredRingGrading.tendsto_lt_lem_4, Real.sqrt_sq dist_nonneg]
    exact h.trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
  · have h₁ := d.convex_measure_eq_zero_lem_348 hy
    have h₂ := (le_abs_self _).trans ((A.pl q).abs_le_lem_1136 y n)
    have h₃ := mul_le_mul_of_nonneg_left h₂ diff_on_diff_exists_lem_8
    simp only [logPrimeDef_12]
    nlinarith
  · have h := mul_le_mul_of_nonneg_left ((A.pl q).convex_measure_eq_zero_lem_526 y w).1 diff_on_diff_exists_lem_8
    simp only [logPrimeDef_12]
    linarith

theorem log_le_lem_728 : PolynomialRingsNs1402 := by
  intro A d q n hn
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  refine ⟨fun T c => ?_, fun C y z R hC hR polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz => ?_⟩
  · have hD := d.convex_measure_eq_lem_1554 c 0 (FilteredRingGrading.propIndicator T)
    have hb := (A.pl q).convex_measure_eq_lem_1024 c 0 (FilteredRingGrading.propIndicator T) n
    rw [FilteredRingGrading.convex_measure_eq_lem_2798] at hD hb
    simp only [logPrimeDef_12, MatrixLinearNs1182, hD, hb, d.convex_measure_eq_lem_822, convex_measure_eq_of_prime_lem_28 q T hn]
    ring
  · have hy' : ConvexMeasureNs1194 y 1 R := convex_measure_iff_lem_166.2 hy
    have hz' : ConvexMeasureNs1194 z 1 R := convex_measure_iff_lem_166.2 hz
    have box := hC y z 1 R one_pos (by exact_mod_cast hR) polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy' hz'
    rw [div_one] at box
    have col := mul_le_mul_of_nonneg_left (d.convex_measure_le_of_prime_lem_18 one_pos polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy' hz' q n hn) diff_on_diff_exists_lem_8
    have part := (d.log_prime_eq_lem_8 one_pos polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy' hz').sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (matrix_linear_le_lem_1636 ℓ y z)
    rw [Finset.sum_singleton] at part
    simp only [ConvexMeasureNs62.logPrimeSumDef_4] at box
    simp only [mul_add, mul_sub] at col
    simp only [logPrimeDef_12]
    linarith

end Arithmetic2.E.PolynomialRingsNs34
