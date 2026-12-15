module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticEqPart19

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666

theorem core_arithmetic_le_lem_2422 {A : MatrixLinearNs110} (h : ConvexMeasureNs224 A) (P : Nat.Primes) (y z : A.M.F) (s : ℝ≥0) :
    (A.pl P).b y ((A.pl P).nu_2 (s • z)) ≤
      s * tensorLiouvilleDef_126 (A.primeDef_126 P y).matrix_linear_eq_lem_3254 (A.primeDef_126 P z).matrix_linear_eq_lem_3254 + 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  set v := A.pl P with core_arithmetic_eq_lem_15176
  have hm : mass_2 (A.M.Sub Unit) = 1 := v.convex_measure_eq_lem_1214
  have hy0 : 0 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := dist_nonneg
  have hs0 : (0 : ℝ) ≤ s := s.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := 2 * s * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨z₀, hz₀, hfin⟩ := Metric.dense_iff.mp FilteredRingGrading.abs_eq_lem_816 z (ε / K) (div_pos hε hK0)
  have hd : dist z z₀ < ε / K := by rw [dist_comm]; exact hz₀
  have core_arithmetic_exists_lem_828 : 0 ≤ dist z z₀ := dist_nonneg
  have h0 := core_arithmetic_le_of_prime_lem_50 h P y z₀ hfin s
  have h_eq_hyp_2426 : dist (v.nu_2 (s • z)) (v.nu_2 (s • z₀)) ≤ s * dist z z₀ :=
    ((v.abs_eq_zero_lem_218 _ _).1).trans ((FilteredRingGrading.abs_le_lem_1176 hm _ _).trans (le_of_eq (CoreArithmeticNs3666.tensor_liouville_eq_lem_858 s z z₀)))
  have h1 := core_arithmetic_le_lem_1606 v y (v.abs_eq_zero_lem_218 (s • z) (s • z)).2.1 (v.abs_eq_zero_lem_218 (s • z₀) (s • z₀)).2.1
  have h_eq_hyp_8490 : v.b y (v.nu_2 (s • z)) ≤ v.b y (v.nu_2 (s • z₀)) + norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * (s * dist z z₀) :=
    by linarith [mul_le_mul_of_nonneg_left h_eq_hyp_2426 hy0]
  have h3 := convex_measure_le_lem_66 (A.primeDef_126 P y).matrix_linear_eq_lem_3254 (A.primeDef_126 P z₀).matrix_linear_eq_lem_3254 (A.primeDef_126 P z).matrix_linear_eq_lem_3254
  have hdr : dist (A.primeDef_126 P z₀).matrix_linear_eq_lem_3254 (A.primeDef_126 P z).matrix_linear_eq_lem_3254 ≤ dist z z₀ := by
    rw [core_arithmetic_eq_zero_of_prime_lem_10, core_arithmetic_eq_zero_of_prime_lem_10]
    have h4 := (MatrixLinearNs110.convex_measure_le_lem_2554 P).dist_le_mul z₀.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254
    simp only [NNReal.coe_one, one_mul] at h4
    refine h4.trans ((FilteredRingGrading.abs_le_lem_1176 hm z₀ z).trans ?_)
    rw [dist_comm]
  have hnr : norm_integral_eq_of_measurable_lem (A.primeDef_126 P y).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
    rw [core_arithmetic_eq_zero_of_prime_lem_10, MatrixLinearNs110.convex_measure_eq_lem_3584]
  rw [hnr] at h3
  have h5 : tensorLiouvilleDef_126 (A.primeDef_126 P y).matrix_linear_eq_lem_3254 (A.primeDef_126 P z₀).matrix_linear_eq_lem_3254 ≤ tensorLiouvilleDef_126 (A.primeDef_126 P y).matrix_linear_eq_lem_3254 (A.primeDef_126 P z).matrix_linear_eq_lem_3254 + norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist z z₀ := by
    have := mul_le_mul_of_nonneg_left hdr hy0
    linarith
  have core_arithmetic_eq_lem_23628 : (s : ℝ) * tensorLiouvilleDef_126 (A.primeDef_126 P y).matrix_linear_eq_lem_3254 (A.primeDef_126 P z₀).matrix_linear_eq_lem_3254 ≤
      s * tensorLiouvilleDef_126 (A.primeDef_126 P y).matrix_linear_eq_lem_3254 (A.primeDef_126 P z).matrix_linear_eq_lem_3254 + s * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist z z₀) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h5 hs0
  have h7 : 2 * s * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist z z₀ ≤ ε := by
    have h_dvd_hyp_98 : 2 * s * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist z z₀ ≤ K * dist z z₀ :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith) core_arithmetic_exists_lem_828
    have h_eq_hyp_32 : K * dist z z₀ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hd.le hK0.le
      rwa [mul_div_cancel₀ _ hK0.ne'] at this
    linarith
  nlinarith [h0, h_eq_hyp_8490, core_arithmetic_eq_lem_23628, h7]

end AnalyticZeroFree
