module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureIff
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666

theorem core_arithmetic_eq_zero_of_prime_lem_10 {A : MatrixLinearNs110} (P : Nat.Primes) (y : A.M.F) : (A.primeDef_126 P y).matrix_linear_eq_lem_3254 = A.primeDef_126 P y.matrix_linear_eq_lem_3254 := by
  simp only [FilteredRingGrading.matrix_linear_eq_lem_3254, MatrixLinearNs110.convex_measure_eq_lem_1674, MatrixLinearNs110.convex_measure_eq_lem_7690]

theorem core_arithmetic_le_lem_1606 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) (y : FilteredRingGrading 𝔏) {n n' : v.T.toConvexMeasureNs1682.X}
    (hn : v.convex_measure_eq_lem_7024 n = 0) (hn' : v.convex_measure_eq_lem_7024 n' = 0) : v.b y n ≤ v.b y n' + norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist n n' := by
  have polynomial_rings_eq_lem_496 : ∀ m, v.b 0 m = 0 := by
    intro m
    have h := v.abs_le_lem_1136 0 m
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_720] at h
    have h0 : norm_integral_eq_of_measurable_lem (0 : FilteredRingGrading 𝔏) = 0 := by simp [norm_integral_eq_of_measurable_lem]
    rw [h0, zero_mul] at h
    exact abs_nonpos_iff.mp h
  have h := ((v.abs_eq_zero_lem_218 y 0).2.2.2.2) n n' hn hn'
  rw [polynomial_rings_eq_lem_496, polynomial_rings_eq_lem_496, sub_zero, sub_zero, FilteredRingGrading.convex_measure_eq_zero_lem_720] at h
  have h' : dist y.matrix_linear_eq_lem_3254 0 = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := rfl
  rw [h'] at h
  linarith [(abs_le.mp h).2]

theorem core_arithmetic_le_of_prime_lem_50 {A : MatrixLinearNs110} (h : ConvexMeasureNs224 A) (P : Nat.Primes) (y z : A.M.F)
    (hz : (Set.range z.step).Finite) (s : ℝ≥0) :
    (A.pl P).b y ((A.pl P).nu_2 (s • z)) ≤
      s * tensorLiouvilleDef_126 (A.primeDef_126 P y).matrix_linear_eq_lem_3254 (A.primeDef_126 P z).matrix_linear_eq_lem_3254 + 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  set v := A.pl P with core_arithmetic_eq_lem_15176
  have hm : mass_2 (A.M.Sub Unit) = 1 := v.convex_measure_eq_lem_1214
  set w : A.M.F := s • z with hw
  set z' : A.M.F := w.convex_measure_prop_lem 1 0 one_pos with hz'
  have h_eq_hyp_7792 : (Set.range w.step).Finite := FilteredRingGrading.abs_eq_lem_826 hz s
  have h_eq_hyp_8188 : (Set.range z'.step).Finite := by
    refine h_eq_hyp_7792.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, (FilteredRingGrading.convex_measure_eq_lem_5548 1 0 one_pos w a).symm⟩
  have h_step_hyp_35362 : ∀ a : ℝ, z'.step a = z'.step ((⌈a⌉ : ℤ) : ℝ) := by
    intro a
    simp [hz', FilteredRingGrading.convex_measure_eq_lem_5548]
  have hd : dist w z' ≤ 1 := by
    have h1 := FilteredRingGrading.convex_measure_le_lem_3330 (θ := 0) one_pos w
    rwa [hm, Real.sqrt_one, one_mul] at h1
  have h_eq_hyp_2426 : dist (v.nu_2 w) (v.nu_2 z') ≤ 1 :=
    ((v.abs_eq_zero_lem_218 w z').1).trans ((FilteredRingGrading.abs_le_lem_1176 hm w z').trans hd)
  have h1 := core_arithmetic_le_lem_1606 v y (v.abs_eq_zero_lem_218 w w).2.1 (v.abs_eq_zero_lem_218 z' z').2.1
  have hy0 : 0 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := dist_nonneg
  have h_eq_hyp_8490 : v.b y (v.nu_2 w) ≤ v.b y (v.nu_2 z') + norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by nlinarith
  have h2 : v.b y (v.nu_2 z') ≤ tensorLiouvilleDef_126 (A.primeDef_126 P y).matrix_linear_eq_lem_3254 (A.primeDef_126 P z').matrix_linear_eq_lem_3254 := h P y z' h_eq_hyp_8188 h_step_hyp_35362
  have h3 := convex_measure_le_lem_66 (A.primeDef_126 P y).matrix_linear_eq_lem_3254 (A.primeDef_126 P z').matrix_linear_eq_lem_3254 (A.primeDef_126 P w).matrix_linear_eq_lem_3254
  have hdr : dist (A.primeDef_126 P z').matrix_linear_eq_lem_3254 (A.primeDef_126 P w).matrix_linear_eq_lem_3254 ≤ 1 := by
    rw [core_arithmetic_eq_zero_of_prime_lem_10, core_arithmetic_eq_zero_of_prime_lem_10]
    have h4 := (MatrixLinearNs110.convex_measure_le_lem_2554 P).dist_le_mul z'.matrix_linear_eq_lem_3254 w.matrix_linear_eq_lem_3254
    simp only [NNReal.coe_one, one_mul] at h4
    refine h4.trans ((FilteredRingGrading.abs_le_lem_1176 hm z' w).trans ?_)
    rw [dist_comm]
    exact hd
  have hnr : norm_integral_eq_of_measurable_lem (A.primeDef_126 P y).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
    rw [core_arithmetic_eq_zero_of_prime_lem_10, MatrixLinearNs110.convex_measure_eq_lem_3584]
  have h_step_hyp_14074 : (A.primeDef_126 P w).matrix_linear_eq_lem_3254 = s • (A.primeDef_126 P z).matrix_linear_eq_lem_3254 := by
    rw [hw, MatrixLinearNs110.convex_measure_eq_lem_6320, FilteredRingGrading.abs_eq_lem_792]
  rw [h_step_hyp_14074, convex_measure_eq_lem_5064, hnr] at h3
  rw [h_step_hyp_14074] at hdr
  have h5 := mul_le_of_le_one_right hy0 hdr
  linarith

end AnalyticZeroFree
