module

public import Proofs.CoreArithmetic.FieldToF
public import Proofs.ConvexMeasure.TensorLiouvilleNs6ConvexMeasureLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field.TensorLiouvilleNs6
open PlacedTensorLiouville CoreArithmeticNs3666
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}

theorem core_arithmetic_le_lem_3142 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (v : Place 𝔏) (y : FilteredRingGrading 𝔏) {n n' : v.T.toConvexMeasureNs1682.X}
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

theorem core_arithmetic_le_lem_744 (Z : CoreArithmeticNs2216 B ι R) (y y' : M.F) :
    dist (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (Z.primeDef_126 y').matrix_linear_eq_lem_3254 ≤ dist y y' := by
  rw [← Z.core_arithmetic_eq_zero_lem_838, ← Z.core_arithmetic_eq_zero_lem_838]
  exact (Z.core_arithmetic_le_of_prime_lem_46 _ _).trans (FilteredRingGrading.abs_le_lem_1176 B.norm_iff_lem.convex_measure_eq_lem_1214 y y')

theorem core_arithmetic_le_lem_5550 (Z : CoreArithmeticNs2216 B ι R) (y : M.F) : norm_integral_eq_of_measurable_lem (Z.primeDef_126 y).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  rw [← Z.core_arithmetic_eq_zero_lem_838]
  exact (Z.convex_measure_eq_lem_1674 _).2

theorem core_arithmetic_le_lem_5898 (Z : CoreArithmeticNs2216 B ι R) (y z : M.F) (hz : (Set.range z.step).Finite) (s : ℝ≥0) :
    B.norm_iff_lem.b y (B.norm_iff_lem.nu_2 (s • z)) ≤ s * tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (Z.primeDef_126 z).matrix_linear_eq_lem_3254 + 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  set v := B.norm_iff_lem with core_arithmetic_eq_lem_15176
  have hm : mass_2 (M.Sub Unit) = 1 := v.convex_measure_eq_lem_1214
  set w : M.F := s • z with hw
  set z' : M.F := w.convex_measure_prop_lem 1 0 one_pos with hz'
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
  have h1 := core_arithmetic_le_lem_3142 v y (v.abs_eq_zero_lem_218 w w).2.1 (v.abs_eq_zero_lem_218 z' z').2.1
  have hy0 : 0 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := dist_nonneg
  have h_eq_hyp_8490 : v.b y (v.nu_2 w) ≤ v.b y (v.nu_2 z') + norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by nlinarith
  have h2 : v.b y (v.nu_2 z') ≤ tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (Z.primeDef_126 z').matrix_linear_eq_lem_3254 := convex_measure_le_lem_4272 Z y h_eq_hyp_8188 h_step_hyp_35362
  have h3 := convex_measure_le_lem_66 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (Z.primeDef_126 z').matrix_linear_eq_lem_3254 (Z.primeDef_126 w).matrix_linear_eq_lem_3254
  have hdr : dist (Z.primeDef_126 z').matrix_linear_eq_lem_3254 (Z.primeDef_126 w).matrix_linear_eq_lem_3254 ≤ 1 := by
    refine (core_arithmetic_le_lem_744 Z z' w).trans ?_
    rw [dist_comm]
    exact hd
  have h_step_hyp_14074 : (Z.primeDef_126 w).matrix_linear_eq_lem_3254 = s • (Z.primeDef_126 z).matrix_linear_eq_lem_3254 := by
    rw [hw, Z.convex_measure_eq_lem_6320, FilteredRingGrading.abs_eq_lem_792]
  rw [h_step_hyp_14074, convex_measure_eq_lem_5064, core_arithmetic_le_lem_5550] at h3
  rw [h_step_hyp_14074] at hdr
  have h5 := mul_le_of_le_one_right hy0 hdr
  linarith

theorem core_arithmetic_le_lem_2422 (Z : CoreArithmeticNs2216 B ι R) (y z : M.F) (s : ℝ≥0) :
    B.norm_iff_lem.b y (B.norm_iff_lem.nu_2 (s • z)) ≤ s * tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (Z.primeDef_126 z).matrix_linear_eq_lem_3254 + 2 * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  set v := B.norm_iff_lem with core_arithmetic_eq_lem_15176
  have hm : mass_2 (M.Sub Unit) = 1 := v.convex_measure_eq_lem_1214
  have hy0 : 0 ≤ norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := dist_nonneg
  have hs0 : (0 : ℝ) ≤ s := s.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := 2 * s * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨z₀, hz₀, hfin⟩ := Metric.dense_iff.mp FilteredRingGrading.abs_eq_lem_816 z (ε / K) (div_pos hε hK0)
  have hd : dist z z₀ < ε / K := by rw [dist_comm]; exact hz₀
  have core_arithmetic_exists_lem_828 : 0 ≤ dist z z₀ := dist_nonneg
  have h0 := core_arithmetic_le_lem_5898 Z y z₀ hfin s
  have h_eq_hyp_2426 : dist (v.nu_2 (s • z)) (v.nu_2 (s • z₀)) ≤ s * dist z z₀ :=
    ((v.abs_eq_zero_lem_218 _ _).1).trans ((FilteredRingGrading.abs_le_lem_1176 hm _ _).trans (le_of_eq (CoreArithmeticNs3666.tensor_liouville_eq_lem_858 s z z₀)))
  have h1 := core_arithmetic_le_lem_3142 v y (v.abs_eq_zero_lem_218 (s • z) (s • z)).2.1 (v.abs_eq_zero_lem_218 (s • z₀) (s • z₀)).2.1
  have h_eq_hyp_8490 : v.b y (v.nu_2 (s • z)) ≤ v.b y (v.nu_2 (s • z₀)) + norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * (s * dist z z₀) :=
    by linarith [mul_le_mul_of_nonneg_left h_eq_hyp_2426 hy0]
  have h3 := convex_measure_le_lem_66 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (Z.primeDef_126 z₀).matrix_linear_eq_lem_3254 (Z.primeDef_126 z).matrix_linear_eq_lem_3254
  have hdr : dist (Z.primeDef_126 z₀).matrix_linear_eq_lem_3254 (Z.primeDef_126 z).matrix_linear_eq_lem_3254 ≤ dist z z₀ := by
    refine (core_arithmetic_le_lem_744 Z z₀ z).trans (le_of_eq (dist_comm _ _))
  rw [core_arithmetic_le_lem_5550] at h3
  have h5 : tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (Z.primeDef_126 z₀).matrix_linear_eq_lem_3254 ≤ tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (Z.primeDef_126 z).matrix_linear_eq_lem_3254 + norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist z z₀ := by
    have := mul_le_mul_of_nonneg_left hdr hy0
    linarith
  have core_arithmetic_eq_lem_23628 : (s : ℝ) * tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (Z.primeDef_126 z₀).matrix_linear_eq_lem_3254 ≤
      s * tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (Z.primeDef_126 z).matrix_linear_eq_lem_3254 + s * (norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist z z₀) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h5 hs0
  have h7 : 2 * s * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist z z₀ ≤ ε := by
    have h_dvd_hyp_98 : 2 * s * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 * dist z z₀ ≤ K * dist z z₀ :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith) core_arithmetic_exists_lem_828
    have h_eq_hyp_32 : K * dist z z₀ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hd.le hK0.le
      rwa [mul_div_cancel₀ _ hK0.ne'] at this
    linarith
  nlinarith [h0, h_eq_hyp_8490, core_arithmetic_eq_lem_23628, h7]

end AnalyticZeroFree.Field.TensorLiouvilleNs6
