module
public import Proofs.CoreArithmetic.FieldToF
import Proofs.CoreArithmetic.TensorLiouvilleNs6CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs2216CoreArithmeticEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart61
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure562Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart78
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs504Part2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.TensorLiouvilleNs6
open PlacedTensorLiouville CoreArithmeticNs3666
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}

theorem convex_measure_le_lem_2774 (Z : CoreArithmeticNs2216 B ι R) {y z : M.F} (hy : (Set.range y.step).Finite)
    (hz : (Set.range z.step).Finite) (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.norm_iff_lem.b y (B.norm_iff_lem.nu_2 z) ≤ tensorLiouvilleDef_126 (Z.primeDef_126 y) (Z.primeDef_126 z).matrix_linear_eq_lem_3254 := by
  have core_arithmetic_le_lem_1142 : B.norm_iff_lem.convex_measure_eq_lem_7024 (B.norm_iff_lem.nu_2 z) = 0 := (B.norm_iff_lem.abs_eq_zero_lem_218 z z).2.1
  rw [B.norm_iff_lem.integral_eq_lem_404 y hy _ core_arithmetic_le_lem_1142]
  obtain ⟨MatrixLinearNs1918, h_step_hyp_14068⟩ := FilteredRingGrading.convex_measure_eq_lem_3892 hy
  have hR : (0 : ℝ) ≤ MatrixLinearNs1918 := MatrixLinearNs1918.2
  have core_arithmetic_eq_lem_22782 : Z.red (⊥ : M.Sub Unit) = ⊥ := Z.matrix_le_lem_114
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : (Z.primeDef_126 y).step (-(MatrixLinearNs1918 : ℝ)) = ⊤ := by
    rw [Z.convex_measure_eq_lem_2754, h_step_hyp_14068.low _ le_rfl, Z.witt_subspace_eq_lem_2762]
  have h_step_hyp_34514 : ∀ a > (MatrixLinearNs1918 : ℝ), (Z.primeDef_126 y).step a = ⊥ := fun a ha => by
    rw [Z.convex_measure_eq_lem_2754, h_step_hyp_14068.high a ha, core_arithmetic_eq_lem_22782]
  have h_le_hyp_10594 : mass_2 (R.Sub Unit) = 1 := Z.val_fld_6486
  rw [FilteredRingGrading.integral_eq_lem_346 hR polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_34514, FilteredRingGrading.convex_measure_eq_zero_lem_532 h_le_hyp_10594, mul_zero, zero_add]
  have hbot : B.norm_iff_lem.T.convexMeasureDef_562 (B.norm_iff_lem.IsPolynomialRingsExistsPred102 (⊥ : M.Sub Unit)) (B.norm_iff_lem.nu_2 z).pt.1 = 0 := by
    rw [B.norm_iff_lem.matrix_eq_lem_1346]; exact Closed2.card_abs_eq_zero_lem_12 (B.norm_iff_lem.nu_2 z).pt.2
  have htop : B.norm_iff_lem.T.convexMeasureDef_562 (B.norm_iff_lem.IsPolynomialRingsExistsPred102 (⊤ : M.Sub Unit)) (B.norm_iff_lem.nu_2 z).pt.1 = 0 := by
    rw [B.norm_iff_lem.core_arithmetic_eq_lem_14748, Closed2.ConvexMeasureNs744.convex_measure_eq_lem_3062 (B.norm_iff_lem.nu_2 z).pt.2]; exact core_arithmetic_le_lem_1142
  have witt_subspace_eq_zero_lem_174 : ∀ a ∉ Set.Ioc (-(MatrixLinearNs1918 : ℝ)) MatrixLinearNs1918,
      B.norm_iff_lem.T.convexMeasureDef_562 (B.norm_iff_lem.IsPolynomialRingsExistsPred102 (y.step a)) (B.norm_iff_lem.nu_2 z).pt.1 = 0 := by
    intro a ha
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ha
    rcases ha with ha | ha
    · rw [h_step_hyp_14068.low a ha]; exact htop
    · rw [h_step_hyp_14068.high a ha]; exact hbot
  rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero witt_subspace_eq_zero_lem_174,
    ← intervalIntegral.integral_of_le (by linarith)]
  have hfi : MeasureTheory.Integrable fun a => B.norm_iff_lem.T.convexMeasureDef_562 (B.norm_iff_lem.IsPolynomialRingsExistsPred102 (y.step a)) (B.norm_iff_lem.nu_2 z).pt.1 :=
    FilteredRingGrading.integrable_eq_lem_136 hy (fun S => B.norm_iff_lem.T.convexMeasureDef_562 (B.norm_iff_lem.IsPolynomialRingsExistsPred102 S) (B.norm_iff_lem.nu_2 z).pt.1) hbot htop
  refine intervalIntegral.integral_mono_on (by linarith) hfi.intervalIntegrable
    (FilteredRingGrading.integrable_eq_lem_222 (Z.primeDef_126 y) _ _ _) (fun a _ => ?_)
  rw [Z.convex_measure_eq_lem_2754]
  exact core_arithmetic_le_lem_6632 Z _ hz hzi

theorem convex_measure_le_lem_4272 (Z : CoreArithmeticNs2216 B ι R) (y : M.F) {z : M.F} (hz : (Set.range z.step).Finite)
    (hzi : ∀ a : ℝ, z.step a = z.step ((⌈a⌉ : ℤ) : ℝ)) :
    B.norm_iff_lem.b y (B.norm_iff_lem.nu_2 z) ≤ tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (Z.primeDef_126 z).matrix_linear_eq_lem_3254 := by
  have core_arithmetic_le_lem_1142 : B.norm_iff_lem.convex_measure_eq_lem_7024 (B.norm_iff_lem.nu_2 z) = 0 := (B.norm_iff_lem.abs_eq_zero_lem_218 z z).2.1
  have hm : mass_2 (M.Sub Unit) = 1 := B.convex_measure_eq_lem_1214
  have h_le_hyp_10594 : mass_2 (R.Sub Unit) = 1 := Z.val_fld_6486
  have hf : Continuous fun y : M.F => B.norm_iff_lem.b y (B.norm_iff_lem.nu_2 z) := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (dist (B.norm_iff_lem.nu_2 z) Chain2.o))
      fun y y' => ?_).continuous
    have h4 := (B.norm_iff_lem.abs_eq_zero_lem_218 y y').2.2.2.2 _ Chain2.o core_arithmetic_le_lem_1142 B.norm_iff_lem.convex_measure_eq_zero_lem_570
    rw [B.norm_iff_lem.convex_measure_eq_zero_lem_268, B.norm_iff_lem.convex_measure_eq_zero_lem_268, sub_zero, sub_zero] at h4
    rw [Real.dist_eq, Real.coe_toNNReal _ dist_nonneg, mul_comm]
    exact h4.trans (mul_le_mul_of_nonneg_right (FilteredRingGrading.abs_le_lem_1176 hm y y') dist_nonneg)
  have hg : Continuous fun y : M.F => tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (Z.primeDef_126 z).matrix_linear_eq_lem_3254 := by
    have hc : Continuous fun y : M.F => (Z.primeDef_126 y).matrix_linear_eq_lem_3254 :=
      (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
        rw [NNReal.coe_one, one_mul]
        exact (FilteredRingGrading.abs_le_lem_1176 h_le_hyp_10594 _ _).trans (Z.core_arithmetic_le_of_prime_lem_46 y y')).continuous
    unfold CoreArithmeticNs3666.tensorLiouvilleDef_126 CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem
    fun_prop
  have polynomial_rings_eq_lem_148 : IsClosed {y : M.F | B.norm_iff_lem.b y (B.norm_iff_lem.nu_2 z) ≤ tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (Z.primeDef_126 z).matrix_linear_eq_lem_3254} :=
    isClosed_le hf hg
  have hsub : {y : M.F | (Set.range y.step).Finite} ⊆
      {y : M.F | B.norm_iff_lem.b y (B.norm_iff_lem.nu_2 z) ≤ tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (Z.primeDef_126 z).matrix_linear_eq_lem_3254} := by
    intro y hy
    have e : tensorLiouvilleDef_126 (Z.primeDef_126 y).matrix_linear_eq_lem_3254 (Z.primeDef_126 z).matrix_linear_eq_lem_3254 = tensorLiouvilleDef_126 (Z.primeDef_126 y) (Z.primeDef_126 z).matrix_linear_eq_lem_3254 := by
      rw [FilteredRingGrading.convex_measure_eq_lem_3122 h_le_hyp_10594]
      have := FilteredRingGrading.convex_measure_eq_lem_5708 (Z.primeDef_126 y) (Z.primeDef_126 z) (-(Z.primeDef_126 z).integrable_integral_eq_of_tendsto_lem)
      change _ = tensorLiouvilleDef_126 (Z.primeDef_126 y) ((Z.primeDef_126 z).convex_measure_eq_lem_126 (-(Z.primeDef_126 z).integrable_integral_eq_of_tendsto_lem))
      rw [this]; ring
    simp only [Set.mem_ofPred_eq, e]
    exact convex_measure_le_lem_2774 Z hy hz hzi
  have hd : closure {y : M.F | (Set.range y.step).Finite} = Set.univ := FilteredRingGrading.abs_eq_lem_816.closure_eq
  exact polynomial_rings_eq_lem_148.closure_subset_iff.2 hsub (hd ▸ Set.mem_univ y)

end AnalyticZeroFree.Field.TensorLiouvilleNs6
