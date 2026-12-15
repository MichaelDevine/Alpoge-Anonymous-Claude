module
public import Proofs.CoreArithmetic.FieldToF
import Proofs.ConvexMeasure.PlacedTensorLiouvilleShiftConvexMeasureLePart2
import Proofs.ConvexMeasure.ConvexMeasureNs186ConvexMeasureLePart3

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace AnalyticZeroFree.Field.CoreArithmeticNs2216
open PlacedTensorLiouville CoreArithmeticNs3666
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

@[simp] theorem convex_measure_eq_lem_2754 (y : M.F) (a : ℝ) : (Z.primeDef_126 y).step a = Z.red (y.step a) :=
  FilteredRingGrading.convex_measure_eq_lem_466 _ _ _ y a

theorem convex_measure_eq_lem_1674 (y : M.F) : (Z.primeDef_126 y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem ∧ norm_integral_eq_of_measurable_lem (Z.primeDef_126 y) = norm_integral_eq_of_measurable_lem y := by
  have hn : norm_integral_eq_of_measurable_lem (Z.primeDef_126 y) = norm_integral_eq_of_measurable_lem y :=
    (FilteredRingGrading.convex_measure_le_lem_168 (Z.red (κ := Unit)) (fun S => Z.convex_measure_eq_lem_6836 S) Z.witt_subspace_eq_lem_2762 y y).2
  refine ⟨?_, hn⟩
  have hip : tensorLiouvilleDef_126 (Z.primeDef_126 y) (Z.primeDef_126 y) ≤ tensorLiouvilleDef_126 y y := by
    unfold tensorLiouvilleDef_126
    rw [dist_self, dist_self, hn]
  have hl : FilteredRingGrading.complex_analytic_eq_lem_698 (Z.primeDef_126 y) (Z.primeDef_126 y) = FilteredRingGrading.complex_analytic_eq_lem_698 y y :=
    FilteredRingGrading.ConvexMeasureNs186.convex_measure_eq_lem_1730 (Z.red (κ := Unit)) (fun S => Z.convex_measure_eq_lem_6836 S) Z.witt_subspace_eq_lem_2762 hip
  simp only [FilteredRingGrading.integrable_integral_eq_of_tendsto_lem, FilteredRingGrading.schemes_curves_eq_lem_2, hl]

theorem convex_measure_le_lem_922 (x y : M.F) : tensorLiouvilleDef_126 x y ≤ tensorLiouvilleDef_126 (Z.primeDef_126 x) (Z.primeDef_126 y) :=
  (FilteredRingGrading.convex_measure_le_lem_168 (Z.red (κ := Unit)) (fun S => Z.convex_measure_eq_lem_6836 S) Z.witt_subspace_eq_lem_2762 x y).1

theorem core_arithmetic_le_of_prime_lem_46 (y y' : M.F) : dist (Z.primeDef_126 y) (Z.primeDef_126 y') ≤ dist y y' := by
  have h := (FilteredRingGrading.convex_measure_eq_lem_5148 (Z.red (κ := Unit)) (fun S => Z.convex_measure_eq_lem_6836 S) Z.witt_subspace_eq_lem_2762).dist_le_mul y y'
  rw [NNReal.coe_one, one_mul] at h
  exact h

end AnalyticZeroFree.Field.CoreArithmeticNs2216
