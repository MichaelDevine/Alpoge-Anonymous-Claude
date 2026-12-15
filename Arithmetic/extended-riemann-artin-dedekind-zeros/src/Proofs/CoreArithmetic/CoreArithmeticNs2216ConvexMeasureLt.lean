module
public import Proofs.CoreArithmetic.FieldToF
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field.CoreArithmeticNs2216
open PlacedTensorLiouville CoreArithmeticNs3666
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

theorem convex_measure_lt_lem_308 (A : ℝ≥0) (y : M.F) : Z.primeDef_126 (y.convex_measure_le_lem_8 A) = (Z.primeDef_126 y).convex_measure_le_lem_8 A :=
  FilteredRingGrading.convex_measure_eq_lem_3446 _ _ _ A y

theorem convex_measure_eq_lem_6320 (t : ℝ≥0) (y : M.F) : Z.primeDef_126 (t • y) = t • Z.primeDef_126 y :=
  FilteredRingGrading.convex_measure_eq_zero_lem_1044 _ _ _ t y

theorem core_arithmetic_eq_zero_lem_838 (y : M.F) : Z.primeDef_126 y.matrix_linear_eq_lem_3254 = (Z.primeDef_126 y).matrix_linear_eq_lem_3254 := by
  unfold FilteredRingGrading.matrix_linear_eq_lem_3254
  rw [(Z.convex_measure_eq_lem_1674 y).1]
  exact FilteredRingGrading.convex_measure_le_lem_124 dense_univ fun a _ => by simp only [primeDef_126, FilteredRingGrading.convex_measure_eq_lem_466, FilteredRingGrading.convex_measure_eq_zero_lem_412]

end AnalyticZeroFree.Field.CoreArithmeticNs2216
