import Proofs.ConvexMeasure.ExplicitBoundsConvexMeasureStruct20
import Proofs.ConvexMeasure.ExplicitBoundsExpAbsStruct12
import Proofs.ConvexMeasure.ExplicitBoundsDisjointStruct4
import Proofs.ConvexMeasure.ExplicitBoundsConvexMeasureStruct84
import Proofs.ConvexMeasure.ExplicitBoundsExpSumStruct2

noncomputable section
namespace ExplicitBounds

def IsCoreArithmeticEqPred3036 : Prop :=
  ConvexMeasureStruct20 ∧ ConvexMeasureStruct8 ∧ ConvexMeasureStruct34 ∧
  ConvexMeasureStruct106 ∧ ConvexMeasureStruct10 ∧ IsExpAbsLePred2 ∧ ExpAbsStruct12 ∧
  DisjointStruct4 ∧ ExpDisjointAbsStruct ∧ ConvexMeasureStruct56 ∧ ConvexMeasureStruct98 ∧
  ConvexMeasureStruct84 ∧ ConvexMeasureStruct32 ∧ IsConvexMeasureExistsPred72 ∧ ExpSumStruct2 ∧ ConvexMeasureStruct76 ∧
  DisjointZmodStruct ∧ ZmodStruct44 ∧ ZmodStruct ∧ SurjZmodStruct ∧ ZmodStruct50 ∧
  ZmodStruct28 ∧ LogZmodStruct2 ∧ ConvexMeasureStruct28 ∧ ConvexMeasureStruct68 ∧ ZmodStruct18 ∧ ZmodStruct20 ∧
  ConvexMeasureStruct62 ∧ MeasurableExpAbsStruct2 ∧ AbsStruct30

theorem core_arithmetic_eq_lem_20226 : IsCoreArithmeticEqPred3036 :=
  ⟨convex_measure_eq_lem_3044, convex_measure_eq_lem_4876, convex_measure_eq_lem_5084,
    convex_measure_eq_lem_7402, convex_measure_eq_lem_3636, convex_measure_eq_lem_1838, convex_measure_le_lem_1776,
    convex_measure_eq_lem_6106, convex_measure_eq_lem_4884, convex_measure_eq_lem_4000,
    convex_measure_eq_lem_1642, convex_measure_eq_lem_1380, convex_measure_eq_lem_3690,
    convex_measure_eq_lem_4868, convex_measure_eq_lem_3054, convex_measure_eq_lem_300,
    convex_measure_eq_lem_4276, convex_measure_eq_lem_6560, zmod_exists_lem_62, convex_measure_eq_lem_1502,
    zmod_eq_lem_732, convex_measure_eq_lem_7310, convex_measure_eq_lem_6292, convex_measure_eq_lem_7264,
    convex_measure_exists_lem_286, convex_measure_eq_lem_4940, zmod_eq_lem_460, convex_measure_eq_lem_2366, convex_measure_eq_lem_6908,
    convex_measure_eq_lem_3284⟩

end ExplicitBounds
