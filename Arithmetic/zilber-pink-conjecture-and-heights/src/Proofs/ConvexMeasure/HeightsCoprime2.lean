module

public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart8
public import Proofs.ConvexMeasure.HeightsConvexMeasureExistsPart6
public import Proofs.ConvexMeasure.HeightsConvexMeasureLePart18
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1540
public import Proofs.ConvexMeasure.HeightsSumMem720Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart11
public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart5
public import Proofs.ConvexMeasure.HeightsConvexMeasureLogPart2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs564Part2
public import Proofs.ConvexMeasure.HeightsCoreArithmeticNs226
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTensorLiouville154Part2
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart26

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights

def ConvexMeasureNs30.coprimeDef_2 {R : ConvexMeasureNs2052} (S : ConvexMeasureNs30 R) (hn : 0 < R.n) {a b c : ℕ → ℕ}
    (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i)) (hc : R.ConvexMeasureNs88 (IsAbelianHeightsLePred24 c)) :
    ConvexMeasureNs908 R a b c :=
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  { toConvexMeasureNs1562 := S.matrixLinearDef_14
    convex_measure_le_of_log_lem_6 := S.convex_measure_le_of_log_lem_6 hn
    good := S.IsMatrixLinearPropPred hn
    prop_fld_814 := S.matrixLinearDef_1370
    S := S.CoreArithmeticNs3092
    convex_measure_le_lem_1004 := S.convex_measure_le_lem_3608
    convexMeasureDef_136 := S.convexMeasureDef_136
    logDef_82 := S.logDef_82 a c
    witt_subspace_eq_lem_526 := S.witt_subspace_eq_lem_526
    witt_subspace_eq_zero_lem_106 := S.witt_subspace_eq_zero_lem_106
    witt_subspace_eq_of_log_lem := S.witt_subspace_eq_of_log_lem hac hc
    witt_subspace_le_lem_216 := S.witt_subspace_le_lem_216
    UniformBounds := S.coprime_eventually_lem h hc
    κ₁ := S.κ₁
    log_eventually_lem_18 := S.log_eventually_lem_18 hn }

end PlacedTensorLiouville.Heights
