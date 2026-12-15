module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureLePart20
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart10
import Proofs.MatrixLinear.ConvexMeasureNs1600MatrixLinearEq
import Proofs.ConvexMeasure.ConvexMeasureNs818ConvexMeasureEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable [IsAlgClosed K]
open ConvexMeasureNs34
structure ConvexMeasureNs860 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] :
    Type 1 where
  S : MatrixLinearNs1402 K (MatrixLinearNs2728 p)
  X : ConvexMeasureNs34 S.src.a
  X' : ConvexMeasureNs34 S.tgt.a
  matrix_linear_le_lem_378 : S.d.CoreArithmeticNs3616 X X'
  B : ConvexMeasureNs1978 X'
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] in
theorem Ext.convex_measure_prop_lem_1110 {S T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)} (E : Ext S T) {X : ConvexMeasureNs34 S.src.a} {X' : ConvexMeasureNs34 S.tgt.a}
    (h : S.d.CoreArithmeticNs3616 X X') : T.d.CoreArithmeticNs3616 (X.convexMeasureDef_358 E.i) (X'.convexMeasureDef_358 E.i') :=
  ⟨by rw [f, f, convex_measure_eq_lem_7578, convex_measure_eq_lem_7578, E.comm]; exact congrArg _ h.1,
   by rw [ConvexMeasureNs34.h, ConvexMeasureNs34.h, convex_measure_eq_lem_6004, convex_measure_eq_lem_6004, E.comm]; exact congrArg _ h.2⟩
namespace ConvexMeasureNs860
variable (σ : ConvexMeasureNs860 K p)
@[reducible] def push {T : MatrixLinearNs1402 K (MatrixLinearNs2728 p)} (E : Ext σ.S T) : ConvexMeasureNs860 K p :=
  ⟨T, σ.X.convexMeasureDef_358 E.i, σ.X'.convexMeasureDef_358 E.i', E.convex_measure_prop_lem_1110 σ.matrix_linear_le_lem_378, σ.B.map σ.S.tgt.one E.i'⟩
@[reducible] def det_sum_exists_lem : ConvexMeasureNs860 K p := ⟨σ.S.tensor_liouville_le_lem_2 (tau_2 p), σ.X.det_sum_exists_lem, σ.X'.det_sum_exists_lem, σ.matrix_linear_le_lem_378.det_sum_exists_lem, σ.B.det_sum_exists_lem σ.S.tgt.one⟩
structure ConvexMeasureNs74 (Y : ConvexMeasureNs34 σ.S.src.a) (γ : ConvexMeasureNs884 (p := p)) : Prop where
  compat : ConvexMeasureNs92 σ.X Y
  matrix_linear_le_lem_378 : σ.S.d.CoreArithmeticNs3616 Y (σ.B.convex_measure_ne_zero_lem_166 γ)
theorem convex_measure_eq_lem_6258 (l : ℝ≥0) : σ.ConvexMeasureNs74 (l • σ.X) (.const l) :=
  ⟨by simpa only [ConvexMeasureNs34.convex_measure_eq_lem_98] using σ.X.matrix_linear_eq_lem_12230.smul 1 l,
    (σ.matrix_linear_le_lem_378.smul l).congr ⟨rfl, rfl⟩ ⟨(σ.B.convex_measure_mem_lem_398 l).1.symm, (σ.B.convex_measure_mem_lem_398 l).2.symm⟩⟩
theorem ConvexMeasureNs74.push {σ : ConvexMeasureNs860 K p} {Y γ} (h : σ.ConvexMeasureNs74 Y γ) {T} (E : Ext σ.S T) : (σ.push E).ConvexMeasureNs74 (Y.convexMeasureDef_358 E.i) γ :=
  ⟨(convex_measure_iff_lem_234 E.i).2 h.compat, by rw [ConvexMeasureNs1978.convex_measure_eq_lem_3480]; exact E.convex_measure_prop_lem_1110 h.matrix_linear_le_lem_378⟩
theorem ConvexMeasureNs74.det_sum_exists_lem {σ : ConvexMeasureNs860 K p} {Y γ} (h : σ.ConvexMeasureNs74 Y γ) : σ.det_sum_exists_lem.ConvexMeasureNs74 Y.det_sum_exists_lem γ :=
  ⟨h.compat.det_sum_exists_lem, by rw [ConvexMeasureNs1978.convex_measure_eq_lem_6312]; exact h.matrix_linear_le_lem_378.det_sum_exists_lem⟩
theorem matrix_linear_lt_lem_12 {Y γ} (h : σ.ConvexMeasureNs74 Y γ) (Φ : TensorLiouvilleUltraNs Y 0) (hK : defect (σ.X.f 2) (σ.X.h 2) Φ.H₀ ≤ 0) :
    Y.S ^ 2 = γ.integralDef_32 σ.B.m :=
  ConvexMeasureNs1600.matrix_linear_lt_lem_12 Φ σ.S.src.one σ.S.tgt.one σ.matrix_linear_le_lem_378 σ.B hK h.matrix_linear_le_lem_378
theorem matrix_linear_le_lem_1084 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p σ.B.m l) (Φ : TensorLiouvilleUltraNs (l • σ.X) 0) :
    let P := σ.B.convex_measure_ne_zero_lem_166 (ConvexMeasureNs884.const l).primePrimeDef_2
    norm_integral_eq_of_measurable_lem (P.f 1) ^ 2 ≤ tensorLiouvilleDef_126 (σ.S.d.convexMeasureDef_370 Φ.H₀) (P.f 1) ∧
      norm_integral_eq_of_measurable_lem (P.f 1) ^ 2 = (p + 1) ^ 2 * norm_integral_eq_of_measurable_lem ((l • σ.X).f 0) ^ 2 / 4 + (l • σ.X).S ^ 2 / 2 - (p + 1) * Φ.g := by
  refine ConvexMeasureNs1600.matrix_linear_le_lem_1084 Φ σ.S.src.one σ.S.tgt.one σ.matrix_linear_le_lem_378 σ.B ?_ hl (σ.convex_measure_eq_lem_6258 l).matrix_linear_le_lem_378
  have h := Φ.abs_le_lem_984 2 le_rfl
  rw [defect, f, ConvexMeasureNs34.h, convex_measure_eq_lem_4114, convex_measure_eq_lem_880, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, ← mul_add, ← mul_neg] at h
  exact nonpos_of_mul_nonpos_right h hl.1
theorem convex_measure_prop_lem_290 {l : ℝ≥0} (hl : IsPrimeAbsZmodEqZeroPred p σ.B.m l) (Φ : TensorLiouvilleUltraNs (l • σ.X) 0) :
    let γ : ConvexMeasureNs884 (p := p) := .const l
    norm_integral_eq_of_measurable_lem Φ.matrixLinearDef_486 ^ 2 = (l • σ.X).S ^ 2 / 2 ∧
      σ.S.d.convexMeasureDef_370 Φ.H₀ = σ.S.d.convexMeasureDef_370 Φ.b ⊞₂ (σ.B.convex_measure_ne_zero_lem_166 γ.primePrimeDef_2).f 1 ∧
      tensorLiouvilleDef_126 (σ.S.d.convexMeasureDef_370 Φ.H₀) (σ.S.d.convexMeasureDef_370 Φ.b) = tensorLiouvilleDef_126 Φ.H₀ Φ.b ∧
      σ.S.d.convexMeasureDef_370 Φ.sig = σ.S.d.convexMeasureDef_370 Φ.matrixLinearDef_486 ⊞₂ σ.B.core_arithmetic_eq_of_matrix_lem_476 γ.primePrimeDef_36 γ.primeDef_106 1 ∧
      ∀ δ i, 1 ≤ i → (σ.B.convex_measure_ne_zero_lem_166 δ).IsMatrixLinearEqPred1266 i (σ.S.d.convexMeasureDef_370 Φ.matrixLinearDef_486) ∧ tensorLiouvilleDef_126 (σ.S.d.convexMeasureDef_370 Φ.matrixLinearDef_486) ((σ.B.convex_measure_ne_zero_lem_166 δ).f i) = 0 := by
  refine ConvexMeasureNs818.convex_measure_prop_lem_290 Φ σ.S.src.one σ.S.tgt.one σ.matrix_linear_le_lem_378 (fun i hi => ?_) (σ.convex_measure_eq_lem_6258 l).matrix_linear_le_lem_378
    (σ.matrix_linear_le_lem_1084 hl Φ).1 (σ.matrix_linear_le_lem_1084 hl Φ).2
  have h := Φ.abs_le_lem_984 i hi
  rw [defect, f, ConvexMeasureNs34.h, convex_measure_eq_lem_4114, convex_measure_eq_lem_880, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, ← mul_add, ← mul_neg] at h
  exact nonpos_of_mul_nonpos_right h hl.1
end ConvexMeasureNs860

end PlacedTensorLiouville.MatrixLinearNs370
