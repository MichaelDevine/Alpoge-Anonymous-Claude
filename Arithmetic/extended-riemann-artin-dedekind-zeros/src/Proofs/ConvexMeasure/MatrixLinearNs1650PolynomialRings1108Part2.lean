module

public import Proofs.MatrixLinear.MatrixLinearNs1650OverPart2
public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasureEqPart3
import Proofs.MatrixLinear.MatrixLinearNs2708Zmod206Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}

namespace MatrixLinearNs850
def polynomialRingsDef_1108 (i a b : ℕ) (s : ZMod (p ^ (m + 1))) (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) : Ω.F :=
  convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D t)⁻¹ • X.ζ (absDef_232 i a b s)
def IsConvexMeasureEqPred18 (i a b : ℕ) : Prop :=
  CoreArithmeticNs1194 p (ι := {q : (AlgClosureLoc6 p)ˣ × (AlgClosureLoc6 p)ˣ // (q.1 : AlgClosureLoc6 p) + q.2 = 1})
    (fun D q => X.a (convexMeasureDef_476 a (convexMeasureDef_40 b)) • X.polynomialRingsDef_1108 i a b (-1) D q.1.1) fun D q => X.polynomialRingsDef_1108 i a b 1 D q.1.2

theorem convex_measure_prop_of_zmod_lem_312 {a b : ℕ} (h : a ≠ b) {s : ZMod (p ^ (m + 1))} (hs : IsUnit s) :
    X.MatrixLinearNs1816 (Finsupp.single a 1) (absDef_232 0 a b s) := by
  have one : X.MatrixLinearNs1816 (Finsupp.single a 1) (absDef_232 0 a b 1) :=
    ⟨1, .of_forall fun D _ => MatrixLinearNs2708.matrix_linear_eq_lem_4850 X h D⟩
  have IsSumEqZeroPred6 := one.map (matrix_linear_eq_lem_4356 hs.unit b _) (.inl (MatrixLinearNs2708.matrix_linear_eq_zero_of_zmod_lem_16 0 1))
  rwa [MatrixLinearNs2708.matrix_linear_eq_of_zmod_lem_162 h, one_mul, IsUnit.unit_spec] at IsSumEqZeroPred6
theorem convex_measure_eq_lem_1514 {a b : ℕ} (h : a ≠ b) : X.IsConvexMeasureEqPred18 0 a b :=
  ⟨6, .of_forall fun D q => MatrixLinearNs2708.matrix_linear_prop_lem_912 X h D q.2⟩
end MatrixLinearNs850

end PlacedTensorLiouville.MatrixLinearNs1650
