module

public import Proofs.MatrixLinear.MatrixLinearNs1650PolyPrimeZmodPart2
import Proofs.MatrixLinear.MatrixLinearRightNsRightSubmoduleAbsZmod

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370
variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ) {ι : Type}

namespace MatrixLinearNs850
def convexMeasureDef_860 (D : ℕ) (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : ConvexMeasureLatticeNs (Ω.Sub Unit) :=
  (𝔴.map fun l => X.artinGaloisDef_1432 0 l.1 D l.2).prod
def tensorPower (D : ℕ) (𝔴 : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p)) : Ω.F := X.convexMeasureDef_860 D 𝔴 • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))
abbrev _root_.PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs874 (p m : ℕ) [Fact p.Prime] (ι : Type) :=
  List (IsSubmoduleIffPred42 p m × (ι → AlgClosureLoc6 p))
def _root_.PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs874.at (𝔴 : ConvexMeasureNs874 p m ι) (i : ι) : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p) :=
  𝔴.map fun l => (l.1, l.2 i)
def convexMeasureDef_320 (𝔴 : ConvexMeasureNs874 p m ι) (D : ℕ) (i : ι) : ConvexMeasureLatticeNs (Ω.Sub Unit) := X.convexMeasureDef_860 D (𝔴.at i)
def IsPolynomialRingsExistsPred10 (𝔴 : ConvexMeasureNs874 p m ι) (D : ℕ) (i : ι) : Ω.F := X.tensorPower D (𝔴.at i)
theorem convex_measure_eq_lem_5886 (𝔴 h_step_hyp_61892 : ConvexMeasureNs874 p m ι) (D : ℕ) (i : ι) :
    X.convexMeasureDef_320 (𝔴 ++ h_step_hyp_61892) D i = X.convexMeasureDef_320 𝔴 D i * X.convexMeasureDef_320 h_step_hyp_61892 D i := by
  simp [convexMeasureDef_320, convexMeasureDef_860, ConvexMeasureNs874.at]
theorem convex_measure_eq_lem_4454 (𝔴 h_step_hyp_61892 : ConvexMeasureNs874 p m ι) (D : ℕ) (i : ι) :
    X.IsPolynomialRingsExistsPred10 (𝔴 ++ h_step_hyp_61892) D i = X.convexMeasureDef_320 𝔴 D i • X.IsPolynomialRingsExistsPred10 h_step_hyp_61892 D i := by
  simp [IsPolynomialRingsExistsPred10, tensorPower, convexMeasureDef_320, convexMeasureDef_860, ConvexMeasureNs874.at, mul_smul]
theorem prime_eq_lem_174 (D : ℕ) (i : ι) : X.IsPolynomialRingsExistsPred10 ([] : ConvexMeasureNs874 p m ι) D i = X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0)) := by
  simp [IsPolynomialRingsExistsPred10, tensorPower, convexMeasureDef_860, ConvexMeasureNs874.at]

def _root_.PlacedTensorLiouville.MatrixLinearNs1650.IsPrimeNeZeroPred22 (p m : ℕ) [Fact p.Prime] (𝔞 : List (ℕ × (ι → AlgClosureLoc6 p))) : ConvexMeasureNs874 p m ι :=
  𝔞.map fun l => (convexMeasureDef_40 l.1, l.2)
section
variable {𝔞 h_step_hyp_23402 : List (ℕ × (ι → AlgClosureLoc6 p))} (nd : (𝔞.map Prod.fst).Nodup)
  (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0)
include nd h0
open Classical in
theorem convex_measure_eq_zero_lem_326 : CoreArithmeticNs1194 p (X.IsPolynomialRingsExistsPred10 (IsPrimeNeZeroPred22 p m 𝔞)) fun D i =>
    convexMeasureDef_274 (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.matrixLinearDef_216 l.1).tor p D (Units.mk0 _ h)).prod •
      X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0 + (𝔞.map fun l => if l.2 i = 0 then 0 else convexMeasureDef_40 l.1).sum)) := by
  change CoreArithmeticNs1194 p _ (MatrixLinearRightNs.rhs X 𝔞)
  induction 𝔞 with
  | nil =>
    refine CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_
    simp [IsPolynomialRingsExistsPred10, tensorPower, convexMeasureDef_860, IsPrimeNeZeroPred22, ConvexMeasureNs874.at, MatrixLinearRightNs.rhs, MatrixLinearRightNs.IsMatrixMatrixExistsPred12, MatrixLinearRightNs.suppCoeffDef]
  | cons l 𝔞 ih =>
    obtain ⟨n1, polynomial_rings_not_lem_24⟩ := List.nodup_cons.1 nd
    refine (CoreArithmeticNs1194.core_arithmetic_eq_lem_216 fun D i => ?_).trans
      (((ih polynomial_rings_not_lem_24 fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')).smul _).trans
        (MatrixLinearRightNs.matrix_linear_eq_lem_1242 X h0 fun l' hl' e => n1 (e ▸ List.mem_map_of_mem hl')))
    simp [IsPolynomialRingsExistsPred10, tensorPower, convexMeasureDef_860, IsPrimeNeZeroPred22, ConvexMeasureNs874.at, mul_smul]
theorem convex_measure_eq_lem_754 (h : 𝔞.Perm h_step_hyp_23402) : CoreArithmeticNs1194 p (X.IsPolynomialRingsExistsPred10 (IsPrimeNeZeroPred22 p m 𝔞)) (X.IsPolynomialRingsExistsPred10 (IsPrimeNeZeroPred22 p m h_step_hyp_23402)) :=
  (X.convex_measure_eq_zero_lem_326 nd h0).trans (.trans (.core_arithmetic_eq_lem_216 fun D i => MatrixLinearRightNs.matrix_linear_eq_lem_2956 X h D i)
    (X.convex_measure_eq_zero_lem_326 ((h.map Prod.fst).nodup_iff.1 nd) fun l hl => h0 l (h.mem_iff.2 hl)).symm)
theorem convex_measure_eq_lem_6592 : ConvexMeasureCellNs4 (X.matrixLinearDef_216 0) p (X.IsPolynomialRingsExistsPred10 (IsPrimeNeZeroPred22 p m 𝔞)) :=
  (MatrixLinearRightNs.matrix_linear_eq_lem_6914 X h0).convex_measure_eq_lem_564 (X.convex_measure_eq_zero_lem_326 nd h0).symm
end
end MatrixLinearNs850

end PlacedTensorLiouville.MatrixLinearNs1650
