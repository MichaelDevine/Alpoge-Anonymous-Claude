module
public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmetic62Part2
public import Proofs.MatrixLinear.MatrixLinearNs2418AbsLe2128
public import Proofs.ConvexMeasure.ConvexMeasureNs1232MatrixLinearLe
public import Proofs.MatrixLinear.MatrixLinearNs2066MatrixLinearEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1608PolynomialRingsEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1168ConvexMeasureEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

variable {p m : ℕ} [Fact p.Prime] {Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {κ : ℝ} (X : MatrixLinearNs850 m Ω κ)

theorem convex_measure_eq_lem_4570 (k : ℕ →₀ ℤ) (w : IsSubmoduleIffPred42 p m) (j : ℕ) : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p fun _ (_ : Unit) => X.ζ (mvpolyPolyDef_42 w j) := by
  exact MatrixLinearNs2418.convex_measure_eq_lem_4570 X k w j

theorem convex_measure_eq_lem_488 (k : ℕ →₀ ℤ) {ι : Type} [Fintype ι] (w : ι → IsSubmoduleIffPred42 p m) (j : ι → ℕ) (a : ι → ℝ≥0) :
    ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p fun _ (_ : Unit) => core_arithmetic_prop_lem_1546 Finset.univ fun i => a i • X.ζ (mvpolyPolyDef_42 (w i) (j i)) := by
  exact ConvexMeasureNs1232.convex_measure_eq_lem_488 X k w j a

theorem convex_measure_eq_zero_lem_432 (hκ : 0 < κ) {k : ℕ →₀ ℤ} (hk : k ≠ 0) (a : ℝ) : (X.core_arithmetic_le_lem_114 k).up.schemes_curves_eq_lem_2 {a} = 0 := by
  exact MatrixLinearNs2066.convex_measure_eq_zero_lem_432 X hκ hk a

theorem convex_measure_eq_zero_lem_582 (k k' : ℕ →₀ ℤ) : (X.core_arithmetic_le_lem_114 (k + k')).up = (X.core_arithmetic_le_lem_114 k).up ⊞₂ (X.core_arithmetic_le_lem_114 k').up := by
  exact ConvexMeasureNs1608.convex_measure_eq_zero_lem_582 X k k'

theorem supp_eq_lem_8 {k : ℕ →₀ ℤ} (hk : ∀ l, 0 ≤ k l) :
    (X.core_arithmetic_le_lem_114 k).up = core_arithmetic_prop_lem_1546 k.support fun l => ((k l).toNat : ℝ≥0) • X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 l : IsSubmoduleIffPred42 p m)) := by
  exact ConvexMeasureNs1608.supp_eq_lem_8 X hk

theorem convex_measure_eq_lem_4476 {k : ℕ →₀ ℤ} {ι : Type} {y : ℕ → ι → Ω.F} (h : ConvexMeasureCellNs4 (X.core_arithmetic_le_lem_114 k) p y) (t : ι → (AlgClosureLoc6 p)ˣ) :
    CoreArithmeticNs1194 p (fun D i => convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 (-k)).tor p D (t i))⁻¹ • y D i)
      fun D i => convexMeasureDef_274 ((X.core_arithmetic_le_lem_114 k).tor p D (t i)) • y D i := by
  exact ConvexMeasureNs1168.convex_measure_eq_lem_4476 X h t

end ArtinDedekindLSeries.ConvexMeasureNs188
