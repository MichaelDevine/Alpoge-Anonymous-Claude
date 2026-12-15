import Proofs.ConvexMeasure.ConvexMeasureIndexNsIndexConvexMeasureIffPart2
import Proofs.ConvexMeasure.ConvexMeasureIndexNsIndexConvexMeasureEqPart2
import Proofs.ConvexMeasure.HeightsMeasurableEq70Part2

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E
open PlacedTensorLiouville PlacedTensorLiouville.Heights

abbrev convexMeasureDef_52 := towerBound → ℤ
variable {σ τ : Type} [Fintype σ] [Fintype τ]

def schemes_curves_eq_lem_2 (Z : σ → convexMeasureDef_52) : Measure (σ → ℤ) := CoreArithmeticInjNs2.map fun ω α => Z α ω
def ConvexMeasureNs2086 (Z : σ → convexMeasureDef_52) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ absMeasurableDef (schemes_curves_eq_lem_2 Z) (Measure.pi fun α => expDef_50 (z α)) ≤ π
def Sized2 (X : convexMeasureDef_52) (x π : ℝ) : Prop := Loc X ∧ absMeasurableDef (CoreArithmeticInjNs2.map X) (expDef_50 x) ≤ π
def MatrixLinearNs2764 (Z Z' : σ → convexMeasureDef_52) (π : ℝ) : Prop := card_abs_prod_le_lem (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π
def TensorRestricts (Z : σ → convexMeasureDef_52) (Q : σ → ℕ) (π : ℝ) : Prop :=
  absMeasurableDef (CoreArithmeticInjNs2.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => IsConvexMeasureLePred120 (Q α : ℤ)) ≤ π
def convexMeasureDef_90 (g : SchemesCurvesNs400) (Z : σ → convexMeasureDef_52) : σ → convexMeasureDef_52 := fun α => convex_measure_eq_lem_1760 g (Z α)
def convexMeasureDef_476 [DecidableEq σ] (Z : σ → convexMeasureDef_52) (α γ : σ) (β χ : ℤ) : σ → convexMeasureDef_52 :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω
def CoreArithmeticNs822 (V : τ → convexMeasureDef_52) (w : τ → ℝ) (I' : Finset CombinatoricsGraphNs16) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set CombinatoricsGraphNs16)) ∧ schemes_curves_eq_lem_2 V = Measure.pi fun β => expDef_50 (w β)
def expZmodDef (x y : ℝ) (u : ℕ) : ℝ := 2 * (Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 / Real.exp x
def IsZmodZmodExistsPred4 [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → convexMeasureDef_52) (E : σ → towerBound → ZMod q) (p : ℝ) : Prop :=
  MatrixLinearNs1134 (fun ω α => E α ω) ∧ card_abs_prod_le_lem (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p

end Arithmetic2.E
