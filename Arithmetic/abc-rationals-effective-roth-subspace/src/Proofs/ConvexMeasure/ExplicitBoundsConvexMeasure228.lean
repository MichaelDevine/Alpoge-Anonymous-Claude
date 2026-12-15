import Proofs.ConvexMeasure.ConvexMeasureIndexNsIndexConvexMeasureIff
import Proofs.ConvexMeasure.ConvexMeasureIndexNsIndexConvexMeasureEq
import Proofs.ConvexMeasure.HeightsMeasurableEq70
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds
open PlacedTensorLiouville PlacedTensorLiouville.Heights

abbrev convexMeasureDef_228 := towerBound → ℤ

variable {σ τ : Type} [Fintype σ] [Fintype τ]

def convexMeasureDef_236 (Z : σ → convexMeasureDef_228) : Measure (σ → ℤ) := CoreArithmeticInjNs2.map fun ω α => Z α ω

def IsConvexMeasureLePred44 (Z : σ → convexMeasureDef_228) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ absMeasurableDef (convexMeasureDef_236 Z) (Measure.pi fun α => expDef_50 (z α)) ≤ π

def NormAbsStruct (X : convexMeasureDef_228) (x π : ℝ) : Prop := Loc X ∧ absMeasurableDef (CoreArithmeticInjNs2.map X) (expDef_50 x) ≤ π

def IsConvexMeasureExistsPred96 (Z Z' : σ → convexMeasureDef_228) (π : ℝ) : Prop :=
  card_abs_prod_le_lem (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π

def IsConvexMeasureLePred36 (Z : σ → convexMeasureDef_228) (Q : σ → ℕ) (π : ℝ) : Prop :=
  absMeasurableDef (CoreArithmeticInjNs2.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => IsConvexMeasureLePred120 (Q α : ℤ)) ≤ π

def convexMeasureDef_894 (g : SchemesCurvesNs400) (Z : σ → convexMeasureDef_228) : σ → convexMeasureDef_228 := fun α => convex_measure_eq_lem_1760 g (Z α)

def convexMeasureDef_582 [DecidableEq σ] (Z : σ → convexMeasureDef_228) (α γ : σ) (β χ : ℤ) : σ → convexMeasureDef_228 :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω

def IsZmodEqPred36 (V : τ → convexMeasureDef_228) (w : τ → ℝ) (I' : Finset CombinatoricsGraphNs16) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set CombinatoricsGraphNs16)) ∧ convexMeasureDef_236 V = Measure.pi fun β => expDef_50 (w β)

def ConvexMeasureNs634 [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → convexMeasureDef_228) (E : σ → towerBound → ZMod q) (p : ℝ) :
    Prop :=
  MatrixLinearNs1134 (fun ω α => E α ω) ∧ card_abs_prod_le_lem (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p

end ExplicitBounds
