import Proofs.CoreArithmetic.CoreArithmeticNs42ConvexMeasureNs1988Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs48
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {n : ℕ}

def IsDisjointExistsPred12 (I : Finset CombinatoricsGraphNs16) (g : SchemesCurvesNs400) : Prop := ∃ K : Finset CombinatoricsGraphNs16, Disjoint I K ∧ Renaming g.1 K

def IsCoreArithmeticExistsPred16 (S : ConvexMeasureNs412 d n) (I : Finset CombinatoricsGraphNs16) (y : A.M.F) (e m : ℝ) : Prop :=
  S.ConvexMeasureNs2124 m fun P => ∃ (Γ : Type) (E : towerBound → Γ) (w : (A.res P).M.F), Indep E (MatrixLinearNs370.IsPrimeLePred116 I) ∧
    (∀ h : SchemesCurvesNs400, convex_measure_eq_lem_1760 h E = E → h • w = w) ∧ dist (A.primeDef_126 P y) w ≤ e

def IsMvpolyPolyPropPred200 (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → convexMeasureDef_52) (y : A.M.F)
    (e p m : ℝ) : Prop :=
  S.ConvexMeasureNs2124 m fun P => ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ n), IsZmodZmodExistsPred4 ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : SchemesCurvesNs400, (∀ α, convex_measure_eq_lem_1760 h (E α) = E α) → h • w = w) ∧ dist (A.primeDef_126 P y) w ≤ e

def WittSubspaceNs64 (S : ConvexMeasureNs412 d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset CombinatoricsGraphNs16) (F : σ → convexMeasureDef_52)
    (g : SchemesCurvesNs400) (p m : ℝ) : Prop :=
  S.ConvexMeasureNs2124 m fun P => ∃ E : σ → towerBound → ZMod ((P : ℕ) ^ n), IsZmodZmodExistsPred4 ((P : ℕ) ^ n) F E p ∧
    Indep (fun ω α => convex_measure_eq_lem_1760 g⁻¹ (E α) ω) (MatrixLinearNs370.IsPrimeLePred116 I)

structure WittSubspaceWeightsNs (S : ConvexMeasureNs412 d n) (I : Finset CombinatoricsGraphNs16) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.AbelianHeightsNs112 y → S.AbelianHeightsNs112 z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : SchemesCurvesNs400) (y : A.M.F), IsDisjointExistsPred12 I g → S.AbelianHeightsNs112 y → Φ y - a' * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.AbelianHeightsNs112 y → Φ y ≤ a * norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254

end Arithmetic2.E.CoreArithmeticNs48
