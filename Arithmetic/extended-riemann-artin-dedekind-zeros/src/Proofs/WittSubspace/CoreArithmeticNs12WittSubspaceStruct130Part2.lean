module

public import Proofs.CoreArithmetic.CoreArithmeticNs12AbsEqPred40Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40)

def WittSubspaceStruct130 : Prop := ∀ (L : Type) [CoreArithmeticExtendNs4 L] (x y : FilteredRingGrading L), MatrixLinearExpansionNs x y 0 → x = y

def MatrixLinearNs2446 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : MatrixLinearNs850 m Ω κ) (x y : Ω.F) (k : ℕ) (c : ℝ),
  k ≤ m + 1 → X.Over {N | MatrixLinearNs2552 1 0 N} x → X.Over {N | MatrixLinearNs2552 1 0 N} y →
  MatrixLinearExpansionNs ((x ⊞₂ X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) k)) ⊞₂ X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))) ((y ⊞₂ X.ζ (mvpolyPolyDef_42 (convexMeasureDef_40 0) k)) ⊞₂ X.ζ (coreArithmeticDef_62 (convexMeasureDef_40 0))) c → MatrixLinearExpansionNs x y c

def IsPrimeEqPred78 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : MatrixLinearNs850 m Ω κ) (𝒩 : Set (CoreArithmeticNs3798 p m)) (x : ℕ → Ω.F) (y : Ω.F),
  (∀ D, X.Over 𝒩 (x D)) → IsPrimeEventuallyPred8 p x y → X.Over 𝒩 y

def IsPrimeExistsPred42 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (w : WittSubspaceAbstractNs p), w 0 = 0 →
  ∃ u : List (IsSubmoduleIffPred42 p m × AlgClosureLoc6 p), (∀ l ∈ u, l.1 0 = 0) ∧ (wittTeichmullerDef_2 u).IsAbsEqPred2 (m + 1) w

def CoreArithmeticNs1758 : Prop := CoreArithmeticNs2248 → IsPrimeExistsPred42 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : MatrixLinearNs850 m Ω κ) (O : WittSubspaceStruct198 X) (w w' : WittSubspaceAbstractNs p),
  w 0 = 0 → w' 0 = 0 → w.IsAbsEqPred2 (m + 1) w' → O.pt w = O.pt w'

def ArtinGaloisNs2108 : Prop := CoreArithmeticNs2248 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : MatrixLinearNs850 m Ω κ) (O : WittSubspaceStruct198 X) (a : IsSubmoduleIffPred42 p m) (j : ℕ),
  a 0 = 0 → IsPrimeIffPred22 a → j ≤ m + 1 → IsAbsEqPred40 O (mvpolyPolyMvpolyDef_18 a) j (X.ζ (mvpolyPolyDef_42 a j))

def MatrixLinearNs542 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : MatrixLinearNs850 m Ω κ) (O : WittSubspaceStruct198 X) (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p) (j : ℕ) (y : Ω.F),
  v 0 = 0 → g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 → matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 → IsAbsEqPred40 O v j y → IsAbsEqPred40 O (wittSubspaceDef_1040 g v) j (X.a g • y)

def IsWittTeichmullerPrimeExistsPred4 : Prop := CoreArithmeticNs2248 → MatrixLinearNs2446 → IsPrimeEqPred78 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : MatrixLinearNs850 m Ω κ) (O : WittSubspaceStruct198 X) (a : ℕ) (t : (AlgClosureLoc6 p)ˣ)
  (v : WittSubspaceAbstractNs p) (j : ℕ) (y : Ω.F), a ≠ 0 → v 0 = 0 → j ≤ m + 1 → IsAbsEqPred40 O v j y →
  ∃ y', IsAbsEqPred40 O (v.update a (WittVector.teichmuller p (t : AlgClosureLoc6 p) * v a)) j y' ∧
    IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • y) y'

def MatrixLinearNs2422 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : MatrixLinearNs850 m Ω κ) (g : MatrixLinearNs806 p m) (i : ℕ) (a : IsSubmoduleIffPred42 p m) (j : ℕ),
  a 0 = 0 → a i = 0 → IsCoreArithmeticEqPred504 g i → X.a g • X.ζ (mvpolyPolyDef_42 a j) = X.ζ (mvpolyPolyDef_42 a j)

def IsPrimeEqPred4 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (g s : MatrixLinearNs806 p m) (i : ℕ), IsCoreArithmeticEqPred504 s i → g.1 (convexMeasureDef_40 0) = convexMeasureDef_40 0 →
  g.1 (convexMeasureDef_40 i) = convexMeasureDef_40 i → matrix_linear_eq_lem_120 g (hyp 1 0) = hyp 1 0 → matrix_linear_eq_lem_120 g (hyp 1 i) = hyp 1 i → s * g = g * s

def MatrixLinearNs276 : Prop := CoreArithmeticNs2248 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (Ω : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)) (κ : ℝ) (X : MatrixLinearNs850 m Ω κ) (s : MatrixLinearNs806 p m) (i a : ℕ) (t : (AlgClosureLoc6 p)ˣ) (y y' : Ω.F),
  IsCoreArithmeticEqPred504 s i → a ≠ 0 → a ≠ i → X.a s • y = y →
  IsPrimeEventuallyPred8 p (fun D => convexMeasureDef_274 ((X.matrixLinearDef_216 a).tor p D (wittSubspaceDef_788 D t)) • y) y' → X.a s • y' = y'

def WittSubspaceNs1132 : Prop := WittSubspaceWittNs8 → WittSubspaceNs544 → ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (F : Finset ℕ)
  (C : Set (WittSubspaceAbstractNs p)),
  (∀ a : IsSubmoduleIffPred42 p m, IsPrimeIffPred22 a → (∀ f ∈ F, a f = 0) → mvpolyPolyMvpolyDef_18 a ∈ C) →
  (∀ v v' : WittSubspaceAbstractNs p, v ∈ C → (∀ f ∈ F, v f = 0) → (∀ f ∈ F, v' f = 0) → v.IsAbsEqPred2 (m + 1) v' → v' ∈ C) →
  (∀ (g : MatrixLinearNs806 p m) (v : WittSubspaceAbstractNs p), v ∈ C → (∀ f ∈ F, v f = 0) →
    (∀ f ∈ F, g.1 (convexMeasureDef_40 f) = convexMeasureDef_40 f ∧ matrix_linear_eq_lem_120 g (hyp 1 f) = hyp 1 f) → wittSubspaceDef_1040 g v ∈ C) →
  (∀ (a : ℕ) (t : (AlgClosureLoc6 p)ˣ) (v : WittSubspaceAbstractNs p), v ∈ C → (∀ f ∈ F, v f = 0) → a ∉ F →
    v.update a (WittVector.teichmuller p (t : AlgClosureLoc6 p) * v a) ∈ C) →
  ∀ v : WittSubspaceAbstractNs p, v.IsWittSubspaceExistsPred4 → (∀ f ∈ F, v f = 0) → v ∈ C

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.CoreArithmeticNs12
