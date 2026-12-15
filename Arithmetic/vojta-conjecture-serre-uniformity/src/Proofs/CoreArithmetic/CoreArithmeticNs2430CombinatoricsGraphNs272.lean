import Proofs.WittSubspace.CoreArithmeticNs2430Sum164

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

def CombinatoricsGraphNs272 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (ζ : SchemesCurvesNs758 W n),
  MatrixSumZmodStruct8 ζ ξ κ → IsMatrixInjZmodEqPred2 ξ κ → IsMatrixInjZmodEqPred ξ κ

def CombinatoricsGraphNs920 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (ζ : SchemesCurvesNs758 W n),
  MatrixSumZmodStruct8 ζ ξ κ → IsMatrixInjZmodEqPred4 ξ κ → IsMatrixInjZmodEqPred2 ξ κ

def IsMatrixPrimeInjEqPred : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (ζ : SchemesCurvesNs758 W n),
  MatrixSumZmodStruct8 ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittSubspaceNs46 p)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) (c₁ c₂ : ConvexMeasureNs2026.ConvexMeasureNs1422 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) W.M),
    MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    MatrixZmodStruct2 ξ κ Z w top bot N s a b₁ c₁ → MatrixZmodStruct2 ξ κ Z w top bot N s a b₂ c₂ →
    MatrixZmodStruct2 ξ κ Z w top bot N s a (b₁ + b₂) (c₁ ⊞₂ c₂)

def WittSubspaceNs594 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (ζ : SchemesCurvesNs758 W n),
  MatrixSumZmodStruct8 ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittSubspaceNs46 p)
    (a b : σ × Fin n → ℝ≥0), MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    (∀ β j, b (top β, j) = b (bot β, j)) →
    MatrixZmodStruct2 ξ κ Z w top bot N s a b (ConvexMeasureNs2026.ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) (ξ Z w b))

open Classical in
def WittSubspaceNs462 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ξ : MatrixZmodStruct10 W n) (κ : ℝ) (ζ : SchemesCurvesNs758 W n),
  MatrixSumZmodStruct8 ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittSubspaceNs46 p)
    (a : σ × Fin n → ℝ≥0) (β : B) (c : ConvexMeasureNs2026.ConvexMeasureNs1422 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) W.M),
    MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    MvpolyPolyStruct304 ξ κ Z w (top β) (bot β) (wittSubspaceDef_908 (top β) (bot β) a)
      (insert ((s.coeff 0 : MatrixLinearNs370.AlgClosureLoc6 p)) (Finset.univ.image fun v => ((N v : WittSubspaceNs46 p).coeff 0 : MatrixLinearNs370.AlgClosureLoc6 p))) c →
    MatrixZmodStruct2 ξ κ Z w top bot N s a (wittSubspaceDef_908 (top β) (bot β) a) c

def IsMatrixZmodEqZeroPred : Prop := CoreArithmeticNs2248 → WittSubspaceNs702.WittSubspaceWittNs →
  IsPrimePrimeNePred fun {p} _ _ {_} {n} ζ ξ κ => IsMatrixZmodExistsPred6 ξ → MatrixSumZmodStruct8 ζ ξ κ → WittZmodStruct ζ ξ κ →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → towerBound → ZMod (p ^ n))
      (w : Matrix σ A (WittSubspaceNs46 p)) (α γ : σ) (e : σ × Fin n → ℝ≥0) (F : Finset (MatrixLinearNs370.AlgClosureLoc6 p)), α ≠ γ →
      MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → (∀ l j, l ≠ α → l ≠ γ → e (l, j) = 0) →
      IsConvexMeasureLePred8 (fun j => e (α, j)) (fun j => e (γ, j)) → ∃ c, MvpolyPolyStruct304 ξ κ Z w α γ e F c

def IsCoreArithmeticEqPred1114 : Prop := CombinatoricsGraphNs272 → CombinatoricsGraphNs920 → IsMatrixPrimeInjEqPred → WittSubspaceNs594 → WittSubspaceNs462 →
  IsMatrixZmodEqZeroPred → WittSubspaceNs702.WittSubspaceWittNs → IsWittSubspaceEqPred1368

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
