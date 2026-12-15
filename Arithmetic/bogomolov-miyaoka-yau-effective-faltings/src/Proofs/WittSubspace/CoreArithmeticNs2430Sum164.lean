import Proofs.CoreArithmetic.WittSubspaceNs702WittSubspaceWitt

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ}

def sumDef_164 (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, (mass_2 n κ (fun j => a (top β, j)) - mass_2 n κ fun j => a (bot β, j))

def IsMatrixInjZmodEqPred2 (ξ : MatrixZmodStruct10 W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittSubspaceNs46 p),
    MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    (∀ β, IsConvexMeasureLePred8 (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : WittSubspaceNs46 p))) →
    k * norm_integral_eq_of_measurable_lem (ξ Z w a) ^ 2 - sumDef_164 κ top bot a ≤
      tensorLiouvilleDef_126 (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) (fun v => ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) a) (coeffDef_52 s))
        (ξ Z (matrixMatrixDef_234 top bot s w) a)

structure MatrixZmodStruct2 (ξ : MatrixZmodStruct10 W n) (κ : ℝ) {A σ B : Type} [Fintype A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (top bot : B → σ) {k : ℕ} (N : Fin k → ℤ) (s : WittSubspaceNs46 p)
    (a b : σ × Fin n → ℝ≥0) (c : ConvexMeasureNs2026.ConvexMeasureNs1422 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) W.M) : Prop where
  fin : c.ConvexMeasureNs310
  fib : c.convex_measure_eq_lem_120 (coeffDef_52 s) = ξ Z (matrixMatrixDef_234 top bot s w) b
  generic : ∀ᶠ t in cofinite, c.convex_measure_eq_lem_120 (t : MatrixLinearNs370.AlgClosureLoc6 p) = ξ Z (matrixMatrixDef_234 top bot (WittVector.teichmuller p t) w) b
  deg : ∑ v, tensorLiouvilleDef_126 (ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) a) (ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) b) -
      sumDef_164 κ top bot b ≤ ∑ v, c.convex_measure_le_lem_46 (zmodZmodDef_250 (N v : ZMod p)) (ξ Z (matrixMatrixDef_234 top bot (N v : WittSubspaceNs46 p) w) a) - c.matrix_linear_le_lem_12

def IsMatrixInjZmodEqPred4 (ξ : MatrixZmodStruct10 W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : WittSubspaceNs46 p),
    MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    (∀ β, IsConvexMeasureLePred8 (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : WittSubspaceNs46 p))) → ∃ c, MatrixZmodStruct2 ξ κ Z w top bot N s a a c

def matrixZmodMatrixDef_14 {A σ : Type} [DecidableEq σ] (α γ : σ) (t : WittSubspaceNs46 p) (w : Matrix σ A (WittSubspaceNs46 p)) : Matrix σ A (WittSubspaceNs46 p) :=
  matrixMatrixDef_234 (fun _ : Unit => α) (fun _ => γ) t w

structure MvpolyPolyStruct304 (ξ : MatrixZmodStruct10 W n) (κ : ℝ) {A σ : Type} [Fintype A] [Fintype σ] [DecidableEq σ]
    (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (α γ : σ) (e : σ × Fin n → ℝ≥0) (F : Finset (MatrixLinearNs370.AlgClosureLoc6 p))
    (c : ConvexMeasureNs2026.ConvexMeasureNs1422 (ConvexMeasureNs2026.ConvexMeasureNs412.convexMeasureDef_12 (MatrixLinearNs370.AlgClosureLoc6 p) p) W.M) : Prop where
  fin : c.ConvexMeasureNs310
  dg : c.matrix_linear_le_lem_12 ≤ mass_2 n κ (fun j => e (α, j)) - mass_2 n κ fun j => e (γ, j)
  fib : ∃ B : Finset (MatrixLinearNs370.AlgClosureLoc6 p), Disjoint B F ∧ ∀ t : MatrixLinearNs370.AlgClosureLoc6 p, t ∉ B → ∀ t' : WittSubspaceNs46 p, t'.coeff 0 = t →
    c.convex_measure_eq_lem_120 (t : MatrixLinearNs370.AlgClosureLoc6 p) = ξ Z (matrixZmodMatrixDef_14 α γ t' w) e ∧
      norm_integral_eq_of_measurable_lem (ξ Z w e) ^ 2 ≤ c.convex_measure_le_lem_46 (t : MatrixLinearNs370.AlgClosureLoc6 p) (ξ Z (matrixZmodMatrixDef_14 α γ t' w) e)

def wittSubspaceDef_908 {σ : Type} [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∨ x.1 = γ then a x else 0

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
