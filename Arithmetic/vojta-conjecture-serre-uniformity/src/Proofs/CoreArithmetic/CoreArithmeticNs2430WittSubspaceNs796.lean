import Proofs.CoreArithmetic.CoreArithmeticNs2430Matrix204

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

def WittSubspaceNs796 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) (κ : ℝ),
    MatrixSumZmodStruct8 ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n))
      (w : Matrix Bool A (WittSubspaceNs46 p)) (j : Fin n) (N N' s : WittSubspaceNs46 p), MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w →
      IsUnit (N - N') →
      ξ Z (matrixMatrixDef_24 N w) (wittSubspaceDef_758 j) ⊞₂ ξ Z (matrixMatrixDef_24 N' w) (wittSubspaceDef_758 j) = ξ Z (matrixMatrixDef_24 s w) (matrixDef_204 j)

def CoreArithmeticNs1024 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) (κ : ℝ),
    MatrixSumZmodStruct8 ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n))
      (w : Matrix Bool A (WittSubspaceNs46 p)) (j : Fin n), MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w →
      norm_integral_eq_of_measurable_lem (ξ Z w (wittSubspaceDef_758 j)) ^ 2 = (2 * (j : ℕ) + 1) * κ ∧
      tensorLiouvilleDef_126 (ξ Z w (wittSubspaceDef_758 j)) (ξ Z w (matrixDef_204 j)) = 2 * norm_integral_eq_of_measurable_lem (ξ Z w (wittSubspaceDef_758 j)) ^ 2 - κ ∧
      tensorLiouvilleDef_126 (ξ Z w (matrixDef_204 j)) (ξ Z w (matrixDef_204 j)) + 4 * norm_integral_eq_of_measurable_lem (ξ Z w (wittSubspaceDef_758 j)) ^ 2 -
        4 * tensorLiouvilleDef_126 (ξ Z w (wittSubspaceDef_758 j)) (ξ Z w (matrixDef_204 j)) = 2 * κ

def CoreArithmeticNs610 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (h z V : W.M.F) (c : ℝ≥0) (κ : ℝ),
    (c + 2) * norm_integral_eq_of_measurable_lem z ^ 2 - κ ≤ tensorLiouvilleDef_126 h z → dist h V ≤ c * norm_integral_eq_of_measurable_lem z → tensorLiouvilleDef_126 z V = 2 * norm_integral_eq_of_measurable_lem z ^ 2 - κ →
    tensorLiouvilleDef_126 V V + 4 * norm_integral_eq_of_measurable_lem z ^ 2 - 4 * tensorLiouvilleDef_126 z V = 2 * κ → dist h ((c + 2) • z) ≤ √(2 * κ)

def WittSubspaceNs176 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (n : ℕ) (ζ : SchemesCurvesNs758 W n) (ξ : MatrixZmodStruct10 W n) (κ : ℝ),
    MatrixSumZmodStruct8 ζ ξ κ → IsMatrixInjZmodEqPred ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → towerBound → ZMod (p ^ n))
      (w : Matrix Bool A (WittSubspaceNs46 p)) (j : Fin n) (k : ℕ) (N : Fin k → ℤ) (c : Fin k → ℝ≥0) (s : WittSubspaceNs46 p),
      MatrixLinearNs1134 (fun ω α => Z α ω) → IsFrame w → Function.Injective (fun v => (N v : ZMod p)) →
      (∀ v, IsUnit (s - (N v : WittSubspaceNs46 p))) → (∀ v, c v ≤ 1) →
      (∑ v, (c v : ℝ)) * norm_integral_eq_of_measurable_lem (ξ Z (matrixMatrixDef_24 s w) (wittSubspaceDef_758 j)) ^ 2 - κ ≤
        tensorLiouvilleDef_126 (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) (fun v => c v • ξ Z (matrixMatrixDef_24 (N v : WittSubspaceNs46 p) w) (wittSubspaceDef_758 j))
          (coeffDef_52 s)) (ξ Z (matrixMatrixDef_24 s w) (wittSubspaceDef_758 j))

def IsPrimeInjSumLePred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : MatrixLinearNs370.primeZmodDef_40 p) (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F)
    (s : WittSubspaceNs46 p), Function.Injective (fun v => (N v : ZMod p)) →
    dist (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) u (coeffDef_52 s)) (u 0 ⊞₂ u 1) ≤ ∑ v : Fin k, norm_integral_eq_of_measurable_lem (u v.succ.succ)

def WittSubspaceNs656 : Prop := WittSubspaceNs796 → CoreArithmeticNs1024 → CoreArithmeticNs610 → WittSubspaceNs176 → IsPrimeInjSumLePred → IsWittSubspaceEqPred612

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
