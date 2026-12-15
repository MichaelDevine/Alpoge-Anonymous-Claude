module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMatrixAbsEqPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearEqPart7
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleMatrixLinearExistsPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace MatrixLinearNs110
variable {A : MatrixLinearNs110} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem ConvexMeasureNs846.core_arithmetic_exists_lem_4 {S : A.M.Sub (ι ⊕ κ)} {a : ι → ℝ} {a' : κ → ℝ} {c : ι → ℕ} {c' : κ → ℕ}
    {X X' y y'} (h' : A.ConvexMeasureNs846 κ (flat S) a' c' X' y') (h : A.ConvexMeasureNs846 ι (core_arithmetic_eq_lem_20108 S) a c X y) :
    ∃ X'', X' + A.logPrimeSumDef_10 (matrixDef_212 ι κ) S + X ≤ X'' ∧
      A.ConvexMeasureNs846 (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') :=
  MatrixLinearNs2830.core_arithmetic_exists_lem_4 h' S rfl h
theorem ConvexMeasureNs846.matrix_log_inj_exists_lem (S : A.M.Sub ι) (α : ℝ) :
    ∃ X, A.ConvexMeasureNs846 ι S (fun _ => α) 0 X (α * ConvexMeasureNs826.matrixLinearDef_900 S) :=
  MatrixLinearNs2830.matrix_log_inj_exists_lem α _ ι rfl S
theorem ConvexMeasureNs846.core_arithmetic_prop_of_matrix_log_lem {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    {S' : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ}
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.ConvexMeasureNs846 (κ ⊕ μ) (matrix_linear_prop_lem_1388 (IsAbsExistsPred156 g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.logPrimeSumDef_10 g S ≤ X' ∧ y - matrixLogPrimeDef g ≤ y' ∧
      A.ConvexMeasureNs846 ((ι ⊕ κ) ⊕ μ) (matrix_linear_prop_lem_1388 (matrix_linear_prop_lem_1388 S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' :=
  MatrixLinearNs2830.core_arithmetic_prop_of_matrix_log_lem hg hab h
end MatrixLinearNs110
end PlacedTensorLiouville
