module

public import Proofs.Measure.MeasureMatrixFilter17
import Proofs.Matrix.MatrixSubmoduleEnnrealEq10
import Proofs.Matrix.MatrixLogEnnrealNonempty2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
namespace aux_sym_279
variable {A : aux_sym_279} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem AuxNs2679.aux_lem_140 {S : A.M.Sub (ι ⊕ κ)} {a : ι → ℝ} {a' : κ → ℝ} {c : ι → ℕ} {c' : κ → ℕ}
    {X X' y y'} (h' : A.AuxNs2679 κ (flat S) a' c' X' y') (h : A.AuxNs2679 ι (aux_sym_8652 S) a c X y) :
    ∃ X'', X' + A.auxDef_10820 (aux_sym_2340 ι κ) S + X ≤ X'' ∧
      A.AuxNs2679 (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') :=
  AuxNs6649.aux_lem_140 h' S rfl h
theorem AuxNs2679.aux_lem_33068 (S : A.M.Sub ι) (α : ℝ) :
    ∃ X, A.AuxNs2679 ι S (fun _ => α) 0 X (α * aux_sym_3844.aux_sym_6360 S) :=
  AuxNs6649.aux_lem_33068 α _ ι rfl S
theorem AuxNs2679.aux_decl_172 {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    {S' : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ}
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.AuxNs2679 (κ ⊕ μ) (aux_decl_764 (aux_sym_4418 g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.auxDef_10820 g S ≤ X' ∧ y - matrixLogFinsetDef g ≤ y' ∧
      A.AuxNs2679 ((ι ⊕ κ) ⊕ μ) (aux_decl_764 (aux_decl_764 S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' :=
  AuxNs6649.aux_decl_172 hg hab h
end aux_sym_279
end aux_sym_4249
