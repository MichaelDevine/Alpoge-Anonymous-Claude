module
public import Proofs.Polynomial.PolyMatrixEnnrealDefs
public import Proofs.Matrix.MatrixEnnrealEqZero2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field.AuxNs4887
open aux_sym_4249

variable {T : aux_sym_223} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem eq_of_matrix_lem_835 (t : Matrix κ ι ℤ) {X Y : T.Sub ι} (h : Y ≤ X) :
    T.rel X Y = T.rel (X.map t) (Y.map t) +
      T.rel (X ⊓ (⊥ : T.Sub κ).aux_sym_254 t) (Y ⊓ (⊥ : T.Sub κ).aux_sym_254 t) := by
  rw [T.toAuxStruct318.eq_of_matrix_lem_835 t h]
  congr 1
  refine T.toAuxStruct318.aux_eq_lem_146 ?_
  exact le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
    (le_inf inf_le_left (inf_le_right.trans inf_le_left))

theorem of_matrix_lem_44 [DecidableEq ι] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : s * t = 1) (X Y : T.Sub ι) :
    T.rel (X.map t) (Y.map t) = T.rel X Y :=
  T.toAuxStruct318.of_matrix_lem_44 h X Y

end aux_sym_9833.Field.AuxNs4887
