import Proofs.General.AuxModule55
import Proofs.Matrix.MatrixComplex10
import Proofs.NumberField.NumberFieldMatrixLinearMap2
import Mathlib

open Module
namespace aux_sym_4240.aux_sym_1383

structure AuxStruct24 {V : Type} [AddCommGroup V] (L : AddSubgroup V) : Prop where
  fg : L.FG
  full : ∀ a, ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ L

end aux_sym_4240.aux_sym_1383
