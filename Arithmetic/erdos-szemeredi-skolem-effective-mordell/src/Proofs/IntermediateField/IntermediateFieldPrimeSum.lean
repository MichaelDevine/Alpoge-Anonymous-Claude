module
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEq9

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p]

omit [IsAlgClosed k] [aux_sym_6047 k F] in
open Classical in
def sumDef_230 (x h : F) : Fin p → F :=
  if hu : ∃! c : Fin p → F, h = ∑ i : Fin p, c i ^ p * x ^ (i : ℕ) then hu.exists.choose else 0

omit [IsAlgClosed k] [aux_sym_6047 k F] in
def primeDef_79 (x h : F) : F := sumDef_230 p x h ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩

end AuxNs4718
