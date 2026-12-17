module
public import Proofs.IntermediateField.IntermediateFieldDerivationSubmodule9

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

def algHomDef_20 (P : aux_sym_360 k F) (g : F) : ℕ → F
  | 0 => g
  | n + 1 => (algHomDef_20 P g n - algebraMap k F (P.ev (algHomDef_20 P g n))) / P.u

def auxDef_6788 (P : aux_sym_360 k F) (g : F) : k :=
  let N : ℕ := (-P.aux_sym_61 g).toNat + 1
  P.ev (algHomDef_20 P (g * P.u ^ N) (N - 1))

variable (k) in
def aux_sym_269 (x : F) (P : aux_sym_360 k F) (h : F) : k := auxDef_6788 P (h * aux_sym_1376 k P.u x)

end AuxNs4718
