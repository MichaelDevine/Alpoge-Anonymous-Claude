import Proofs.General.AuxModule55
import Proofs.Matrix.MatrixLinearMapRingHom
import Proofs.Matrix.MatrixLinearMap

namespace aux_sym_9917

open AuxNs1944 aux_sym_2950 aux_sym_1701 AuxNs2092.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]

def aux_sym_9993 (Ω : Matrix n n ℂ) (φ : aux_sym_9092 n → aux_sym_9092 n) : Prop :=
  ∃ N : Matrix n n ℂ, ∀ a, aux_sym_5201 Ω (aux_sym_152 (φ a)) = N *ᵥ aux_sym_5201 Ω (aux_sym_152 a)

end aux_sym_9917
