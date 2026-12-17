import Proofs.MvPolynomial.MvpolyMatrixCard
import Proofs.Computability.PrimeComputableFinset
import Proofs.Scheme.SchemeNumberFieldRingHom2

namespace aux_sym_9917

open AuxNs1944 aux_sym_1701 AuxNs2092.K Matrix
open AuxNs372 NumberField
section
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

def matrixComplexDef_58 (Ω : Matrix n n ℂ) (Ω' : Matrix n' n' ℂ) (φ : aux_sym_9092 n → aux_sym_9092 n') : Prop :=
  ∃ N : Matrix n' n ℂ, ∀ a, aux_sym_5201 Ω' (aux_sym_152 (φ a)) = N *ᵥ aux_sym_5201 Ω (aux_sym_152 a)

end

end aux_sym_9917
