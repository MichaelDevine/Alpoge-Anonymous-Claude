import Proofs.MvPolynomial.MvpolyRingHomAlgHomDefs2
import Proofs.MvPolynomial.MvpolyMatrixCard
import Proofs.Computability.PrimeComputableFinset
import Proofs.Scheme.SchemeNumberFieldRingHom2

set_option linter.unusedSectionVars false
open Module Matrix AuxNs2092.K aux_sym_1701 AuxNs1944
noncomputable section
namespace aux_sym_4240.K

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

abbrev AuxStruct247 (L : AuxStruct297) (n : Type) := AuxNs181 L →* AddMonoid.End (aux_sym_9092 n ⧸ AuxStruct291 n)

def AuxNs165 {L : AuxStruct297} (E : ℚ → aux_sym_4014) (θ : aux_sym_9092 n → aux_sym_4014) (Φ : AuxStruct247 L n) : Prop :=
  ∀ τ (a a' : aux_sym_9092 n), Φ τ a = a' → ∃ c : aux_sym_4014, c ≠ 0 ∧ (fun b => τ.1 (aux_sym_10744 4 E θ a b)) = c • aux_sym_10744 4 E θ a'

end aux_sym_4240.K

end
