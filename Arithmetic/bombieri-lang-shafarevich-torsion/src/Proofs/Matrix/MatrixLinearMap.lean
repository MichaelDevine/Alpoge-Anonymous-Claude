import Proofs.MvPolynomial.MvpolyMatrixCard
import Proofs.Scheme.SchemeRingHomSubgroupDefs
import Proofs.Computability.PrimeComputableFinset

namespace aux_sym_2950

open AuxNs1944 Height aux_sym_1701 AuxNs2092.K Matrix CategoryTheory MonObj
section
variable {n : Type} [Fintype n] [DecidableEq n]

def aux_decl_536 {k : Type} [Field k] (E : ℚ → k) (θ : aux_sym_9092 n → k) (g : k → k) (N : ℕ)
    (U : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n) : Prop :=
  (∀ l ∈ AuxStruct291 n, U l ∈ AuxStruct291 n) ∧ ∀ a, N • a ∈ AuxStruct291 n → g (θ a) = θ (U a) ∧
    ∀ b, N • b ∈ AuxStruct291 n → g (E (aux_sym_4960 a b)) = E (aux_sym_4960 (U a) (U b))

end

end aux_sym_2950
