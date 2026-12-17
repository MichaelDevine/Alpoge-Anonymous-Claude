module
public import Proofs.Matrix.MatrixIdealRingHomDefs

@[expose] public section

noncomputable section
open scoped ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

def auxDef_653 {O : Type} [CommRing O] (u : O) : Matrix (Fin 2) (Fin 2) O := !![1, -u; 0, 1]

namespace AuxNs281
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : AuxNs281 𝔽 O M P 𝔓)

def iInfDef_5 (𝔟 : AuxNs4727 M) (s : O) (E : ℝ) : ℝ :=
  ⨅ e : ℕ, (B.T.rel (B.aux_sym_2528 (𝔟.aux_sym_347 (algebraMap O 𝔽 s, 1)))
    (B.aux_decl_385 (aux_sym_8762 (s, 1) e) (B.aux_sym_2528 (𝔟.b e)) ⊔ B.T.aux_sym_9569 E (B.aux_sym_2528 (𝔟.aux_sym_347 (algebraMap O 𝔽 s, 1))))).toReal

end AuxNs281
end aux_sym_9833.Field
