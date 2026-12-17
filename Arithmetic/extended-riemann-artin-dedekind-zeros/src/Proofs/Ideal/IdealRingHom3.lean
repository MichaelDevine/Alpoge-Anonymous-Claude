module
public import Proofs.Matrix.MatrixIdealRingHomDefs
public import Proofs.Measure.MeasureIntegralPoly7
public import Proofs.Measure.MeasurePolyMatrix14

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

def auxDef_9907 (𝔟 : AuxNs4727 M) : AuxStruct302 R := fun e => Z.red (𝔟.b e)

end aux_sym_5890

end aux_sym_9833.Field
