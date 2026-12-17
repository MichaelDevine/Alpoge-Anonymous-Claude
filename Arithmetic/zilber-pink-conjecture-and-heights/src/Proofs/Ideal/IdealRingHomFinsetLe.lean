module
public import Proofs.Ideal.IdealRingHomPrime
public import Proofs.Measure.MeasurableMeasureIntegrableNe2

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

theorem sum_le_of_finset_lem_65 (c : AuxStruct209 M) (V : Finset (OnePoint (aux_sym_7243 P))) (q : ℕ) :
    (Z.auxDef_9229 c).aux_sym_92 + ∑ x ∈ V, Z.aux_sym_83 c x q ≤ c.aux_sym_92 := by
  have h1 := Z.AuxNs2327 c V q
  have h2 := (Z.aux_le_lem_3709 c).2
  linarith

theorem aux_le_lem_3549 (c : AuxStruct209 M) : (Z.auxDef_9229 c).aux_sym_92 ≤ c.aux_sym_92 := by
  simpa using Z.sum_le_of_finset_lem_65 c ∅ 0

end aux_sym_5890
end aux_sym_9833.Field
