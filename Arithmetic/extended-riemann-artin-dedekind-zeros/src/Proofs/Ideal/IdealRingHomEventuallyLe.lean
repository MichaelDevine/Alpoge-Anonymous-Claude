module
public import Proofs.Ideal.IdealRingHomPrime
public import Proofs.Measure.MeasureIntegrableIntegral68

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033 Filter

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

theorem sum_le_lem_410 {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) (s : OnePoint (aux_sym_7243 P)) (y : M.F) :
    ∑ v, aux_sym_6129 (D.z v) y ≤ aux_sym_6129 ((Z.auxDef_9229 D.aux_sym_228).aux_sym_347 s) (Z.auxDef_6224 y) := by
  rw [Z.aux_eq_lem_6971]
  exact Z.sum_le_lem_154 D (aux_ne_zero_lem_515 s) y

theorem sum_le_lem_15 {k : ℕ} (D : aux_sym_10033.AuxStruct29 M k) (y : M.F) :
    ∑ v, aux_sym_6129 (D.z v) y ≤ aux_sym_6129 (Z.auxDef_9229 D.aux_sym_228) (AuxNs4528.aux_sym_2745 (primeDef_6 P) (Z.auxDef_6224 y)) := by
  haveI : Infinite (OnePoint (aux_sym_7243 P)) := Infinite.of_injective _ OnePoint.coe_injective
  refine ge_of_tendsto (AuxNs4528.tendsto_nhds_lem_252 (Z.auxDef_9229 D.aux_sym_228) (AuxNs4528.aux_sym_2745 (primeDef_6 P) (Z.auxDef_6224 y)))
    (Eventually.of_forall fun s => ?_)
  rw [AuxNs4528.aux_eq_lem_12057]
  exact Z.sum_le_lem_410 D s y

end aux_sym_5890
end aux_sym_9833.Field
