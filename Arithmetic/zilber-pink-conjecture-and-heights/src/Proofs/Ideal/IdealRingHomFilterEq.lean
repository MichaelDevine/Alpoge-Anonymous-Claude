module
public import Proofs.Integration.IntegralIdealRingHom
public import Proofs.Measure.MeasureIntegrableIntegralLe69
public import Proofs.Measure.MeasureTendstoEventuallyLe9
public import Proofs.Matrix.MatrixEnnrealEqZero2

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_10020 aux_sym_10033

namespace aux_sym_5890
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : aux_sym_3844.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : AuxNs281 𝔽 O M P 𝔓} {ι : O →+* aux_sym_7243 P} {R : aux_sym_3844.{0} (aux_sym_7243 P)}
  (Z : aux_sym_5890 B ι R)

theorem aux_eq_lem_7280 (c : AuxStruct209 M) {p : aux_sym_7243 P × aux_sym_7243 P} (hp : p ≠ 0) {p' : 𝔽 × 𝔽} (hp' : p' ≠ 0) :
    (Z.aux_sym_6016 c p).aux_decl_3 = (c.aux_sym_347 p').aux_decl_3 := by
  refine aux_sym_6440.eq_of_tendsto_nhds_lem_11 (l := (⊤ : Filter Unit)) tendsto_const_nhds tendsto_const_nhds fun _ a => ?_
  show val (((Z.auxDef_5548 c).aux_lem_22575 p).aux_sym_4638.step a) = val ((c.aux_lem_22575 p').aux_sym_4638.step a)
  rw [AuxNs639.aux_sym_1662, AuxNs639.aux_sym_1662, aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_eq_lem_4150, AuxNs4727.aux_sym_5305 _ hp, AuxNs4727.aux_sym_5305 _ hp']
  exact (Z.aux_le_lem_5633 (c.deg a)).2.1

end aux_sym_5890

end aux_sym_9833.Field
