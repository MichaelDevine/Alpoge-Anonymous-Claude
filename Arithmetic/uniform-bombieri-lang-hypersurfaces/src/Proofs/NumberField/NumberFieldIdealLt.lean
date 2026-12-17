module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix15

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField

theorem lt_of_number_field_lem_3 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) :
    0 < auxDef_3039 (F := ℚ) w := by
  exact Ideal.ramificationIdx_pos w.asIdeal (𝓞 ℚ)

end AuxNs3019.AuxNs273
