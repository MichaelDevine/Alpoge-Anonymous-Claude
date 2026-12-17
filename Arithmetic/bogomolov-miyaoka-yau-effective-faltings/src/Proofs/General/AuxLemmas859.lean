import Proofs.General.AuxDefs43
import Proofs.LaurentSeries.LaurentSubmoduleAlgHom2
import Proofs.LaurentSeries.LaurentSubmoduleRingHom2
import Proofs.LaurentSeries.LaurentMatrixDet2

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204

theorem aux_lem_26417 : auxDef_1971 := by
  intro aux_sym_7773 R _ g C hC
  refine ⟨LaurentSubmoduleNs5.aux_sym_8543 hC, fun j hj => LaurentSubmoduleNs5.aux_lem_29748 hC hj,
    fun C' hC' hg hr => LaurentSubmoduleNs5.aux_eq_lem_3033 hC hC' hg hr, LaurentSubmoduleNs5.aux_eq_lem_13697 hC,
    fun μ => ?_, fun R' _ ρ => ⟨BaseChange.of_ring_hom_lem_37 ρ hC, BaseChange.of_ring_hom_lem_74 ρ C, BaseChange.of_ring_hom_lem_84 ρ,
      fun y hy => BaseChange.mem_of_laurent_ring_hom_lem_4 ρ hy, fun C' μ Φ Φ' _ h h_step_43071 hcomm => BaseChange.aux_lem_110 ρ h h_step_43071 hcomm⟩,
    fun R₀ _ ρ hρ hc => BaseChange.eq_of_ring_hom_coeff_lem_3 ρ hρ hC (LaurentSubmoduleNs5.aux_sym_8543 hC) hc⟩
  obtain ⟨Φ, hΦ, aux_sym_8282⟩ := ((aux_sym_7773 R).2 μ).1
  obtain ⟨C', h1, h2, h3, h4, h5, aux_sym_10106⟩ := AuxNs6431.aux_lem_25940 hC hΦ aux_sym_8282
  exact ⟨C', Φ, h1, h2, h3, aux_sym_8282, h4, h5, aux_sym_10106⟩

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs204
