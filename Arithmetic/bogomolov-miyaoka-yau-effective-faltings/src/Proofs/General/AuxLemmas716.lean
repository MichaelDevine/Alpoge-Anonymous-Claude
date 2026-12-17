module
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq7

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294

open AuxNs5236 in
theorem aux_lem_28639 : AuxNs5236 := by
  intro G G' G'' aux_sym_5952 hJ' hT h_step_52494 h_step_39906 aux_sym_3059 hFE h_step_14193 h_step_21301 h_step_33947 h_step_32104 h_step_109 g k _ _ θ r ι ι' _ ρ hρ ω G₀ aux_sym_2720 aux_sym_446 hΛ hsize
    h_step_25479 K _ _ o ζ hgen σ hσ h_step_34880 F E _ _ _ _ _ _ _ _ P n z h_step_20619 hn hz
  have : Module.Finite k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have : IsAlgClosure k E := IsAlgClosure.ofAlgebraic k F E
  exact aux_lem_26685 aux_sym_5952 hJ' hT h_step_52494 h_step_39906 aux_sym_3059 hFE h_step_14193 h_step_21301 h_step_33947 h_step_32104 h_step_109 ⟨k, r, ι, ρ, hρ, ω, G₀, aux_sym_2720, aux_sym_446, E⟩
    ⟨inferInstance, hsize, h_step_25479⟩ hΛ K o ζ hgen hσ h_step_34880 F P n z h_step_20619 hn hz

end AuxNs3019.AuxNs3294
