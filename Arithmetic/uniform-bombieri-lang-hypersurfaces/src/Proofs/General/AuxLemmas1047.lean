import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly114
import Proofs.IntermediateField.IntermediateFieldValuationMvpoly60
set_option autoImplicit false
namespace AuxNs2186.AuxNs3107.V
theorem aux_decl_442 (aux_sym_6750 : AuxNs2186.mvpolyAevalDef_80) : AuxNs2186.V.mvpolyPolyAevalDef_11 := ⟨_, fun _ => aux_sym_2926 rfl, fun _ _ _ _ _ _ _ _ _ _ _ ⟨n, hz, hs, _, top, _, aux_sym_5027, h⟩ hu ⟨_, aux_sym_2052, h'⟩ =>
  let ⟨p, θ, χ, p0, d, t, ⟨g, aux_sym_6713, a, b⟩, e⟩ := mvpoly_poly_ne_zero_of_finrank_lem_2 aux_sym_6750 n hz hs top aux_sym_5027 (aux_iff_lem_501.1 h).1 ((aux_iff_lem_501.1 h).2 0) hu aux_sym_2052 (aux_iff_lem_501.1 h').1 (aux_iff_lem_501.1 h').2 rfl
  ⟨p, θ, χ, p0, d.trans (Nat.le_add_right _ _), t, ⟨g, aux_sym_6713, aux_iff_lem_501.2 ⟨a.mono (Nat.le_add_left _ _), fun i => (b i).mono (Nat.le_add_left _ _)⟩⟩, e⟩⟩
end AuxNs2186.AuxNs3107.V
