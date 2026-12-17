import Proofs.Scheme.ConvexSchemeMvpoly
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix58

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open aux_sym_6671 AuxNs6218 aux_sym_2832

theorem aux_lem_17013 : auxDef_7889 := by
  intro co aux_sym_7136 wz ar em aux_sym_1403 _ _ aux_sym_6407 S sp aux_sym_5436 g
  refine AuxNs1460.mono (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (wz S g) (ar S g)) (em S g)) (AuxNs1460.aux_decl_400 (AuxNs1460.aux_decl_400 (aux_sym_1403 g) (aux_sym_6407 g)) (AuxNs1460.aux_decl_400 (sp g) (aux_sym_5436 g)))) ?_
  rintro M M0 ⟨⟨⟨wz, ar⟩, em⟩, ⟨aux_sym_1403, aux_sym_6407⟩, sp, aux_sym_5436⟩ r 𝔲 𝒟 h3 B
  have f : ∀ a : aux_sym_6119 g M, Nonempty (aux_sym_4940 S a) := fun a => by
    have b := ((S.C a.B.D).base M M0 h3).1
    obtain ⟨𝒯, m⟩ := (aux_sym_1403 a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b).1
    obtain ⟨ζ, z, s⟩ := sp a.r a.𝔲 a.𝒟 h3 a.B
    exact ⟨⟨𝒯, ζ, m, s, z, aux_sym_6407 a.r a.𝔲 a.𝒟 h3 a.B _ _ _ b, aux_sym_5436 a.r a.𝔲 a.𝒟 h3 a.B⟩⟩
  exact aux_sym_7136 _ (fun a => (f a).some.aux_sym_251) ⟨r, 𝔲, 𝒟, B⟩ (co _ _ fun a => ⟨wz h3 _ a, ar h3 _ a⟩) (em h3 _ _)
end AuxNs1671
