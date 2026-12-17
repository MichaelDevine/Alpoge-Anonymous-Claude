import Proofs.Matrix.MatrixDetSubmoduleEq26
import Proofs.General.AuxLemmas1661
import Proofs.Matrix.MatrixTraceLocalizationNeZero
import Proofs.Matrix.MatrixSubmoduleLinearMap103
import Proofs.General.AuxDefs5

set_option autoImplicit false
namespace AuxNs383.AuxStruct28
open aux_sym_9078 AuxNs4663

theorem aux_decl_371 : Top.aux_sym_4831 := by
  refine ⟨aux_lem_31696 ⟨⟩, aux_lem_4039 ⟨⟩, aux_lem_28979 ⟨⟩, aux_lem_9904 ⟨⟩, aux_lem_12675 ⟨⟩, aux_lem_8387 ⟨⟩, aux_lem_8876 ⟨⟩, aux_lem_4379 ⟨⟩, aux_lem_1543 ⟨⟩,
    aux_lem_18369 ⟨⟩, aux_lem_7713 ⟨⟩, aux_lem_13765 ⟨⟩, fun g => ?_⟩
  obtain ⟨c, hc, h_step_23599⟩ := aux_lem_12551 ⟨⟩ g
  obtain ⟨M₀, h₀, h⟩ := ((((aux_lem_6782 ⟨⟩ g).aux_decl_400 (aux_lem_14662 ⟨⟩ g)).aux_decl_400 (aux_lem_18675 ⟨⟩ g)).aux_decl_400 (aux_lem_19116 ⟨⟩ g c hc)).aux_decl_400
    (aux_lem_21360 ⟨⟩ g)
  refine ⟨M₀, h₀, fun M m1 aux_sym_1112 => ?_⟩
  obtain ⟨⟨⟨⟨⟨𝒯, l⟩, ga⟩, as⟩, co⟩, c', k, hk⟩ := h M m1 aux_sym_1112
  have hs := aux_lem_2819 ⟨⟩ g _ 𝒯 l ga
  have hm := aux_lem_21486 ⟨⟩ g _ 𝒯 l
  refine ⟨𝒯, l, (aux_lem_29956 ⟨⟩ _ _ _ _ _ hm).1, (aux_lem_32332 ⟨⟩ _ _ _ _ _ _ _ _ _ hm hs).1,
    aux_lem_13200 ⟨⟩ _ _ _ _ _ _ _ _ _ hm hs ⟨c', k, fun d p hp hd => ?_⟩ (aux_lem_30032 ⟨⟩ g _ 𝒯 c l as hc h_step_23599 co)⟩
  obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := hk d p hp hd
  exact ⟨n, h4, (((aux_lem_1543 ⟨⟩ g _ 𝒯 l).2.2 p hp).2.2 n).2 ⟨𝔥, h1, h2, h3⟩⟩

theorem aux_sym_310 : AuxNs2791 := AuxNs2791.aux_sym_310 (aux_lem_12551 ⟨⟩) (aux_lem_26467 ⟨⟩) (aux_lem_4039 ⟨⟩) (aux_lem_5569 ⟨⟩) (aux_lem_28737 ⟨⟩) (aux_lem_9904 ⟨⟩) (aux_lem_12675 ⟨⟩)

theorem aux_lem_28449 (aux_sym_8374 : aux_sym_2533) (aux_sym_554 : AuxNs1785) (aux_sym_772 : AuxNs1725) (aux_sym_2804 : AuxNs6120) : AuxNs305 :=
  Top.aux_lem_29753 aux_decl_371 aux_sym_310 aux_sym_772 aux_sym_2804 (aux_sym_5538.aux_lem_4905 aux_decl_371.l1 aux_decl_371.aux_sym_9088 (aux_lem_13487 ⟨⟩) aux_sym_8374 aux_sym_554 aux_sym_772 aux_sym_2804) (AuxNs3028.aux_sym_94 aux_decl_371.l1) (AuxNs3175.aux_lem_4947 aux_decl_371.n1)

end AuxNs383.AuxStruct28
