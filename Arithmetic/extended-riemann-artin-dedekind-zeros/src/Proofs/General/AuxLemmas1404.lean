module

public import Proofs.WittVector.WittMatrixDet28
public import Proofs.WittVector.WittMatrixDet22

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_10207.AuxNs2450

theorem aux_lem_1002 (mul : AuxNs6430) (congr : AuxNs3820) (aux_sym_5955 : matrixDef_214) (sc : AuxNs1313)
    (fin : AuxNs2820) : auxDef_13376 := by
  intro aux_sym_4681 frame p _ _ W n ζ ξ κ hn hp ex rule
  refine fin frame p W n ζ ξ κ hn hp ex rule ?_
  intro B _ _ g hg
  have hm := mul p W n ζ ξ κ hn hp ex rule (B := B)
  exact (aux_sym_4681 p n B (fun g => AuxNs3684 ξ g) (fun a b c hab => aux_sym_5955 p W n ζ ξ κ hn hp ex rule a b c hab)
    (fun a t => sc p W n ζ ξ κ hn hp ex rule a t) hm.1 hm.2
    (fun g h hgh hg => congr p W n ζ ξ κ hn hp ex rule g h hgh hg)).2 g hg

theorem aux_lem_7338 (h_step_6512 : auxDef_5487) (gram : AuxNs3135) (sub : AuxNs6850) (normal : AuxNs4754) (h_step_36330 : AuxNs5594)
    (aux_sym_8355 : AuxNs5140) (one : matrixZmodDef_32) (unit : AuxNs3209) (h_step_33757 : AuxNs5759) (aux_sym_4519 : AuxNs3212) :
    auxDef_7281 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule tr
  have u : zmodDef_271 ξ := unit lim h_step_36330 aux_sym_8355 one p W n ζ ξ κ hn hp ex rule tr
  have as : matrixZmodDef_28 ξ ∧ matrixZmodNnrealDef_3 ξ := h_step_6512 lim p W n ζ ξ κ hn hp ex rule tr
  exact ⟨rule.base, rule.pull, rule.aux_sym_2144, as.1, as.2, gram lim p W n ζ ξ κ hn hp ex rule tr,
    sub lim p W n ζ ξ κ hn hp ex rule tr, normal lim p W n ζ ξ κ hn hp ex rule tr, u,
    aux_sym_4519 lim h_step_36330 h_step_33757 p W n ζ ξ κ hn hp ex rule tr u⟩

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
