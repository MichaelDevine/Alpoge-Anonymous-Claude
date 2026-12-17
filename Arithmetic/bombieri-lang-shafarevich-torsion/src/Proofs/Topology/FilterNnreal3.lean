import Proofs.WittVector.MeasureWittZmod

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 zmodPrimeDef_17)

theorem aux_lem_16011 : auxDef_4600 := by
  intro h_step_16018 hMod h_step_42902 h_step_46470 h_step_6401 h_step_46241 h_step_13245 aux_sym_7519 ι _ _ dep p _ _ W n ζ ξ κ l E P ok h_step_26491 s hp h_step_32633 hcont
    hunif
  obtain ⟨d, D, m, hm⟩ := h_step_46241 dep p W n ζ ξ κ l E P s hMod h_step_46470 hp h_step_32633 hcont hunif ok
  obtain ⟨h, χ, h_step_32421, aux_sym_6778⟩ := h_step_6401 dep p W.M κ d.aux_sym_3431 P D m h_step_16018 ok h_step_26491
  refine ⟨d, D, m, h, fun y hy T hT => ⟨fun a => ?_, ?_⟩⟩
  · exact h_step_13245 dep p W n ζ ξ κ l E d P h_step_42902 hcont ok _ T a hT
  · obtain ⟨x, hx⟩ := aux_sym_7519 dep p D y
    exact ⟨x, χ y, h_step_32421 y, aux_sym_6778 x y hx, fun d' a ha => hm y hy x hx T hT d' a ha⟩

end aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
