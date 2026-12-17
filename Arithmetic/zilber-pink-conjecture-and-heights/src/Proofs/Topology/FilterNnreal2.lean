import Proofs.WittVector.MeasureWittZmod

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.aux_sym_8238.AuxNs6222
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs4096 aux_sym_4249.AuxNs4096.AuxNs5507 aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 zmodPrimeDef_17)

theorem aux_lem_2921 : wittZmodPrimeDef := by
  intro ι _ _ dep p _ _ W n ζ ξ κ l E P s h_step_24407 h_step_48952 hp2 h_step_32633 hcont hunif h_step_6258
  obtain ⟨d, c, aux_sym_398⟩ := h_step_48952 p W n ζ ξ κ l dep E s hp2 h_step_32633 hcont hunif
  obtain ⟨D, ⟨u, hu⟩, aux_sym_3024⟩ := (aux_sym_398.and (h_step_24407 p (aux_sym_384 dep) (aux_sym_10603 dep) W.M κ d.aux_sym_3431 P h_step_6258 c)).exists
  obtain ⟨m, hm⟩ := aux_sym_3024 u
  refine ⟨d, D, m, fun y hy x hx T hT d' a ha => ?_⟩
  refine hm x (aux_sym_325 dep T) _ hT (fun b => ?_) d' a ha
  exact hu y hy x hx (aux_sym_325 dep T) b
