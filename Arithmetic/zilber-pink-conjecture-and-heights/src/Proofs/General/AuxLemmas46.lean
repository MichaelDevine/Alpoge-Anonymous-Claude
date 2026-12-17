import Mathlib
import Proofs.Convex.ConvexMvpolyMatrix3
set_option autoImplicit false

namespace aux_sym_9078

theorem aux_lem_16403 : auxDef_10366 := by
  intro h_step_39148 h_step_21885 h_step_21586 g
  obtain ⟨c, hc, aux_sym_4717⟩ := h_step_21885 g
  obtain ⟨c', η, hc', h_step_33861, hη, h_step_45986⟩ := h_step_21586 g c hc
  obtain ⟨M₀, h_step_7816, h_step_21305⟩ := h_step_39148 g c' hc'
  refine ⟨M₀, h_step_7816, fun M hM hdvd => ?_⟩
  obtain ⟨h4, 𝒯, hbase⟩ := h_step_21305 M hM hdvd
  exact ⟨𝒯, hM, h4, c, c', η, hc', h_step_33861, hη, aux_sym_4717, h_step_45986, hbase⟩

end aux_sym_9078
