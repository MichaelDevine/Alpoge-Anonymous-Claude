import Proofs.General.AuxLemmas232
import Proofs.General.Sum
import Proofs.Computability.PrimeComputable2

namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

theorem aux_lem_11354 : auxDef_13401 := by
  intro G h₀ hc
  have h₁ := h₀.aux_sym_1727
  have h₂ := h₁.aux_sym_1727
  let aux_sym_6476 := V.aux_lem_22519
  let lattice := V.aux_lem_22415
  let aux_sym_4647 := aux_sym_309.aux_sym_4647 aux_sym_309.aux_lem_23513 aux_sym_309.aux_lem_29169
  let denominator := aux_sym_309.aux_decl_486 aux_sym_309.aux_lem_23513
  have wi := h₀.aux_lem_28837 0 fun _ h => AuxNs207.aux_lem_15123 _ _ h hc
  have aux_sym_4711 := h₀.aux_lem_28837 0 fun _ h => AuxNs207.aux_lem_19433 _ _ h
  have al := h₀.aux_lem_28837 1 fun _ h => AuxNs207.aux_lem_28270 aux_sym_6476 _ _ h (aux_sym_4711.at h₀ 1)
  have sp := h₀.aux_lem_28837 0 fun _ h => AuxNs207.aux_lem_20638 _ _ h
  have sh := h₀.aux_lem_28837 0 fun _ h => (AuxNs207.aux_lem_1793 lattice _ _ h).2
  have st := h₁.aux_lem_2203 fun _ h => AuxNs207.aux_lem_2287 aux_sym_4647 _ _ h ((wi.next h₀).at h₁ 0)
    ((al.next h₀).at h₁ 0) ((sh.next h₀).at h₁ 0) ((sp.next h₀).at h₁ 0)
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.aux_lem_2203 fun _ h => AuxNs207.aux_lem_16262 _ _ h
  have ws := h₁.aux_lem_2203 fun _ h => AuxNs207.aux_lem_12387 _ _ h
  have he := h₂.aux_lem_28837 0 fun _ h => aux_lem_5177 _ _ h
  have re := h₂.aux_lem_28837 0 fun _ h => (AuxNs207.aux_lem_1793 lattice _ _ h).1
  have aux_sym_5736 := h₂.aux_lem_28837 0 fun _ h => AuxNs207.aux_lem_26988 aux_sym_6476 _ _ h
  have aux_sym_9440 := h₂.aux_lem_28837 1 fun _ h => AuxNs207.aux_lem_31189 _ _ h (aux_sym_5736.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have aux_sym_5495 := h₂.aux_lem_28837 1 fun _ h => AuxNs207.aux_lem_4137 aux_sym_4647 denominator _ _ h (re.at h₂ 1)
  have aux_sym_4960 := h₂.aux_lem_28837 0 fun _ h => AuxNs207.aux_lem_6593 _ _ h
  have aux_sym_6129 := h₂.aux_lem_28837 0 fun _ h => AuxNs207.aux_lem_31272 aux_sym_6476 _ _ h (sp.at h₂ 0)
  have aux_sym_5026 := h₂.aux_lem_28837 2 fun _ h => AuxNs207.aux_lem_13874 denominator _ _ h (aux_sym_9440.at h₂ 2) (aux_sym_5495.at h₂ 2) (aux_sym_4960.at h₂ 2)
    (aux_sym_6129.at h₂ 2) (sp.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.aux_lem_28837 0 fun _ h => AuxNs207.aux_lem_33280 _ _ h (rj.at h₂ 0)
  have aux_sym_10261 := h₂.aux_lem_28837 0 fun _ h => AuxNs207.aux_lem_30188 _ _ h
  have fd := h₂.aux_lem_28837 1 fun _ h => AuxNs207.aux_lem_10020 aux_sym_280.aux_sym_174 _ _ h (tr.at h₂ 1)
  have pf := h₂.aux_lem_28837 3 fun _ h => AuxNs207.aux_lem_4744 AuxNs207.aux_lem_29469 _ _ h (ws.at h₂ 3) (aux_sym_10261.at h₂ 3)
    (fd.at h₂ 3) (aux_sym_5026.at h₂ 3)
  have top : AuxNs5983 (aux_sym_1727^[3] G) fun G' => AuxNs207.mvpolyPolyIdealDef_12 G' fun _ => True := pf.next h₂
  simpa only [← Function.iterate_add_apply] using aux_lem_19701 (h₀.aux_sym_9103 3) top 5

end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs3168
