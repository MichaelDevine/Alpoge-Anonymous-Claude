module

public import Proofs.Metric.DistLogSqrt

@[expose] public section

noncomputable section

namespace aux_sym_5167.E.AuxNs1675

def auxDef_1350 : Prop :=
  aux_sym_10280 ∧ AuxNs119 ∧ aux_sym_8671 ∧ aux_sym_4170 ∧ aux_sym_2206 ∧ auxDef_8778 ∧ AuxNs358 ∧ aux_sym_6736 ∧ aux_sym_7689 ∧ auxDef_146 ∧ aux_sym_2654 ∧ aux_sym_7322 ∧ aux_sym_1491

theorem aux_lem_1942 : auxDef_14020 := fun h A P y w v e r b aux_sym_6589 hr hl hd => h _ (A.auxDef_6224 P y) w v e r b aux_sym_6589 hr hl hd

theorem aux_lem_19789 (e1 : aux_sym_10280) (e2 : AuxNs119) (aux_sym_7635 : aux_sym_8671) (aux_sym_3055 : auxDef_11158) (mk : aux_sym_2206) (aux_sym_9205 : auxDef_8778) (aux_sym_1112 : aux_decl_723) (r1 : aux_sym_6736)
    (r2 : auxDef_11971) (aux_sym_4826 : auxDef_146) (aux_sym_8261 : aux_sym_2654) (aux_sym_1793 : auxDef_12420) : auxDef_1350 :=
  have w := aux_sym_3055 aux_sym_7635
  have n := aux_sym_1793 aux_sym_4826 aux_sym_8261
  ⟨e1, e2, aux_sym_7635, w, mk, aux_sym_9205, aux_sym_1112 mk aux_sym_7635 w, r1, r2 r1, aux_sym_4826, aux_sym_8261, n, aux_lem_1942 n⟩

end aux_sym_5167.E.AuxNs1675
