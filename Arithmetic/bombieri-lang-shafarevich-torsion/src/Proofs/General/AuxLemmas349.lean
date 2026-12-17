module

public import Proofs.Finset.LogNnrealFinset2

@[expose] public section

noncomputable section

namespace aux_sym_5167.E.AuxNs1675

def auxDef_8608 : Prop :=
  aux_sym_10280 ∧ AuxNs119 ∧ aux_sym_8671 ∧ aux_sym_4170 ∧ aux_sym_2206 ∧ auxDef_8778 ∧ AuxNs358 ∧ aux_sym_6736 ∧ aux_sym_7689 ∧ aux_sym_2331 ∧ auxDef_146 ∧ aux_sym_2654 ∧ aux_sym_7322 ∧ aux_sym_1491

def auxDef_3780 : Prop := aux_sym_2639 ∧ logDef_20 ∧ aux_sym_6929 ∧ aux_sym_2308 ∧ aux_sym_7491 ∧ auxDef ∧ AuxNs406 ∧ aux_sym_3200 ∧ aux_sym_9159

theorem aux_lem_33291 : auxDef_14020 := fun h A P y w v e r b aux_sym_6589 hr hl hd => h _ (A.auxDef_6224 P y) w v e r b aux_sym_6589 hr hl hd

theorem aux_lem_4265 (e1 : aux_sym_10280) (e2 : AuxNs119) (aux_sym_7635 : aux_sym_8671) (aux_sym_3055 : auxDef_11158) (mk : aux_sym_2206) (aux_sym_9205 : auxDef_8778) (aux_sym_1112 : aux_decl_723) (r1 : aux_sym_6736)
    (r2 : auxDef_11971) (aux_sym_4826 : auxDef_146) (aux_sym_8261 : aux_sym_2654) (aux_sym_1793 : auxDef_12420) : auxDef_8608 :=
  have w := aux_sym_3055 aux_sym_7635
  have n := aux_sym_1793 aux_sym_4826 aux_sym_8261
  have m := aux_sym_1112 mk aux_sym_7635 w
  have r := r2 r1
  ⟨e1, e2, aux_sym_7635, w, mk, aux_sym_9205, m, r1, r, aux_lem_29175 r m, aux_sym_4826, aux_sym_8261, n, aux_lem_33291 n⟩

theorem aux_lem_15496 (aux_sym_7858 : aux_sym_2639) (h_step_25258 : logDef_20) (aux_sym_755 : aux_sym_6929) (cs : aux_sym_2308) (cg : aux_sym_7491) (cc : auxDef_5957) (wf : AuxNs406) (wd : aux_sym_3200) (aux_sym_9191 : aux_sym_9159) : auxDef_3780 :=
  ⟨aux_sym_7858, h_step_25258, aux_sym_755, cs, cg, cc cs cg, wf, wd, aux_sym_9191⟩

end aux_sym_5167.E.AuxNs1675
