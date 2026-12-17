import Proofs.Scheme.SchemeDefs3
import Proofs.Scheme.SchemeMod8

namespace aux_sym_5167.aux_sym_7037
open AuxNs6225 AuxStruct276

theorem aux_sym_6542 : AuxStruct3 :=
  ⟨aux_sym_6199, (AuxNs6291.AuxNs105.done AuxNs6291.aux_sym_97).2.2.1, aux_sym_4581.aux_sym_8186 aux_sym_6199, AuxNs9.aux_sym_2113, aux_lem_12154, aux_lem_29327⟩

theorem AuxNs5867.aux_lem_483 (h : AuxNs5867) (t : AuxNs210) (k : Scheme.AuxStruct70) (w : AuxNs2369.algHomDef_38)
    (s : AuxNs112.auxDef_12058) (f : numberFieldDef_9) (v : AuxNs3358.intermediateFieldLinIndepAlgHomDef) (p : numberFieldMvpolyFinrankDef_83) (G : ℕ → ℕ) (c : Computable G) (r : auxDef_232 G) :
    AuxNs2938 ∧ numberFieldFinrankIdealDef_11 ∧ numberFieldFinrankIdealDef_44 :=
  have d := h.aux_decl_135 aux_sym_6542 (h.aux_decl_74 t aux_sym_6542 (AuxNs727.AuxNs266.done aux_sym_6199.fld_761 aux_sym_6199.aux_sym_5632 aux_sym_6199.fld_405))
    (Loc.aux_sym_6476 aux_sym_6199 (AuxNs36.done aux_sym_6199) aux_sym_6542.val) (aux_lem_6831 v)
  h.aux_sym_3494 (aux_lem_293 k w) aux_lem_29327 s f p (h.aux_sym_2790 G c r) d.1 d.2

end aux_sym_5167.aux_sym_7037
