module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom7

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836

theorem aux_lem_6549 (aux_sym_8186 : cardDef_38) (remainder : polyAevalDef_17) (roots : auxDef_4701) (encoding : mvpolyCardCoeffDef_4)
    (spanning : mvpolyCardDef_9) (h_step_10286 : mvpolyPolyAlgHomDef_6) (integral : mvpolyPolyAlgHomDef_2)
    (clause : auxDef_12593) (witness : auxDef_6135) (aux_sym_9181 : mvpolyPolyCardDef_5) (valid : auxDef_5782) :
    aux_sym_5167.V.AuxNs391.auxDef_11373 := fun a G G' h =>
  ⟨witness aux_sym_8186 encoding spanning (clause aux_sym_8186 (roots remainder) h_step_10286 integral) a G G' h,
    valid (roots remainder) aux_sym_9181 a G G' h⟩

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
