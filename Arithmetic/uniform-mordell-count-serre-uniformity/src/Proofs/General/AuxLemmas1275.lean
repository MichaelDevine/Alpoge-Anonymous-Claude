module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField22

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019

theorem aux_lem_23940 (h_step_52772 : weierstrassNumberFieldPrimeDef) (h_step_3470 : numberFieldPrimeLogDef_4)
    (h_step_3071 : weierstrassNumberFieldPrimeDef_9) : weierstrassNumberFieldPrimeDef_15 :=
  fun F _ _ W p hΔ hp h_step_44895 hN =>
    ⟨h_step_3470 F (aux_sym_4971 W) p hp (h_step_52772 F W p hΔ hp h_step_44895 hN), h_step_3071 F W p hΔ hp h_step_44895 hN⟩

end aux_sym_5167.AuxNs105.aux_sym_66
