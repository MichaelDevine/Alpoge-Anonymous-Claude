module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField22
public import Proofs.NumberField.NumberFieldFinrankIdealLe15

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 IsDedekindDomain NumberField Real

theorem aux_lem_21432 : numberFieldPrimeLogDef_4 := by
  intro F _ _ x p hp aux_sym_2075
  refine NumberFieldFinrankNs11.log_le_lem_644 x hp.one_lt.le fun w hw hwp => aux_sym_2075 w hwp ?_
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hw
  have h := (aux_sym_5167.AuxNs1866.aux_lem_22875 F w x hx).1
  by_contra hneg
  exact (not_le.mpr hw) (h.mpr (not_lt.mp hneg))

end aux_sym_5167.AuxNs105.aux_sym_66
