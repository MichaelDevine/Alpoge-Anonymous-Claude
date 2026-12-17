module
public import Proofs.NumberField.NumberFieldPlaceFinrank9

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1866

open NumberField IsDedekindDomain

theorem aux_lem_8782 : numberFieldDef_121 := by
  intro F _ _ v x
  unfold aux_sym_7900
  rw [map_inv₀, WithZero.log_inv, neg_neg]

end aux_sym_5167.AuxNs1866
