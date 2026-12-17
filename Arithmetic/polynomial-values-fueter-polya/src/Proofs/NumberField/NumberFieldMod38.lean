module
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank13

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1866

open NumberField IsDedekindDomain

theorem aux_sym_7194 : auxDef_6758 := by
  intro F _ _ v x y hx hy
  unfold aux_sym_7900
  rw [map_mul, WithZero.log_mul ((v.valuation F).ne_zero_iff.mpr hx)
    ((v.valuation F).ne_zero_iff.mpr hy), neg_add]

end aux_sym_5167.AuxNs1866
