module
public import Proofs.WittVector.WittNumberFieldMvpoly10

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
open NumberField

theorem aux_lem_12951 : wittNumberFieldRingHomDef := by
  intro F _ _ d p _ σ x aux_sym_8200 hx i
  have hN : ((Algebra.norm ℤ x : ℤ) : aux_sym_4249.aux_sym_1256.aux_sym_7932 p) ≠ 0 := by
    rwa [Ne, CharP.intCast_eq_zero_iff (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) p]
  have hc : WittVector.constantCoeff (∏ j, σ j x) ≠ 0 := by
    rw [aux_sym_8200 x, map_intCast]
    exact hN
  rw [map_prod, Finset.prod_ne_zero_iff] at hc
  simpa [WittVector.constantCoeff_apply] using hc i (Finset.mem_univ i)

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs5867
