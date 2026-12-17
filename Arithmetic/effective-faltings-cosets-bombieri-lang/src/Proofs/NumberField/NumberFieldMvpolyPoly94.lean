module
public import Proofs.NumberField.NumberFieldMvpolyPoly77

@[expose] public section

namespace aux_sym_5167.AuxNs6011
open NumberField

theorem aux_lem_22972 : numberFieldPolyDef_10 := by
  intro F _ _ g
  unfold mvpolyPolyFinsetDef_15
  rw [add_comm]
  refine (MvPolynomial.isHomogeneous_X _ _).mul ?_
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i < 1 + g.natDegree := Finset.mem_range.mp hi
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 F) (0 : Fin 2)).pow i)).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 F) (1 : Fin 2)).pow (g.natDegree - i))
  convert h using 1
  omega

end aux_sym_5167.AuxNs6011
