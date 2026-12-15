module
public import Proofs.AbelianHeights.LinearRecurrenceNs154FieldMvpolyPolyPrime

@[expose] public section

namespace Arithmetic2.LinearRecurrenceNs154
open NumberField

theorem mvpoly_poly_nat_deg_lt_lem_8 : NatDegStruct18 := by
  intro F _ _ g
  unfold mvpolyPolyCoeffDef_26
  rw [add_comm]
  refine (MvPolynomial.isHomogeneous_X _ _).mul ?_
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i < 1 + g.natDegree := Finset.mem_range.mp hi
  have h := ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 F) (0 : Fin 2)).pow i)).mul
    ((MvPolynomial.isHomogeneous_X (𝓞 F) (1 : Fin 2)).pow (g.natDegree - i))
  convert h using 1
  omega

end Arithmetic2.LinearRecurrenceNs154
