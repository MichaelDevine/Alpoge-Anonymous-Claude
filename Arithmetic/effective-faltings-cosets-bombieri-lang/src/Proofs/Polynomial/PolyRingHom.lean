module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly79

@[expose] public section

namespace AuxNs3019.AuxNs3808

open Polynomial

theorem aux_lem_5418 : polyDef_110 := by
  intro g hpos hsep hdisc
  set G := g.map (Int.castRingHom ℚ) with hG
  have aux_sym_8921 : G.natDegree = g.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) g
  have hres : resultant G (derivative G) = 0 := by
    have h_step_26491 : resultant G (derivative G) =
        resultant G (derivative G) g.natDegree (g.natDegree - 1) := by
      rw [natDegree_derivative, aux_sym_8921]
    rw [h_step_26491, hG, derivative_map, resultant_map_map,
      resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos), hdisc, mul_zero, map_zero]
  exact (resultant_eq_zero_iff.mp hres).2 hsep

end AuxNs3019.AuxNs3808
