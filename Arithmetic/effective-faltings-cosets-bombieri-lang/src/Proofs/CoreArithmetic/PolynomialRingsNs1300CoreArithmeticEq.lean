module
public import Proofs.ArtinGalois.PolynomialRingsNs1300ArtinGalois1076

@[expose] public section

namespace Corollaries.PolynomialRingsNs1300

open Polynomial

theorem core_arithmetic_eq_lem_4168 : IsDiscrSeparableNatDegNeZeroPred := by
  intro g hpos hsep hdisc
  set G := g.map (Int.castRingHom ℚ) with hG
  have IsPolyCoeffNatDegLePred6 : G.natDegree = g.natDegree :=
    natDegree_map_eq_of_injective (RingHom.injective_int _) g
  have hres : resultant G (derivative G) = 0 := by
    have h_eq_hyp_4572 : resultant G (derivative G) =
        resultant G (derivative G) g.natDegree (g.natDegree - 1) := by
      rw [natDegree_derivative, IsPolyCoeffNatDegLePred6]
    rw [h_eq_hyp_4572, hG, derivative_map, resultant_map_map,
      resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos), hdisc, mul_zero, map_zero]
  exact (resultant_eq_zero_iff.mp hres).2 hsep

end Corollaries.PolynomialRingsNs1300
