import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.PolynomialRings.MatrixLinearNs1506AbsSumExists

open MvPolynomial

namespace ProjectiveVarieties.E
open MatrixLinearNs1506

theorem polynomial_rings_eq_lem_7050 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsArtinGaloisIffPred110 := by
  intro o _ N d k J _ _ _ _ G hG c
  refine ⟨fun s e x hx => ?_, fun h => submodule_mem_lem_6 fun x x0 hx => matrix_linear_exists_of_mvpoly_poly_lem_62 o.IsAbsExistsPred204 hx fun e => ?_⟩
  · obtain ⟨ι, κ, h, a, b⟩ := s k (RingHom.id k) x ⟨hx.1, fun f hf =>
      (show gen G ≤ RingHom.ker (eval x) from Ideal.span_le.2 (Set.range_subset_iff.2 hx.2)) hf⟩
    have b : eval x h * eval x (mvpolyPolyMvpolyDef G ι κ) ≠ 0 := (map_mul (eval x) h _).symm.trans_ne b
    refine ⟨ι, κ, right_ne_zero_of_mul b, fun j => ?_⟩
    obtain ⟨q, p, z⟩ := core_arithmetic_nonempty_lem e x (fun i => (hG (ι i)).totalDegree_le) (hG j).totalDegree_le (a j) (left_ne_zero_of_mul b)
    exact ⟨q, fun i => ⟨p i, fun _ => trivial⟩, z⟩
  · obtain ⟨ι, κ, a, b⟩ := h e x ⟨x0, hx⟩
    exact ⟨ι, κ, a, fun j => (b j).imp fun _ => And.right⟩

end ProjectiveVarieties.E
