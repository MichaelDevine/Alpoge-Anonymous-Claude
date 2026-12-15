import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.MatrixLinear.MatrixLinearNs1124TotDegLe

set_option autoImplicit false

namespace ProjectiveVarieties.E
open PolynomialRingsNs1080.PolynomialRingsNs918 MatrixLinearNs1124

theorem core_arithmetic_eq_lem_18004 : PolynomialRingsStruct382 → IsMvpolyPolyEqPred120 := fun f =>
  have K := f.toArtinGaloisNs206
  ⟨fun _ _ _ _ v => ⟨fun _ => mvpoly_poly_tot_deg_eq_lem_10 K, fun _ => mvpoly_poly_tot_deg_eq_lem_16 K,
    fun _ _ a b => ⟨matrix_linear_eq_lem_8448 K a b, polynomial_rings_eq_lem_1164 K a b, polynomial_rings_eq_lem_7364 K a b, fun _ => matrix_linear_eq_lem_7136 K a, fun _ => poly_eq_of_mvpoly_lem_20 K v a⟩, fun _ _ => det_prop_of_matrix_lem_56 K v f.more,
    fun _ _ _ _ t h => ⟨sum_eq_lem_1982 K v t h, prod_eq_lem_10 K v t h, fun _ => matrix_linear_eq_of_mvpoly_poly_lem_226 K v t h, fun _ _ _ => matrix_linear_eq_lem_1258 K v t h⟩⟩,
  fun _ _ _ _ t _ G n h => ⟨abs_ne_zero_lem_62 K (artinGaloisDef_1050 K n) t h, fun c hc =>
    matrix_linear_eq_lem_1258 K (G' := fun a (u : (Fin (c a) → _) × (Fin (c a) → _)) => mvpolyPolyMvpolyDef (G a) u.1 u.2) (artinGaloisDef_1050 K n) t h (matrix_det_deriv_eq_lem_22 K (artinGaloisDef_1050 K n) h f.more hc)⟩⟩

end ProjectiveVarieties.E
