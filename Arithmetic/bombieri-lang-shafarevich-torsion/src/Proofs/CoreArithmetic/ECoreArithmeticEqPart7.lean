import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.PolynomialRings.PolynomialRingsNs1186DerivEqZero

set_option autoImplicit false
namespace ProjectiveVarieties.E
open PolynomialRingsNs1080.PolynomialRingsNs918 PolynomialRingsNs1186

theorem core_arithmetic_eq_lem_6386 : PolynomialRingsStruct382 → IsMvpolyPolyCoeffEqZeroPred := fun o =>
  ⟨fun _ _ _ _ t => ⟨fun _ h => abs_mem_lem_336 o.toArtinGaloisNs206 t h, fun _ _ _ IsConvexMeasureExistsPred82 h hb =>
      ⟨mvpoly_poly_exists_lem_2 o.toArtinGaloisNs206 t IsConvexMeasureExistsPred82 h, matrix_linear_eq_lem_6810 o.toArtinGaloisNs206 (tot_deg_le_lem_72 o.toArtinGaloisNs206 t h hb) (mvpoly_poly_exists_lem_2 o.toArtinGaloisNs206 t IsConvexMeasureExistsPred82 h), hom o.toArtinGaloisNs206 t h hb, polynomial_rings_eq_lem_776 o.toArtinGaloisNs206 t h⟩⟩,
    fun _ _ _ _ t _ _ hN hH _ _ _ IsConvexMeasureExistsPred82 hb hf => mvpoly_poly_coeff_le_lem_62 o.toArtinGaloisNs206 (artinGaloisDef_1050 o.toArtinGaloisNs206 hN) t hb hH IsConvexMeasureExistsPred82 hf,
    fun _ _ _ _ t _ _ _ hN hb h => tot_deg_exists_of_mvpoly_poly_lem_8 o.toArtinGaloisNs206 (artinGaloisDef_1050 o.toArtinGaloisNs206 hN) t hb h⟩

end ProjectiveVarieties.E
