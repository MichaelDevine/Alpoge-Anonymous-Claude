import Proofs.PolynomialRings.PolynomialRingsNs1080HomArtinGaloisNs1088
import Proofs.PolynomialRings.PolynomialRingsNs2290CardEq12
set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs1080.PolynomialRingsNs2290
open MvPolynomial Filter PolynomialRingsNs2250.A

theorem polynomial_rings_eq_lem_818 (convex_measure_eq_lem_6468 : IdealClosedMatrixStruct) (dom : MatrixLinearNs1186) (convex_measure_eq_lem_7024 : IsConvexMeasureExistsPred56) : PolynomialRingsNs1080.IdealPrimeStruct74 := by
  intro ι _ p Z h zp IsConvexMeasureExistsPred82
  obtain ⟨r, π, v, l, i⟩ := MatrixLinearStruct10 h
  obtain ⟨B, constantZero, hB⟩ := tot_deg_exists_lem_6 convex_measure_eq_lem_6468 dom h i IsConvexMeasureExistsPred82
  obtain ⟨a, e, h1, h2⟩ := polynomialRingsDef_1062 convex_measure_eq_lem_7024 v
  have z : ∀ x ∈ Z, ∀ g ∈ p, eval x g = 0 := fun x q g o => zp q o
  filter_upwards [eventually_ge_atTop r, eventually_ge_atTop a, eventually_ge_atTop e, eventually_ge_atTop B.totalDegree] with b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690
  refine ⟨r, mvpoly_poly_eq_lem_1986, a, polynomial_rings_eq_lem_4406, ⟨π, B, l, constantZero, polynomial_rings_exists_lem_690, hB⟩, fun π' l' => ?_, fun A dA => or_iff_not_imp_left.2 fun n π' l' => ?_⟩
  · obtain ⟨C, C0, discrDef_14, q⟩ := h1 π' l'
    exact ⟨C, C0, discrDef_14, fun x o => (matrix_det_eq_lem_252 π' C x).symm.trans (z x o _ q)⟩
  · obtain ⟨C, C0, discrDef_14, Q, q⟩ := h2 A (fun o => n fun x u => z x u A o) dA π' l'
    refine ⟨C, C0, discrDef_14.trans polynomial_rings_eq_lem_3516, fun x o => ?_⟩
    have := z x o.1 _ q
    rwa [map_sub, map_mul, o.2, zero_mul, zero_sub, neg_eq_zero, matrix_det_eq_lem_252] at this

end PolynomialRingsNs1080.PolynomialRingsNs2290
