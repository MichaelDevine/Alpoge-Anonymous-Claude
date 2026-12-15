import Proofs.PolynomialRings.PolynomialRingsNs490PolynomialRingsEq
noncomputable section
namespace Arithmetic2.EffectiveForm
open MvPolynomial PolynomialRingsNs490

theorem polynomial_rings_eq_lem_1136 : IsArtinGaloisEqPred806 := by
  rintro core_arithmetic_le_lem_1384 SL ⟨G, hG, L⟩
  exact {
    pure := polynomial_rings_eq_lem_618 L
    not := polynomial_rings_eq_lem_7018 hG L
    and := polynomial_rings_eq_lem_224 hG L
    or := polynomial_rings_eq_lem_6158 hG L
    imp := polynomial_rings_eq_lem_3960 hG L
    iff := polynomial_rings_iff_lem_496 hG L
    prop_fld_812 := fun matrix_eq_zero_lem_168 h => polynomial_rings_eq_lem_5166 hG L matrix_eq_zero_lem_168 (h _ (Hom.polynomialRingsDef_38 _ _) fun p => p.2)
    prop_fld_1356 := fun matrix_eq_zero_lem_168 h => polynomial_rings_exists_lem_392 hG L matrix_eq_zero_lem_168 (h _ (Hom.polynomialRingsDef_38 _ _) fun p => p.2)
    prop_fld_732 := fun hn h => polynomial_rings_le_lem_1204 hG L hn (h _ (Hom.polynomialRingsDef_38 _ fun π => Fin (_ + 1)) (fun p => p.2.val) (polynomial_rings_eq_lem_5614 hn))
    prop_fld_1444 := fun hn h => polynomial_rings_exists_lem_310 hG L hn (h _ (Hom.polynomialRingsDef_38 _ fun π => Fin (_ + 1)) (fun p => p.2.val) (polynomial_rings_eq_lem_5614 hn))
    prop_fld_1648 := polynomial_rings_exists_lem_472 hG L
    prop_fld_1476 := polynomial_rings_eq_lem_1068
    prop_fld_2224 := fun h => polynomial_rings_exists_lem_124 hG L (h _ (Hom.polynomialRingsDef_836 _ _) (fun _ x => x.2) (mvpoly_poly_eq_lem_2096 L _))
    prop_fld_1022 := fun h => polynomial_rings_eq_lem_4110 hG L (h _ (Hom.polynomialRingsDef_836 _ _) (fun _ x => x.2) (mvpoly_poly_eq_lem_2096 L _))
    prop_fld_454 := fun h => polynomial_rings_exists_lem_262 hG L (h _ (Hom.polynomialRingsDef_836 _ fun _ => Unit) (fun _ x => x.2 ()) (polynomial_rings_eq_lem_2070 L))
    prop_fld_2034 := fun h => polynomial_rings_eq_lem_3974 hG L (h _ (Hom.polynomialRingsDef_836 _ fun _ => Unit) (fun _ x => x.2 ()) (polynomial_rings_eq_lem_2070 L))
    given := polynomial_rings_exists_lem_364 hG L
    prop_fld_24 := polynomial_rings_eq_lem_374 hG L
    var := mvpoly_poly_eq_lem_2096 L
    zero := derivDef_68 hG L
    subst := polynomial_rings_eq_lem_566 hG L SL
    statement_type_bridge := polynomial_rings_prop_lem_1788 core_arithmetic_le_lem_1384 }

end Arithmetic2.EffectiveForm
