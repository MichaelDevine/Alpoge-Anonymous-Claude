import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmeticEq
import Proofs.PolynomialRings.MatrixLinearNs2372CombinatoricsGraph634
import Proofs.PolynomialRings.MatrixLinearNs2372PolynomialRingsStruct348

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace PolynomialRingsNs244

theorem polynomial_rings_eq_lem_170 : ArtinGaloisNs94 → IsSumLePred106 := fun _ => matrix_linear_eq_lem_8386
theorem polynomial_rings_eq_lem_4586 : ArtinGaloisNs94 → IsArtinGaloisExistsPred196 → IsArtinGaloisExistsPred34 → CoreArithmeticNs100 := coeff_eq_lem_2
theorem polynomial_rings_eq_lem_664 : IsSumLePred106 → IsMatrixLinearExistsPred92 → CoreArithmeticNs100 → SchemesCurvesNs34 := coreArithmeticDef_42
theorem polynomial_rings_eq_lem_3394 : MatrixStruct26 := matrix_linear_eq_lem_7444
theorem polynomial_rings_eq_lem_4434 : ArtinGaloisNs1838 → MatrixStruct26 → MatrixLinearNs1582 := fun _ => matrix_linear_eq_lem_12938
theorem polynomial_rings_eq_lem_3982 : ArtinGaloisNs94 → PolynomialRingsNs2336 → IsCompactExistsPred → MatrixLinearNs2 → IsArtinGaloisMemPred24 → IsSumLePred106 → IsMatrixLinearEqZeroPred42 → SchemesCurvesNs34 → F.ArtinGaloisNs3102 → PolynomialRingsNs1868 := combinatoricsGraphDef_634
theorem polynomial_rings_eq_lem_6378 : ArtinGaloisNs94 → ArtinGaloisNs1838 → ConvexMeasureNs386 → MatrixLinearNs992 → PolynomialRingsNs1912 → CoreArithmeticNs100 → ArtinGaloisNs674 → MatrixStruct26 → MatrixLinearNs1582 → PolynomialRingsNs2338 := fun _ _ _ => combinatoricsGraphDef_290
theorem polynomial_rings_eq_lem_758 : ArtinGaloisNs94 → MatrixLinearNs2856 → PolynomialRingsNs1912 → IsLinearRecurrenceExistsPred8 → MatrixLinearNs2 → IsArtinGaloisMemPred24 → ArtinGaloisStruct8 → IsMatrixLinearEqZeroPred42 → SchemesCurvesNs34 → PolynomialRingsNs1868 → PolynomialRingsNs2338 → F.ArtinGaloisNs3102 → PolynomialRingsNs2174 :=
  fun a b c d e f _ => polynomial_rings_prop_lem_1164 a b c d e f
theorem polynomial_rings_eq_lem_2370 : ArtinGaloisNs94 → MatrixLinearNs2856 → PolynomialRingsNs1912 → PolynomialRingsNs2336 → IsCompactExistsPred → MatrixLinearNs2 → IsMatrixLinearEqZeroPred42 → CoreArithmeticNs100 → SchemesCurvesNs34 → MatrixLinearNs1582 → PolynomialRingsNs1868 → PolynomialRingsNs2174 → F.ArtinGaloisNs3102 → ArtinGaloisNs1898 :=
  fun a b c d e _ => matrix_linear_prop_lem_1382 a b c d e
theorem polynomial_rings_eq_lem_4986 : ArtinGaloisNs94 → MatrixLinearNs2856 → PolynomialRingsNs1912 → PolynomialRingsNs2336 → IsCompactExistsPred → CoreArithmeticNs100 → ArtinGaloisNs674 → MatrixLinearNs1582 → PolynomialRingsNs2174 → ArtinGaloisNs714 := matrix_linear_prop_lem_1058
theorem polynomial_rings_eq_lem_1424 : ArtinGaloisNs1838 → ConvexMeasureNs386 → IsArtinGaloisExistsPred34 → CoreArithmeticNs100 → MatrixStruct26 → CoreArithmeticNs2540 := fun _ _ => matrix_linear_eq_lem_12148
theorem polynomial_rings_eq_lem_4030 : IsMatrixLinearExistsPred50 → WittSubspaceNs26 → ConvexMeasureNs386 → MatrixLinearNs2856 → PolynomialRingsNs1912 → ArtinGaloisNs2432 → IsAbsMemPred16 → IsAbsEqZeroPred16 → CoreArithmeticNs100 → MatrixLinearNs1582 → ArtinGaloisNs1898 → ArtinGaloisNs714 → CoreArithmeticNs2540 → IsFinrankExistsPred106 := conj
theorem all (o : PolynomialRingsStruct348) : PolynomialRingsStruct348 :=
  { o with polynomial_rings_eq_lem_170 := polynomial_rings_eq_lem_170, polynomial_rings_eq_lem_4586 := polynomial_rings_eq_lem_4586, polynomial_rings_eq_lem_664 := polynomial_rings_eq_lem_664, polynomial_rings_eq_lem_3394 := polynomial_rings_eq_lem_3394, polynomial_rings_eq_lem_4434 := polynomial_rings_eq_lem_4434, polynomial_rings_eq_lem_3982 := polynomial_rings_eq_lem_3982, polynomial_rings_eq_lem_6378 := polynomial_rings_eq_lem_6378, polynomial_rings_eq_lem_758 := polynomial_rings_eq_lem_758,
           polynomial_rings_eq_lem_2370 := polynomial_rings_eq_lem_2370, polynomial_rings_eq_lem_4986 := polynomial_rings_eq_lem_4986, polynomial_rings_eq_lem_1424 := polynomial_rings_eq_lem_1424, polynomial_rings_eq_lem_4030 := polynomial_rings_eq_lem_4030 }

end PolynomialRingsNs244
end MatrixLinearNs2372
