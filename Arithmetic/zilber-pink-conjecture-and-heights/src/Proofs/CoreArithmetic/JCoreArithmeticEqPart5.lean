import Proofs.CoreArithmetic.JCoreArithmeticEqPart15
import Proofs.CoreArithmetic.MatrixLinearNs1698CoreArithmeticEq
import Proofs.CoreArithmetic.MatrixLinearNs1842ArtinGaloisEq
import Proofs.PolynomialRings.MatrixLinearNs1842PolynomialRingsEqPart2

set_option autoImplicit false

namespace ArtinGaloisNs298.J
open MatrixLinearNs2372 CoreArithmeticNs1846

theorem core_arithmetic_eq_lem_11910 : OptimalSubvarieties.SubmoduleCardAbsStruct := fun κ _ R a b => (OptimalSubvarieties.ArtinGaloisNs1838.matrix_linear_eq_lem_9410 κ R a b).imp fun _ x => ⟨CoreArithmeticNs1418.up x.1, x.2⟩

theorem complex_analytic_eq_lem_560 : OptimalSubvarieties.MatrixLinearNs1842.IsMvpolyPolyCardExistsPred16 :=
  OptimalSubvarieties.MatrixLinearNs1842.polynomial_rings_prop_lem_762 (core_arithmetic_eq_lem_7072 ⟨⟩) (core_arithmetic_eq_lem_4294 ⟨⟩) (core_arithmetic_eq_lem_22408 ⟨⟩) (core_arithmetic_eq_lem_22260 ⟨⟩) (core_arithmetic_eq_lem_7694 ⟨⟩) (core_arithmetic_eq_lem_1228 ⟨⟩)
    (core_arithmetic_eq_lem_7912 ⟨⟩) (core_arithmetic_eq_lem_4004 ⟨⟩) (core_arithmetic_eq_lem_19158 ⟨⟩) (core_arithmetic_eq_lem_23048 ⟨⟩) (core_arithmetic_eq_lem_21292 ⟨⟩) (core_arithmetic_eq_lem_13764 ⟨⟩)
    (core_arithmetic_eq_lem_746 ⟨⟩) (core_arithmetic_eq_lem_19222 ⟨⟩) (core_arithmetic_eq_lem_4780 ⟨⟩) (core_arithmetic_eq_lem_22236 ⟨⟩) (core_arithmetic_eq_lem_3328 ⟨⟩) (core_arithmetic_eq_lem_22582 ⟨⟩)
    (core_arithmetic_eq_lem_22148 ⟨⟩) (core_arithmetic_eq_lem_4764 ⟨⟩) (core_arithmetic_eq_lem_15548 ⟨⟩) (OptimalSubvarieties.MatrixLinearNs1698.core_arithmetic_eq_lem_6244) (OptimalSubvarieties.MatrixLinearNs1842.polynomial_rings_eq_lem_244 core_arithmetic_eq_lem_11910) (OptimalSubvarieties.MatrixLinearNs1842.witt_subspace_eq_lem_1000 matrix_linear_prop_lem_590)

theorem IsCoreArithmeticEqPred1324 (matrix_linear_eq_lem_6262 : OptimalSubvarieties.MatrixLinearNs1842.IsSubmoduleExistsPred20) : OptimalSubvarieties.MatrixLinearNs1842.IsArtinGaloisLePred60 ∧ OptimalSubvarieties.MatrixLinearNs1842.IsArtinGaloisExistsPred204 ∧ OptimalSubvarieties.MatrixLinearNs1842.IsArtinGaloisExistsPred54 :=
  OptimalSubvarieties.MatrixLinearNs1842.artin_galois_eq_lem_8760 (core_arithmetic_eq_lem_5050 ⟨⟩) (core_arithmetic_eq_lem_7944 ⟨⟩) (core_arithmetic_eq_lem_7072 ⟨⟩) (core_arithmetic_eq_lem_4294 ⟨⟩) (core_arithmetic_eq_lem_22408 ⟨⟩) (core_arithmetic_eq_lem_22260 ⟨⟩)
    (core_arithmetic_eq_lem_21636 ⟨⟩) (N.core_arithmetic_eq_lem_13734) (core_arithmetic_eq_lem_19158 ⟨⟩) (core_arithmetic_eq_lem_746 ⟨⟩) (core_arithmetic_eq_lem_3994 ⟨⟩) (core_arithmetic_eq_lem_22150 ⟨⟩)
    (core_arithmetic_eq_lem_10512 ⟨⟩) (core_arithmetic_eq_lem_13266 ⟨⟩) (core_arithmetic_eq_lem_15580 ⟨⟩) (core_arithmetic_eq_lem_17334 ⟨⟩) (core_arithmetic_eq_lem_8770 ⟨⟩) (core_arithmetic_eq_lem_11940 ⟨⟩)
    (core_arithmetic_eq_lem_12252 ⟨⟩) (core_arithmetic_eq_lem_25768 ⟨⟩) (core_arithmetic_eq_lem_16030 ⟨⟩) (core_arithmetic_eq_lem_15896 ⟨⟩) (core_arithmetic_eq_lem_2436 ⟨⟩)
    (core_arithmetic_eq_lem_8454 ⟨⟩) (core_arithmetic_eq_lem_22958 ⟨⟩) (core_arithmetic_eq_lem_11428 ⟨⟩) (core_arithmetic_eq_lem_1782 ⟨⟩) (core_arithmetic_eq_lem_14264 ⟨⟩)
    (core_arithmetic_eq_lem_21390 ⟨⟩) (core_arithmetic_eq_lem_16338 ⟨⟩) (core_arithmetic_eq_lem_3078 ⟨⟩) (core_arithmetic_eq_lem_15640 ⟨⟩) (core_arithmetic_eq_lem_24112 ⟨⟩) (core_arithmetic_eq_lem_8718 ⟨⟩)
    (core_arithmetic_eq_lem_18344 ⟨⟩) (core_arithmetic_eq_lem_25798 ⟨⟩) (ComplexAnalyticNs108.matrix_linear_eq_lem_3784 ComplexAnalyticNs108.G.matrix_le_lem_16) (CoreArithmeticNs1418.core_arithmetic_eq_lem_11272) (CoreArithmeticNs1418.core_arithmetic_eq_lem_13504) (ComplexAnalyticNs108.I.combinatorics_graph_eq_lem_3470
    (CoreArithmeticNs2720.core_arithmetic_eq_lem_15466 ⟨⟩) (core_arithmetic_eq_lem_24112 ⟨⟩)) (ComplexAnalyticNs108.ArtinGaloisNs1548.combinatorics_graph_ne_zero_lem_510) (core_arithmetic_eq_lem_11910) (matrix_linear_prop_lem_590) (matrix_linear_prop_lem_1792) (OptimalSubvarieties.MatrixLinearNs1842.polynomial_rings_eq_lem_7194) (complex_analytic_eq_lem_560) (matrix_linear_eq_lem_6262)

theorem abelian_heights_eq_lem_2776 (n : OptimalSubvarieties.MatrixLinearNs1842.IsSubmoduleExistsPred20) {j : ℕ} (hj : j ≤ 55)
    (polynomial_rings_iff_lem_290 : ∀ g M, ConvexMeasureSitesNs 8 g M → ∀ r R, CombinatoricsGraphNs938 g r M R → OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs952 g r M (CoreArithmeticNs1418.E j R)) :
    IsWittSubspaceExistsPred94 :=
  OptimalSubvarieties.MatrixLinearNs1698.core_arithmetic_prop_lem_3310 (core_arithmetic_eq_lem_5518 ⟨⟩) (core_arithmetic_eq_lem_22150 ⟨⟩) (core_arithmetic_eq_lem_15580 ⟨⟩) (core_arithmetic_eq_lem_23674 ⟨⟩) (core_arithmetic_eq_lem_11828 ⟨⟩) (IsCoreArithmeticEqPred1324 n).1
    (IsCoreArithmeticEqPred1324 n).2.1 (IsCoreArithmeticEqPred1324 n).2.2 (OptimalSubvarieties.MatrixLinearNs1698.core_arithmetic_eq_lem_8694 (core_arithmetic_eq_lem_5518 ⟨⟩) (core_arithmetic_eq_lem_14482 ⟨⟩) (core_arithmetic_eq_lem_11828 ⟨⟩) (core_arithmetic_eq_lem_464 ⟨⟩)
    (core_arithmetic_eq_lem_22150 ⟨⟩) (core_arithmetic_eq_lem_6406 ⟨⟩) (core_arithmetic_eq_lem_15938 ⟨⟩) (core_arithmetic_eq_lem_732 ⟨⟩)) hj convexMeasureDef_42 polynomial_rings_iff_lem_290

end ArtinGaloisNs298.J
