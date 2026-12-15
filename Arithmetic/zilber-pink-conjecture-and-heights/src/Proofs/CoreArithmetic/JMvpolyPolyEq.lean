import Proofs.CoreArithmetic.JCoreArithmeticEqPart15
import Proofs.WittSubspace.ArtinGaloisNs2432WittSubspaceIff
import Proofs.CombinatoricsGraph.ArtinGaloisNs298DegExistsPred4

set_option autoImplicit false

namespace ArtinGaloisNs298.J
open MatrixLinearNs2372 CoreArithmeticNs1846

theorem mvpoly_poly_eq_lem_28 (h : IsMvpolyPolyExistsPred220) : IsMvpolyPolySubmoduleExistsPred8 := S.matrix_abs_le_of_card_lem_2 (core_arithmetic_eq_lem_7944 ⟨⟩) (core_arithmetic_eq_lem_10512 ⟨⟩) (core_arithmetic_eq_lem_13266 ⟨⟩) core_arithmetic_le_lem_4776 h

theorem size (g M r : ℕ) (𝔲 : OptimalSubvarieties.Sub r) (D : OptimalSubvarieties.TensorLiouvilleNs16 g r M 𝔲) (R : ℕ) (l : ConvexMeasureSitesNs 9 g M) (f : CombinatoricsGraphNs938 g r M R) :
    D.CoreArithmeticNs2664 (OptimalSubvarieties.absDef_574 g r) (CoreArithmeticNs1418.E 9 R) :=
  OptimalSubvarieties.ArtinGaloisNs1838.combinatorics_graph_prop_lem_1106 (core_arithmetic_eq_lem_5050 ⟨⟩) (core_arithmetic_eq_lem_7944 ⟨⟩) D (f.matrix_linear_mem_of_mvpoly_poly_lem_134 l).1 (f.matrix_linear_mem_of_mvpoly_poly_lem_134 l).2.1 (f.matrix_linear_mem_of_mvpoly_poly_lem_134 l).2.2.1

end ArtinGaloisNs298.J
