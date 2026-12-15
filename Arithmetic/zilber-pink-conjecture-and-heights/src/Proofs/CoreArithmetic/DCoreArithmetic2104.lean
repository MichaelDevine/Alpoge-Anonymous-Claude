import Proofs.PolynomialRings.DMvpolyPolyEq
import Proofs.CombinatoricsGraph.DSizeCombinatoricsGraphEq
import Proofs.MatrixLinear.DFieldDetInjExists
import Proofs.MatrixLinear.DHomogenizeDerivSuppCoeff
import Proofs.WittSubspace.DMvpolyPolyInj
import Proofs.AbelianHeights.DAbelianHeightsLe
import Proofs.WittSubspace.DLemmasAbelianHeights626
import Proofs.CoreArithmetic.DCoreArithmeticLe
import Proofs.CoreArithmetic.DCoeffLePred4

namespace Arithmetic2.D

theorem core_arithmetic_prop_lem_2104 {cm matrix_linear_prop_of_prime_lem_26 cg ci : ℕ → ℕ → ℕ → ℕ} (hm : IsMvpolyPolyFinrankExistsPred46 cm) (hq : IsMvpolyPolyFinrankNeZeroPred4 matrix_linear_prop_of_prime_lem_26)
    (hg : IsFinrankMatrixLogExistsPred → MvpolyPolyStruct186 → IsMvpolyPolyFinrankLePred8 combinatoricsGraphDef_424 → IsMvpolyPolyFinrankNeZeroPred10 cg) (hi : IsMvpolyPolyFinrankNeZeroPred ci) :
    IsMvpolyPolyDiscrExistsPred8 (wittSubspaceDef_410 (IsAbelianHeightsLePred62 cm matrix_linear_prop_of_prime_lem_26) (mvpolyPolyInjDef_10 cg ci) (abelianHeightsDef_626 combinatoricsGraphDef_424)) :=
  witt_subspace_prop_lem_674 (hm := hm) (hq := hq) (hr := mvpoly_poly_eq_lem_534) (hs := combinatorics_graph_eq_lem_4462)
    (h_eq_hyp_8490 := fun hm hq => abelian_heights_prop_lem_496 hm hq) (h2 := matrix_linear_eq_lem_12250) (hk := prime_eq_lem_190)
    (hg := hg) (hw := core_arithmetic_eq_lem_5576) (hi := fun _ _ _ _ _ => hi)
    (h_eq_hyp_9622 := fun hg hi => witt_subspace_prop_lem_282 hg hi) (h4 := core_arithmetic_eq_lem_13944 _ _ _)
    (h_step_hyp_6076 := fun hr hs => witt_subspace_eq_lem_590 hr hs)

end Arithmetic2.D
