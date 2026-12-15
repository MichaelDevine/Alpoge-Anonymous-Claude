import Proofs.WittSubspace.CoreArithmeticNs156SumExistsPred48
import Proofs.CoreArithmetic.CoreArithmeticNs156ComputableEq580

namespace Arithmetic2.E.CoreArithmeticNs156

theorem core_arithmetic_prop_lem_2890 (h1 : IsArtinGaloisEqPred1396) (h2 : IsWittSubspaceEqPred1352) (h3 : IsWittSubspaceEqPred892) (h4 : IsPolynomialRingsEqPred1396) (h5 : IsCoreArithmeticEqPred726) :
    IsMvpolyPolyCardExistsPred34 coreArithmeticDef_32 coreArithmeticDef_260 coreArithmeticDef_2392 := by
  intro l
  have hc : IsSumExistsPred48 2 4 coreArithmeticDef_2748 (coreArithmeticDef_260 l) l := h1 2 4 coreArithmeticDef_2754 mvpoly_poly_coeff_le_lem_92 (by norm_num [coreArithmeticDef_2754]) (by norm_num [coreArithmeticDef_2754, mvpoly_poly_coeff_le_lem_92]) l
  exact h5 (coreArithmeticDef_2748 + 2) (coreArithmeticDef_260 l) l _ (h3 coreArithmeticDef_2748 (coreArithmeticDef_260 l) l (h2 2 3 coreArithmeticDef_2748 (coreArithmeticDef_260 l) l hc)) (h4 _ _)

theorem core_arithmetic_eq_lem_562 (h1 : IsArtinGaloisEqPred1396) (h2 : IsWittSubspaceEqPred1352) (h3 : IsWittSubspaceEqPred892) (h4 : IsPolynomialRingsEqPred1396) (h5 : IsCoreArithmeticEqPred726) : IsComputableExistsPred222 :=
  ⟨coreArithmeticDef_32, coreArithmeticDef_260, coreArithmeticDef_2392, computable_eq_lem_634, computable_eq_lem_442, core_arithmetic_prop_lem_2890 h1 h2 h3 h4 h5⟩

end Arithmetic2.E.CoreArithmeticNs156
