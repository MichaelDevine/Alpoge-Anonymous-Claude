import Proofs.PolynomialRings.MatrixLinearNs2654PolynomialRings450
import Proofs.PolynomialRings.PolynomialRingsNs340CardLe770
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmetic1326Part2
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmetic1198
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticLePart9
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmetic2758
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticLe
import Proofs.CoreArithmetic.PolynomialRingsNs1992CoreArithmetic22Part3
import Proofs.CoreArithmetic.WittSubspaceNs392CoreArithmetic22
import Proofs.CoreArithmetic.AbcStatementAbcInequalityPart2

namespace Arithmetic2.EffectiveAbcEngine

variable (artin_galois_iff_lem_538 : ConvexMeasureNs1770 coreArithmeticDef_2604) (lifts : E.CoreArithmeticNs3914.IsLogLePred56)
include artin_galois_iff_lem_538 lifts

theorem core_arithmetic_le_lem_4150 : MatrixLinearNs1664.IsCoreArithmeticPropPred82 PolynomialRingsNs32 (coreArithmeticDef_2280 coreArithmeticDef_850) :=
  core_arithmetic_prop_lem_1116 PolynomialRingsNs1992.core_arithmetic_eq_lem_14550 @artin_galois_iff_lem_538 witt_subspace_le_lem_1042 ExplicitBounds.MatrixLinearNs2654.core_arithmetic_eq_lem_6700 ExplicitBounds.PolynomialRingsNs340.polynomial_rings_eq_lem_1614
    (core_arithmetic_eq_lem_4888 core_arithmetic_eq_lem_18876 (core_arithmetic_eq_lem_5848 @lifts))

theorem core_arithmetic_prop_lem_316
    (sum_mem_of_ideal_lem_10 : ∀ B, MatrixLinearNs1664.IsCoreArithmeticPropPred82 PolynomialRingsNs32 B → ∀ j, 2 ≤ j → MatrixLinearNs1664.IsLogCoprimeLePred2 j (MatrixLinearNs1664.abelianHeightsDef_622 B j))
    (size : MatrixLinearNs1664.IsCoreArithmeticLePred398) (nat : MatrixLinearNs1664.IsCoreArithmeticLePred302) (h : MatrixLinearNs1664.IsCoreArithmeticExistsPred498) :
    AbcStatement.AbcInequality ∧ AbcStatement.IsLogCoprimeLePred8 :=
  have above := sum_mem_of_ideal_lem_10 _ (core_arithmetic_le_lem_4150 @artin_galois_iff_lem_538 @lifts)
  ⟨core_arithmetic_prop_lem_376 above (core_arithmetic_le_lem_2924 size core_arithmetic_eq_lem_2606) nat, fun a b c ha hb hab e hc hl => by
    simpa using core_arithmetic_prop_lem_2002 above (core_arithmetic_le_lem_2924 size core_arithmetic_eq_lem_2606) h a b c ha hb hab e hc (by simpa using hl)⟩

theorem core_arithmetic_eq_lem_8912 (tower : IsCoreArithmeticLePred176) : AbcStatement.IsCoreArithmeticEqPred1648 := fun d t F _ _ hF x h0 h1 =>
  (core_arithmetic_prop_lem_1098 (WittSubspaceNs392.core_arithmetic_eq_lem_21364 PolynomialRingsNs1992.elim) (core_arithmetic_le_lem_4150 @artin_galois_iff_lem_538 @lifts) d t F hF x h0
    h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (tower d t))
      (zero_le_one.trans (ExplicitBounds.combinatorics_graph_le_lem_1950 F))))

end Arithmetic2.EffectiveAbcEngine
