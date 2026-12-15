import Proofs.CoreArithmetic.AbelianHeightsNs16CoreArithmetic616
import Proofs.CombinatoricsGraph.MatrixLinearNs184Mono
import Proofs.AbelianHeights.MatrixLinearNs184NFAbelianHeightsMatrix
import Proofs.ArtinGalois.MExtInfPlaceFinrank
import Proofs.AbelianHeights.MLiftEval
import Proofs.AbelianHeights.MFieldMatrixLinearEq
import Proofs.AbelianHeights.AbelianHeightsNs16AbelianHeightsEq
import Proofs.MatrixLinear.MIndepMatrixLinearEq
import Proofs.AbelianHeights.MAbelianHeightsNe
import Proofs.PolynomialRings.MSumEq32
import Proofs.CoreArithmetic.AbelianHeightsNs16MatrixLinearEqPart2
import Proofs.CoreArithmetic.AbelianHeightsNs16AbelianHeightsLePart2
import Proofs.CoreArithmetic.AbelianHeightsNs16CoreArithmetic28
import Proofs.CoreArithmetic.AbelianHeightsNs16CoreArithmeticEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace MatrixLinearNs184

theorem AbelianHeightsNs16.core_arithmetic_prop_lem_3606 : AbelianHeightsNs16.AbelianHeightsStruct84 where
  m0 := M.coeff_eq_lem_802
  m1 := M.matrix_linear_eq_lem_2790
  log_sum_prod_exists_lem := M.IsCoreArithmeticEqPred1496
  abelian_heights_eq_lem_2914 := AbelianHeightsNs16.abelian_heights_eq_lem_2914
  val_fld_1812 := M.abelian_heights_eq_lem_1062
  val_fld_5106 := M.core_arithmetic_eq_lem_22836
  val_fld_2816 := M.matrix_linear_eq_lem_1778
  val_fld_4224 := M.mvpoly_poly_eq_lem_164
  val_fld_4850 := M.abelian_heights_eq_lem_2480
  val_fld_5732 := M.abelian_heights_prop_lem_334
  val_fld_3294 := M.polynomial_rings_eq_lem_4872
  val_fld_5118 _ := M.combinatorics_graph_eq_lem_428
  f1 := AbelianHeightsNs16.linear_recurrence_eq_lem_6
  f2 := AbelianHeightsNs16.linear_recurrence_eq_lem_10
  finrank_lt_lem_40 := AbelianHeightsNs16.finrank_lt_lem_40
  core_arithmetic_eq_lem_23218 := AbelianHeightsNs16.core_arithmetic_eq_lem_23218
  abelian_heights_eq_lem_1660 := AbelianHeightsNs16.abelian_heights_eq_lem_1660
  linear_recurrence_eq_lem_228 := AbelianHeightsNs16.linear_recurrence_eq_lem_228

theorem card_le_lem_1152 (de : ℕ) : MatrixLinearNs1690 de := AbelianHeightsNs16.abelian_heights_eq_lem_896 AbelianHeightsNs16.core_arithmetic_prop_lem_616 AbelianHeightsNs16.core_arithmetic_prop_lem_3606 de

theorem core_arithmetic_eq_lem_15834 (de : ℕ) : IsFinrankCardExistsPred20 de :=
  have abelian_heights_eq_lem_2914 := AbelianHeightsNs16.abelian_heights_eq_lem_2914 M.coeff_eq_lem_802 (M.IsCoreArithmeticEqPred1496 C.core_arithmetic_eq_lem_1946 M.coeff_eq_lem_802)
  AbelianHeightsNs16.core_arithmetic_eq_lem_20850 M.coeff_eq_lem_802 abelian_heights_eq_lem_2914 (AbelianHeightsNs16.abelian_heights_eq_lem_1660 abelian_heights_eq_lem_2914 (M.abelian_heights_eq_lem_1062 M.coeff_eq_lem_802 abelian_heights_eq_lem_2914)) de (card_le_lem_1152 de)

end MatrixLinearNs184
