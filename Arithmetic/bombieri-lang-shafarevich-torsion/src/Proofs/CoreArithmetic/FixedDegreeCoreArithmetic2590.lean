import Proofs.CoreArithmetic.FixedDegreeWittSubspaceNs1034
import Proofs.WittSubspace.FixedDegreeUniversalWittSubspaceEq
import Proofs.WittSubspace.FixedDegreeWittSubspaceEqPart3
import Proofs.PolynomialRings.FixedDegreeMatrixLinearLe
import Proofs.PolynomialRings.FixedDegreePolynomialRingsLePart3
import Proofs.WittSubspace.FixedDegreeWittSubspaceLePart2
import Proofs.PolynomialRings.FixedDegreeMvpolyPolyLe
import Proofs.WittSubspace.FixedDegreeDetTotDeg
import Proofs.WittSubspace.FixedDegreeMvpolyPoly1304
import Proofs.WittSubspace.FixedDegreeMainWittSubspaceMain
import Proofs.PolynomialRings.FixedDegreeMatrixMvpolyPolyIdeal
import Proofs.CombinatoricsGraph.FixedDegreeMvpolyPoly1350
import Proofs.CoreArithmetic.FixedDegreeCoreArithmeticEqPart7
import Proofs.CoreArithmetic.FixedDegreeCoreArithmeticEqPart10
import Proofs.CoreArithmetic.FixedDegreeCoreArithmeticEqPart6
import Proofs.CoreArithmetic.FixedDegreeCoreArithmetic1814
import Proofs.WittSubspace.FixedDegreeWittSubspaceEqPart4
import Proofs.CoreArithmetic.FixedDegreeCoreArithmeticEqPart8
import Proofs.CoreArithmetic.FixedDegreeCoreArithmeticEqPart3
import Proofs.WittSubspace.FixedDegreeLogIff
import Proofs.CoreArithmetic.FixedDegreeCoreArithmeticEqPart15
import Proofs.PolynomialRings.FixedDegreeCardSumLe
import Proofs.CoreArithmetic.FixedDegreeCoreArithmeticEqPart5
import Proofs.WittSubspace.FixedDegreeSpanWittSubspaceMvpoly
import Proofs.MatrixLinear.FixedDegreeLogHeightLe
import Proofs.AbelianHeights.FixedDegreeSumLe770

namespace Arithmetic2.FixedDegree

theorem core_arithmetic_prop_lem_2590 : WittSubspaceNs1034 where
  generic := witt_subspace_eq_lem_3546
  algebra := witt_subspace_eq_lem_3206
  wide := polynomial_rings_eq_lem_2762
  IsConvexMeasureLePred18 := polynomial_rings_le_lem_120
  input := witt_subspace_eq_lem_2800
  chain := polynomial_rings_lt_lem_212
  prime_eq_lem_28 := witt_subspace_eq_lem_2124
  mvpolyPolyDef_1212 := mvpolyPolyDef_1212
  linear := witt_subspace_eq_lem_3398
  inverse := coeff_eq_zero_lem_308
  measurableDef_6 := combinatorics_graph_eq_lem_5458
  mvpolyPolyDef_1390 := core_arithmetic_eq_lem_14542
  normal := core_arithmetic_eq_lem_19386
  artin_galois_eq_lem_7100 := core_arithmetic_eq_lem_21308
  IsPolynomialRingsLePred192 := core_arithmetic_eq_lem_13552
  core_arithmetic_prop_lem_1624 := witt_subspace_eq_lem_2692
  tac_step_30 := core_arithmetic_eq_lem_9730
  plain := core_arithmetic_eq_lem_5380
  kinds := finrank_le_lem_22
  val_fld_5052 := core_arithmetic_eq_lem_7056
  decomposition := polynomial_rings_eq_lem_52
  sum_exists_of_abs_lem := core_arithmetic_eq_lem_24898
  small := witt_subspace_exists_lem_44
  step := abelian_heights_le_lem_782
  core_arithmetic_eq_lem_18102 := core_arithmetic_eq_lem_3342

theorem core_arithmetic_eq_lem_120 : SumStruct132 := core_arithmetic_eq_lem_20438 core_arithmetic_prop_lem_2590

theorem core_arithmetic_eq_lem_9250 : AbcRelativeFixedDegree := core_arithmetic_eq_lem_4950 core_arithmetic_prop_lem_2590

theorem core_arithmetic_eq_lem_17860 : SharpInequalityFixedDegree := core_arithmetic_eq_lem_25348 core_arithmetic_eq_lem_9250

end Arithmetic2.FixedDegree
