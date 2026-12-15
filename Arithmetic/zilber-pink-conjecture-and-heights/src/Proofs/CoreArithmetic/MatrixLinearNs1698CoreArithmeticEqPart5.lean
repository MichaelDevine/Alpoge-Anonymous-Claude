import Proofs.MatrixLinear.MatrixLinearNs1698ProdExistsMatrix
import Proofs.MatrixLinear.MatrixLinearNs1698CoreArithmeticNs3552
import Proofs.MatrixLinear.MatrixLinearNs1698MatrixLinearSubset
import Proofs.MatrixLinear.MatrixLinearNs1698SubmoduleExistsPred90
import Proofs.ArtinGalois.MatrixLinearNs1698LogCardLe
import Proofs.CombinatoricsGraph.MatrixLinearNs1698SchemesCurvesIff
import Proofs.CoreArithmetic.MatrixLinearNs1698CoreArithmeticEqPart4
import Proofs.MatrixLinear.MatrixLinearNs1698AbsLt476
import Proofs.MatrixLinear.MatrixLinearNs1698MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs1698MatrixDetExists
import Proofs.MatrixLinear.MatrixLinearNs1698MatrixEq2980
import Proofs.CoreArithmetic.CoreArithmeticInjNsMatrixLinear486
import Proofs.MatrixLinear.CoreArithmeticInjNsMatrixEq242
import Proofs.CombinatoricsGraph.KCombinatoricsGraphEq
import Proofs.ArtinGalois.AbelianHeightsNs384FinrankLe286
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372 NumberField
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs2078 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 CoreArithmeticStruct472 IsAbelianHeightsExistsPred290 IsFinrankExistsPred144 CardStruct submoduleAbsDef_24 ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 PolynomialRingsNs1702 IsCoreArithmeticExistsPred458 CoreArithmeticNs3752 IsValExistsPred86 WittSubspaceNs24 CombinatoricsGraphNs978 injDef_100)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 IsMvpolyPolyCardExistsPred10 Ext AbelianHeightsNs24 IsMatrixMemPred2 MatrixLinearNs1506 IsFinrankExistsPred62 IsAbsExistsPred278)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem core_arithmetic_eq_lem_11528 (E : Ext) (h0 : CardStruct) (h1 : AbelianHeightsNs24) (matrix_linear_eventually_of_submodule_lem_4 : IsMatrixMemPred2) (tr : MatrixLinearNs1842.ArtinGaloisNs3102) (IsMatrixSumEqPred2 : MatrixLinearNs748.IsAbsExistsPred162) (nz : MatrixLinearNs748.MatrixStruct54) : IsAbsExistsPred278 :=
  CoreArithmeticInjNs.beta nz E h0 h1 matrix_linear_eventually_of_submodule_lem_4 (matrix_linear_iff_of_submodule_lem_24 E.fr.val_fld_5668) (MatrixLinearNs1842.K.combinatorics_graph_eq_lem_5832 E tr IsMatrixSumEqPred2) (MatrixLinearNs1842.K.combinatorics_graph_eq_lem_2442 E) (MatrixLinearNs1842.K.combinatorics_graph_eq_lem_1826 E)
theorem core_arithmetic_prop_lem_966 (E : Ext) (val_fld_3294 : IsMatrixLinearIffPred28) (val_fld_146 : IsMatrixLinearIffPred48) (g2 : IsComplexAnalyticExistsPred44) (h0 : CardStruct) (h1 : AbelianHeightsNs24) (matrix_linear_eventually_of_submodule_lem_4 : IsMatrixMemPred2) (tr : MatrixLinearNs1842.ArtinGaloisNs3102) (IsMatrixSumEqPred2 : MatrixLinearNs748.IsAbsExistsPred162)
    (b : IsAbsExistsPred278) : IsFinrankExistsPred144 :=
  have core_arithmetic_eq_lem_10620 := core_arithmetic_eq_lem_508 E val_fld_146 core_arithmetic_eq_lem_22042 matrix_linear_iff_lem_274
  matrix_linear_eq_lem_10256 E g2 h0 (matrix_linear_eq_lem_13130 E val_fld_146 (matrix_linear_eq_lem_1846 E)) (matrix_linear_eq_lem_9342 E (matrix_linear_eq_lem_7758 E) (matrix_linear_iff_of_submodule_lem_24 E.fr.val_fld_5668) (matrix_linear_eq_lem_7810 E) (CoreArithmeticInjNs.core_arithmetic_eq_lem_5288 E)) core_arithmetic_eq_lem_10620
    (matrix_linear_eq_lem_13982 val_fld_3294 val_fld_146 E card_le_lem_756 matrix_linear_iff_lem_274 core_arithmetic_eq_lem_10620 (MatrixLinearNs1842.G.artin_galois_eq_lem_4548 ⟨E.fr.val_fld_5668, E.fr.hL2, E.artin_galois_le_lem_818.1, E.artin_galois_le_lem_818.2.1, E.artin_galois_le_lem_818.2.2.1, E.artin_galois_le_lem_818.2.2.2.1,
      E.artin_galois_le_lem_818.2.2.2.2.1, E.artin_galois_le_lem_818.2.2.2.2.2.1, val_fld_3294, val_fld_146⟩ E.fr.val_fld_1586))
    (CoreArithmeticInjNs.complexAnalyticDef E h0 h1 matrix_linear_eventually_of_submodule_lem_4 (MatrixLinearNs1842.K.combinatorics_graph_eq_lem_5832 E tr IsMatrixSumEqPred2) (MatrixLinearNs1842.K.combinatorics_graph_eq_lem_2442 E) (MatrixLinearNs1842.K.combinatorics_graph_eq_lem_1826 E)) (AbelianHeightsNs384.artin_galois_eq_lem_6812 E h0 h1 (matrix_linear_eq_lem_7758 E) core_arithmetic_eq_lem_10620 b)
    (matrix_linear_eq_lem_5356 E val_fld_3294 val_fld_146 matrix_linear_iff_lem_274 core_arithmetic_eq_lem_10620)
end OptimalSubvarieties.MatrixLinearNs1698
