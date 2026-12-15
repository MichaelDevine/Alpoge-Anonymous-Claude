import Proofs.LinearRecurrence.BLinearRecurrenceExists
import Proofs.ArtinGalois.ArtinGaloisNs1758CardAbsLe
import Proofs.ArtinGalois.ArtinGaloisNs1758ProdLt54
import Proofs.ArtinGalois.ArtinGaloisNs1758ArtinGaloisEq
import Proofs.MatrixLinear.CoreArithmeticNs1426AbelianHeightsLe
import Proofs.LinearRecurrence.CoreArithmeticNs1426NormAbsLe
import Proofs.MatrixLinear.ArtinGaloisNs678ArtinGalois222
import Proofs.ArtinGalois.ArtinGaloisNs678ArtinGaloisExists
import Proofs.ArtinGalois.ArtinGaloisNs896ArtinGaloisEq
import Proofs.PolynomialRings.ArtinGaloisNs896PolynomialRingsEq
import Proofs.ArtinGalois.BTensorLiouvilleLe
import Proofs.MatrixLinear.BAbs12
import Proofs.CoreArithmetic.ArtinGaloisNs896CoreArithmeticEq
import Proofs.LinearRecurrence.ArtinGaloisNs896LinearRecurrenceMem
import Proofs.PolynomialRings.ArtinGaloisNs896MatrixAbsMatrix
import Proofs.MatrixLinear.ArtinGaloisNs896NormExistsSubmodule
import Proofs.MatrixLinear.ArtinGaloisNs896CanonMatrixZmodIff
import Proofs.LinearRecurrence.WittSubspaceNs1172MatrixDetSeparable
import Proofs.CombinatoricsGraph.ArtinGaloisNs896CoeffExists94
import Proofs.LinearRecurrence.MatrixLinearNs462FinrankExistsCard
import Proofs.LinearRecurrence.ArtinGaloisNs896LinearRecurrenceEq
import Proofs.LinearRecurrence.ArtinGaloisNs896FinrankMatrixLe
import Proofs.ArtinGalois.WittSubspaceNs1172SumExists6
import Proofs.ArtinGalois.ArtinGaloisNs896MatAbsMem278
import Proofs.MatrixLinear.ArtinGaloisNs896GenSubmoduleMatrixIff
import Proofs.LinearRecurrence.ArtinGaloisNs896LinearRecurrenceNs16
import Proofs.MatrixLinear.ArtinGaloisNs678MatrixLinearEq
import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearMem
import Proofs.LinearRecurrence.WittSubspaceNs1172MatrixLinearEq
import Proofs.MatrixLinear.WittSubspaceNs1172SumEqMatrix
import Proofs.WittSubspace.APolynomialRingsEq
import Proofs.LinearRecurrence.ADerivNormIntegral
import Proofs.PolynomialRings.PolynomialRingsNs402SubmoduleMatrixDet
import Proofs.WittSubspace.PolynomialRingsNs606Prime44
import Proofs.MatrixLinear.PolynomialRingsNs402CoreArithmeticNs1746
import Proofs.MatrixLinear.EFinrankExistsCard

set_option autoImplicit false
namespace PureShimura.PolynomialRingsNs606.CoreArithmeticNs186
open ArtinGaloisNs896
theorem core_arithmetic_prop_lem_2490 (_ : F.CanonicalHeights) (_ : F.MatrixLinearNs992) (_ : F.PolynomialRingsNs1912) (_ : F.PolynomialRingsNs2336) (_ : IsArtinGaloisExistsPred504) (_ : IsAbsExistsPred70) (_ : MatrixLinearNs806.IsMatrixLinearExistsPred296) (p : ArtinGaloisNs1064.IsValIffPred16) (d : MatrixLinearNs2372.ComplexAnalyticNs108.IsTotDegExistsPred4) (r : MatrixLinearNs2372.ComplexAnalyticNs108.IsDiscrPrimeValExistsPred)
    {S : WittSubspaceNs1120} (x : Ext S) (_ : IsPrimeMemPred6 S) (_ : IsLinearRecurrenceLePred2) : ArtinGaloisNs1956 S ∧ IsSubmoduleMatrixSumExistsPred S := by
  have := x.ar.2.2.1
  have := polynomial_rings_eq_lem_5314; have := B.polynomial_rings_eventually_lem_80; have := B.core_arithmetic_le_lem_4662; have := core_arithmetic_eq_lem_16654; have := linear_recurrence_eq_lem_364; have := matrix_linear_eq_lem_12424; have := matrix_linear_eq_lem_9598
  have := linear_recurrence_eq_lem_692; have := linear_recurrence_eq_lem_86; have := linear_recurrence_eq_lem_944; have := A.poly_mem_lem_26; have := A.witt_subspace_eq_lem_654; have := A.artin_galois_exists_lem_670; have := A.finrank_abs_eq_lem_8; have := WittSubspaceNs1172.core_arithmetic_eq_lem_8278
  have := WittSubspaceNs1172.inj_exists_lem_44; have := PolynomialRingsNs402.poly_exists_lem_4; have := PolynomialRingsNs402.polynomial_rings_eq_lem_3050; have := artin_galois_eq_lem_3230; have := CoreArithmeticNs2568.PolynomialRingsNs402.artin_galois_eq_lem_918; have := CoreArithmeticNs2568.PolynomialRingsNs402.artin_galois_exists_lem_598; have := E.finrank_exists_of_card_abs_lem; have := combinatorics_graph_eq_lem_4676
  have c : E.PolynomialRingsMapsNs → FinrankSubmoduleStruct2 := fun c => artin_galois_eq_lem_9308 c p d r
  have : E.PolynomialRingsMapsNs → IsPrimeExistsPred34 := fun h => CombinatoricsGraphNs618.artin_galois_eq_lem_1438 linear_recurrence_eq_lem_944 (c h) polynomial_rings_eq_lem_5314 B.polynomial_rings_eventually_lem_80
  have : MvpolyPolyMatrixStruct6 := by apply matrix_eq_lem_1504 <;> with_reducible assumption
  have : IsAbsMemPred40 := by apply IsMatrixLinearEqPred868 <;> with_reducible assumption
  have : PolynomialRingsNs1888 := by apply IsMatrixLinearEqPred454 <;> with_reducible assumption
  have : IsSeparableExistsPred12 := by apply WittSubspaceNs1172.ideal_mem_of_mvpoly_poly_lem_26 <;> with_reducible assumption
  have : combinatoricsGraphDef_604 := by apply MatrixLinearNs462.core_arithmetic_eq_lem_246 <;> with_reducible assumption
  have : ArtinGaloisNs896.IsMvpolyPolyExistsPred266 := by apply WittSubspaceNs1172.prod_mem_of_submodule_lem_12 <;> with_reducible assumption
  have : IsSeparableLePred2 := by apply WittSubspaceNs1172.linear_recurrence_eq_lem_20 <;> with_reducible assumption
  have : IsArtinGaloisEqPred928 := by apply WittSubspaceNs1172.linear_recurrence_eq_lem_148 <;> with_reducible assumption
  have : MatrixStruct20 := by apply WittSubspaceNs1172.matrix_linear_iff_of_submodule_lem_24 <;> with_reducible assumption
  have : IsArtinGaloisExistsPred580 := by apply ArtinGaloisNs678.matrix_linear_eq_lem_376 <;> with_reducible assumption
  have : IsDetNormExistsPred := by apply CoreArithmeticNs1426.linear_recurrence_lt_lem_22 <;> with_reducible assumption
  have : Ext S → IsPrimeLePred96 S := by apply B.artin_galois_eq_lem_6664 <;> with_reducible assumption
  have : IsArtinGaloisEqPred120 S := by apply B.artin_galois_eq_lem_918 <;> with_reducible assumption
  have : IsArtinGaloisEqPred482 S := by apply B.linear_recurrence_prop_lem_128 <;> with_reducible assumption
  have : IsPolynomialRingsEqPred156 S := by apply ArtinGaloisNs1758.artin_galois_eq_lem_8370 <;> with_reducible assumption
  have : IsConvexMeasureEqPred46 S := by apply CoreArithmeticNs1426.abelian_heights_le_lem_94 <;> with_reducible assumption
  have : IsArtinGaloisEqPred2160 S := by apply ArtinGaloisNs678.matrix_linear_eq_lem_13264 <;> with_reducible assumption
  have : IsArtinGaloisEqPred18 S := by apply ArtinGaloisNs678.artin_galois_exists_lem_598 <;> with_reducible assumption
  have : IsArtinGaloisEqPred2042 S := by apply ArtinGaloisNs1758.core_arithmetic_eq_zero_lem_8 <;> with_reducible assumption
  have : ArtinGaloisNs896.IsMatrixLinearEqPred698 S := by apply ArtinGaloisNs1758.matrixDef_4 <;> with_reducible assumption
  have : ArtinGaloisNs896.IsLinearRecurrenceEqPred98 S := by apply ArtinGaloisNs1758.core_arithmetic_prop_lem_2490 <;> with_reducible assumption
  apply core_arithmetic_eq_lem_224 S <;> with_reducible assumption
end PureShimura.PolynomialRingsNs606.CoreArithmeticNs186
