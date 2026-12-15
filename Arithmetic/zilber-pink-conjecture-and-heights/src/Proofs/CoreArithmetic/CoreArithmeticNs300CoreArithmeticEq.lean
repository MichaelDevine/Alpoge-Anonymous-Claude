import Proofs.MatrixLinear.CoreArithmeticNs300MatrixLinearMvpoly
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.CombinatoricsGraph.QLogHeightEq
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs300CoreArithmeticNs694
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs300
open Matrix Finset PureShimura.L
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 IsPolynomialRingsNeZeroPred CoreArithmeticNs4008 Pair IsMatrixMatrixExistsPred24 IsMatrixPrimeNormExistsPred4 WittSubspaceNs304)
open CoreArithmeticNs3740 (matrixMatrixDef_106 MatrixLinearNs974 ArtinGaloisNs2300 MatrixStruct80 polynomial_rings_eq_of_matrix_lem_166 matrix_linear_eq_lem_5424 ConvexMeasureCellNs6 CoreArithmeticNs466)
open CoreArithmeticNs3740.A MatrixLinearNs1676 MatrixLinearNs1676.MatrixLinearNs2072
open MatrixLinearNs1676.CoreArithmeticNs170 hiding M
set_option maxHeartbeats 1000000 in
theorem core_arithmetic_eq_lem_10326 (pos : MatrixStruct18) (ld : MatrixLinearNs1964) : CoreArithmeticNs694 := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d σ₀ cut σ₁ complexAnalyticDef_42 hc U n => .up (.abelianHeightsDef_120 (j := 23) (matrix_linear_eq_lem_7656 pos (MatrixLinearNs1964.core_arithmetic_eq_lem_15082 ld) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d σ₀ cut σ₁ complexAnalyticDef_42 hc U n)
  fun R b ⟨⟨⟨⟨s1, _⟩, _⟩, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, _, val_mem_lem_44, _⟩, _, p1, _, p2, ⟨u1, _, l, Ψ, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩, linear_recurrence_exists_of_matrix_lem_4⟩ => matrix_linear_eq_lem_13472 PureShimuraBounds.B.ArtinGaloisNs1354.Q.matrix_linear_prop_of_mvpoly_poly_lem_16 pos (MatrixLinearNs1964.core_arithmetic_eq_lem_15082 ld) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n R b linear_recurrence_exists_of_matrix_lem_4 witt_subspace_eq_lem_3180
    (PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs632.idealIdealDef s1).1 (fun k => PureShimuraBounds.CoreArithmeticNs3752.artin_galois_iff_of_matrix_lem.1 (witt_subspace_le_lem_560 k)) (PureShimuraBounds.CoreArithmeticNs3752.artin_galois_iff_of_matrix_lem.1 val_mem_lem_44) (PureShimuraBounds.CoreArithmeticNs3752.artin_galois_iff_of_matrix_lem.1 p1) (PureShimuraBounds.CoreArithmeticNs3752.artin_galois_iff_of_matrix_lem.1 p2) d σ₀ cut σ₁ complexAnalyticDef_42 hc
    ⟨U, PureShimuraBounds.CoreArithmeticNs3752.artin_galois_iff_of_matrix_lem.1 u1, Ψ, fun i j => PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs632.polynomial_rings_eq_lem_1320 (core_arithmetic_eq_lem_20322 i j) l, wittMvpolyPolyDef_84⟩)
end PureShimura.CoreArithmeticNs300
