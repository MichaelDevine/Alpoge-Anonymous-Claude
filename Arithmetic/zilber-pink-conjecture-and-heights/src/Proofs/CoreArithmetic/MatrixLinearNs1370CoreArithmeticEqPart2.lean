import Proofs.MatrixLinear.MatrixLinearNs1370CoreArithmeticEq
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.CoreArithmetic.MatrixLinearNs1370CoreArithmeticEq
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearPred2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs1370
open Matrix NormedSpace CoreArithmeticNs170 PureShimura.L PureShimura.MatrixLinearNs826.MatrixLinearNs1796 Module
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 IsPolynomialRingsNeZeroPred CoreArithmeticNs4008 Pair IsMatrixPrimeNormExistsPred4 WittSubspaceNs304)
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8 ArtinGaloisNs2300)
open CoreArithmeticNs3740.A
open MatrixLinearNs150 (tensorKronecker abs_sum_iff_lem_2 finrank_eq_lem_188 mvpolyPolyDef_42 absDef_436 matrix_linear_mem_lem_556 matrix_linear_mem_lem_2152)
section
variable {m m₀ : ℕ} {𝔅 : Subalgebra ℚ (CoreArithmeticNs1920 m₀ ℚ)} (κ : 𝔅 →ₐ[ℚ] CoreArithmeticNs1920 m ℚ) (a P : CoreArithmeticNs1920 m ℝ) {x : CoreArithmeticNs1920 m₀ ℝ} {y : CoreArithmeticNs1920 m ℝ}
variable {κ a P}
end
variable {D : PolynomialRingsNs280} {m : ℕ} {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a : CoreArithmeticNs1920 m ℚ} {z : CoreArithmeticNs1920 m ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {e : Fin 2 → CoreArithmeticNs1920 m ℚ} {y : IsPolynomialRingsEqPred490 D.n ℝ}
theorem core_arithmetic_eq_lem_23172 (pos : MatrixStruct18) : MatrixLinearNs1032 := core_arithmetic_eq_lem_22616 pos
end PureShimura.MatrixLinearNs1676.MatrixLinearNs1370
