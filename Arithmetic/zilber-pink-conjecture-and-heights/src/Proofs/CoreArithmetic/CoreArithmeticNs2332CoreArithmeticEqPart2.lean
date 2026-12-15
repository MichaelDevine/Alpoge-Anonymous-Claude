import Proofs.PolynomialRings.CoreArithmeticNs2332AbsLeMatrix
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearEqPart3
import Proofs.CoreArithmetic.MatrixLinearNs1676CoreArithmeticNs2320
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
open Matrix Complex PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A
open W (CoreArithmeticNs4008 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 coreArithmeticDef_224 CoreArithmeticNs40 Int)
open CombinatoricsGraphNs1064 (IsDiffAbsExistsPred IsAbsPropPred2 AbelianHeightsNs112)
open CombinatoricsGraphNs1064.P (mvpoly_poly_coeff_le_lem_62)
open N (MatrixLinearNs34 IsTensorLiouvilleMemPred2)
open Z.PolynomialRingsNs1000 (det_eq_lem_310 det_eq_lem_268 combinatorics_graph_eq_lem_684)
variable {H D : PolynomialRingsNs280} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {N X : ℕ}
variable (s' : IsPolynomialRingsNeZeroPred H) (s : IsPolynomialRingsNeZeroPred D) (b : IsMatrixPrimeNormExistsPred4 H D φ N X)
include s' s b
omit s' s b
variable (cn : IsDiffAbsExistsPred) (k : ArtinGaloisStruct496) (sum_eq_lem_2258 : IsCoprimeMemPred4) (red : IsArtinGaloisExistsPred504) (IsProdLePred14 : F.IsAbsLtPred10) (h_step_hyp_5834 : CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8) (bp : CombinatoricsGraphNs1064.IsTensorLiouvilleExistsPred30) (sl : CombinatoricsGraphNs1064.IsSumEventuallyPred) (coreArithmeticDef_1672 : CombinatoricsGraphNs1064.IsAnalyticCompactExpExistsPred)
  (fg : IsNormExistsPred60) (schemes_curves_eq_of_prime_lem_6 : CoreArithmeticNs2320)
include cn k sum_eq_lem_2258 red IsProdLePred14 h_step_hyp_5834 bp sl coreArithmeticDef_1672 fg schemes_curves_eq_of_prime_lem_6
theorem core_arithmetic_eq_lem_4560 : MatrixLinearNs1006 := fun n => (schemes_curves_eq_of_prime_lem_6 n).core_arithmetic_eq_lem_240 fun _ l D H φ N a s s' b d => by
  obtain ⟨q, q0, witt_subspace_eq_lem_336, t⟩ := l D H φ N a s s' b d
  obtain ⟨j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064⟩ := polynomial_rings_exists_of_matrix_lem_10 cn k sum_eq_lem_2258 red IsProdLePred14 h_step_hyp_5834 bp sl coreArithmeticDef_1672 fg schemes_curves_eq_of_prime_lem_6 D H φ N N s s' b
  exact ⟨q, j, q0, witt_subspace_eq_lem_336, core_arithmetic_eq_lem_9840, mvpolyPolyDef_950, fun M w f F => prop_fld_68 _ _ w f (dvd_mul_right 3 M) (t M) (PolynomialRingsNs1568.K.witt_subspace_eq_lem_1516 F (dvd_mul_left _ _)), prop_fld_1064⟩
end PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332
