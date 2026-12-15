import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearProducts

set_option autoImplicit false
namespace PureShimura.MatrixLinearNs1676
open W (IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 coreArithmeticDef_224 CoreArithmeticNs40 Int)
def IsCoreArithmeticExistsPred442 : Prop := ∀ (D D' : PolynomialRingsNs280) p (N X : ℕ), IsPolynomialRingsNeZeroPred D → IsPolynomialRingsNeZeroPred D' → IsMatrixPrimeNormExistsPred4 D' D p N X → ∃ j : IsPolynomialRingsEqPred490 D'.n ℝ → ℂ, D'.ComplexAnalyticNs154 j ∧
  (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M', ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, CoreArithmeticNs3740.matrixMatrixDef_106 γ * p = p * CoreArithmeticNs3740.matrixMatrixDef_106 γ') → D.ArtinGaloisNs1316 M w f →
    D'.ArtinGaloisNs1316 M' (D.n / D'.n * w) fun y => j y ^ w * f (coreArithmeticDef_224 p y)) ∧ ∀ M w r (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) Δ M' k f, CoreArithmeticNs40 D M w z Δ →
      0 < M' → D'.ArtinGaloisNs1316 M' (D.n / D'.n * w * k) f → Int D'.X Set.univ k f fun y => j y ^ w • z (coreArithmeticDef_224 p y)
end PureShimura.MatrixLinearNs1676
