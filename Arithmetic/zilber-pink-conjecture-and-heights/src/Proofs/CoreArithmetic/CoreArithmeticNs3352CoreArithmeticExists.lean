import Proofs.CoreArithmetic.CoreArithmeticNs3352CoreArithmetic186
import Proofs.MatrixLinear.BLogPrimeSum
import Proofs.ArtinGalois.CoreArithmeticNs1734MatrixMem252
import Proofs.PolynomialRings.SchemesCurvesNs592PolynomialRingsNs62
import Proofs.ArtinGalois.TensorLiouvilleNs180CoeffSumMem

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3352
open Matrix PureShimura PureShimura.CoreArithmeticNs1734 PureShimuraBounds.ArtinGaloisNs2270
open PureShimura.CoreArithmeticNs1734.B (U)
def IsCoreArithmeticExistsPred58 : Prop := ∀ R (a : ℂ), ContainsSpecialLinear R → PolynomialRingsNs410 R a → ∃ c ≤ A 9 R, IsMvpolyPolyCardExistsPred10 (ArtinGaloisNs1838.SchemesCurvesNs592.PolynomialRingsStruct346 (a := a)) c
def IsFinrankExistsPred78 : Prop := ∀ R (a : ℂ), ContainsSpecialLinear R → PolynomialRingsNs410 R a → ∃ c ≤ A 9 R, IsMvpolyPolyCardExistsPred10 (B.prime_norm_exists_lem (a := a)) c
def IsPrimeExistsPred194 : Prop := ∀ R (a b : ℂ), ContainsSpecialLinear R → PolynomialRingsNs410 R a → PolynomialRingsNs410 R b → ∃ z : ℂ, PolynomialRingsNs410 (A 9 R) z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ a = a ∧ σ b = b
def IsCoreArithmeticEqPred2760 : Prop := ∀ R (a : ℂ), PolynomialRingsNs410 R a → ∀ σ : ℂ ≃+* ℂ, TensorLiouvilleNs180.ConvexMeasureConeNs2 (.adjoin ℚ {a}) (σ ^ R.factorial)
def IsDetLePred : Prop := ∀ R n (P : CoreArithmeticNs1920 n ℂ), ContainsSpecialLinear R → n ≤ R → (∀ i j, PolynomialRingsNs410 R (P i j)) → PolynomialRingsNs410 (A 9 R) P.det⁻¹ ∧ ∀ i j, PolynomialRingsNs410 (A 9 R) (P⁻¹ i j)

end PureShimuraBounds.CoreArithmeticNs3352
