module
public import Proofs.PolynomialRings.PolynomialRingsNs518PolynomialRingsNs1416
public import Proofs.MatrixLinear.PolynomialRingsNs518TotDegEq

@[expose] public section

noncomputable section

namespace Arithmetic2.PolynomialRingsNs518

theorem core_arithmetic_lt_lem_578 : PrimeStruct118 := fun F _ δ f =>
  matrix_linear_ne_zero_lem_522 F (f.form 0) (f.form 1) δ δ (f.homogeneous 0) (f.homogeneous 1)
    fun x h₀ h₁ => f.coprime x fun e => by fin_cases e <;> assumption

end Arithmetic2.PolynomialRingsNs518
