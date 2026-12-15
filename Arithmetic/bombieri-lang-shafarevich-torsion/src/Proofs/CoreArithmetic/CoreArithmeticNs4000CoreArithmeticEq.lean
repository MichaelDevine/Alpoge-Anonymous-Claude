import Proofs.PolynomialRings.CoreArithmeticNs4000PolynomialRingsExists
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart5
import Proofs.CoreArithmetic.MatrixLinearNs2372AbsLtPred14
set_option autoImplicit false

namespace MatrixLinearNs2372.CoreArithmeticNs4000

theorem core_arithmetic_eq_lem_20006 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (hB : IsConvexMeasureEqPred2) (hC : IsCoreArithmeticExistsPred100) : IsArtinGaloisExistsPred268 := polynomial_rings_eq_lem_2960 l1 sqrtNormIntegralDef hB hC
theorem core_arithmetic_eq_lem_5654 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) : IsArtinGaloisExistsPred196 := core_arithmetic_eq_lem_14802 l1 sqrtNormIntegralDef
theorem core_arithmetic_eq_lem_24448 (l1 : coefficientNorm) : IsArtinGaloisExistsPred34 := core_arithmetic_eq_lem_11216 l1
theorem core_arithmetic_eq_lem_24036 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) : IsArtinGaloisMemPred24 := core_arithmetic_eq_lem_4188 l1 sqrtNormIntegralDef
theorem core_arithmetic_eq_lem_16564 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (h : IsArtinGaloisExistsPred268) : IsMatrixLinearExistsPred92 := fun _ _ τ τ' u hm N hN τ₁ h₁ =>
  polynomial_rings_exists_lem_482 l1 sqrtNormIntegralDef h τ τ' u hm N hN τ₁ h₁
theorem core_arithmetic_eq_lem_1794 : IsSumLePred106 := fun _ => ⟨core_arithmetic_eq_lem_23850, polynomial_rings_le_lem_1698⟩

end MatrixLinearNs2372.CoreArithmeticNs4000
