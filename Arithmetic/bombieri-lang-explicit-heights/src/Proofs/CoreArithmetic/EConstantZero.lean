import Proofs.PolynomialRings.EAuxiliaryConstant
import Proofs.WittSubspace.Arithmetic2DiscrLogAbs
import Proofs.WittSubspace.FLogNorm
import Proofs.CoreArithmetic.ConstantFamilyCoreArithmetic800
import Proofs.CoreArithmetic.CoreArithmeticNs156CoreArithmetic2210

namespace Arithmetic2.E
open WittSubspaceNs70

def constantZero : ℕ → ℕ := derivativeConstant ConstantFamily.comparisonConstantDiagonal auxiliaryConstant
def PolynomialRingsNs498 : ℕ → ℕ → ℕ := polynomialRingsDef_700 constantZero blockSize F.wittSubspaceDef_370 CoreArithmeticNs156.coreArithmeticDef_32 CoreArithmeticNs156.coreArithmeticDef_260 CoreArithmeticNs156.coreArithmeticDef_2392
def CoreArithmeticNs98 : ℕ → ℕ := polynomialRingsDef_1038 PolynomialRingsNs498

def IsCoreArithmeticEqPred2950 : Prop := IsMvpolyPolyCardExistsPred34 CoreArithmeticNs156.coreArithmeticDef_32 CoreArithmeticNs156.coreArithmeticDef_260 CoreArithmeticNs156.coreArithmeticDef_2392

section
variable (hD : PrimeCardZmodStruct ConstantFamily.comparisonConstantDiagonal) (hP : IsPolynomialRingsLePred122 auxiliaryConstant) (h₁ : IsPolynomialRingsEqPred398) (h₂ : IsPolynomialRingsEqPred498) (h₃ : WittSubspaceNs908) (hO : IsCardLePred122 blockSize)
  (hF : IsFinrankLePred54 F.wittSubspaceDef_370) (hA : MvpolyPolyPrimeStruct16) (hc : IsCoreArithmeticEqPred2950)
include hD hP h₁ h₂ h₃ hO hF hA hc

theorem core_arithmetic_eq_lem_14968 (d n : ℕ) : AbcStatement.ArtinGaloisNs1958 d (1 / (n + 1)) (PolynomialRingsNs498 d n) :=
  polynomial_rings_prop_lem_746 (polynomial_rings_prop_lem_572 hD hP h₁ h₂ h₃) hO hF hA hc d n

theorem computable_eq_lem_1220 (hN : IsCoreArithmeticLePred302) (n : ℕ) : AbcStatement.NaturalInequalityAt (1 / (n + 1)) (CoreArithmeticNs98 n) :=
  hN n _ (core_arithmetic_eq_lem_14968 hD hP h₁ h₂ h₃ hO hF hA hc 1 n)

theorem core_arithmetic_prop_of_computable_lem_32 (cont_deriv_norm_eq_lem_4 : Computable ConstantFamily.comparisonConstantDiagonal) (artinGaloisDef_92 : IsComputableEqPred52) (h_mem_hyp_3274 : Computable blockSize) (cF : Computable₂ F.wittSubspaceDef_370)
    (cm : Computable CoreArithmeticNs156.coreArithmeticDef_260) (coreArithmeticDef_926 : Computable CoreArithmeticNs156.coreArithmeticDef_2392) (hN : IsCoreArithmeticLePred302) : AbcStatement.IsComputableExistsPred148 ∧ AbcStatement.IsComputableExistsPred136 :=
  have coreArithmeticDef_2748 : Computable₂ PolynomialRingsNs498 := computable_prop_lem_136 _ (artinGaloisDef_92.2 _ _ cont_deriv_norm_eq_lem_4 artinGaloisDef_92.1) h_mem_hyp_3274 cF cm coreArithmeticDef_926
  ⟨⟨PolynomialRingsNs498, coreArithmeticDef_2748, core_arithmetic_eq_lem_14968 hD hP h₁ h₂ h₃ hO hF hA hc⟩, CoreArithmeticNs98, computable_eq_lem_224 coreArithmeticDef_2748, computable_eq_lem_1220 hD hP h₁ h₂ h₃ hO hF hA hc hN⟩
end

end Arithmetic2.E
