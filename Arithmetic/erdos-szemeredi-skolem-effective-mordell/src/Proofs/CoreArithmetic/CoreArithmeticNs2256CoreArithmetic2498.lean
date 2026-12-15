import Proofs.CoreArithmetic.AbelianHeightsCoreArithmetic132
import Proofs.CoreArithmetic.Arithmetic2CoreArithmeticEqPart3
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart6
import Proofs.MatrixLinear.AbelianHeightsNormEq238

namespace Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256

open Arithmetic2.AbelianHeights CoreArithmeticNs2522

def coreArithmeticDef_2498 (M₀ : ℕ → ℕ) : ℕ → ℕ → ℕ := abelianHeightsDef_784 (fun g n => 4 * coreArithmeticDef_270 g (n + 1)) (fun _ => 4) M₀

def coreArithmeticDef_2018 (S G G₁ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  abelianHeightsDef_794 (fun g n M d => coreArithmeticDef_2536 g M (n + 1) * d)
    (polynomialRingsDef_734 S coreArithmeticDef_232 (coreArithmeticDef_1974 E.constantZero G G₁ G))

theorem core_arithmetic_prop_lem_566 {M₀ S G G₁ : ℕ → ℕ} (hS : ArtinGaloisNs1256.MvpolyPolyCardStruct G) (hG : ArtinGaloisNs1256.IsMvpolyPolyMatrixExistsPred G)
    (hC : CurveReduction.EffectiveForm.IsArtinGaloisExistsPred468 G₁) (h : IsPolynomialRingsExistsPred398 S M₀) : IsLogHeightDiscrFinrankLePred2 (coreArithmeticDef_2498 M₀) (coreArithmeticDef_2018 S G G₁) :=
  core_arithmetic_prop_lem_2956 core_arithmetic_eq_lem_1372 hS hG hC h core_arithmetic_eq_lem_14594 core_arithmetic_eq_lem_13654 matrix_linear_lt_lem_382

attribute [local irreducible] Computable coreArithmeticDef_2536 coreArithmeticDef_270 in
theorem computable_eq_lem_832 (h : IsComputableExistsPred126) : IsComputableExistsPred2 :=
  have hB : Computable E.constantZero := E.CoreArithmeticNs190.core_arithmetic_eq_lem_9188.2 _ _ E.ConstantFamily.computable_eq_lem_1272 E.CoreArithmeticNs190.core_arithmetic_eq_lem_9188.1
  core_arithmetic_prop_of_computable_lem_18 E.constantZero hB core_arithmetic_eq_lem_1372 h (M₁ := fun g n => 4 * coreArithmeticDef_270 g (n + 1))
    (C₁ := fun g n M d => coreArithmeticDef_2536 g M (n + 1) * d) (M₂ := fun _ => 4) computable_eq_lem_602
    core_arithmetic_eq_of_computable_lem_98 (.const 4) core_arithmetic_eq_lem_14594 core_arithmetic_eq_lem_13654 matrix_linear_lt_lem_382

end Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256
