module
public import Proofs.MatrixLinear.SharpFormSize
import Proofs.CoreArithmetic.SharpFormCoreArithmeticEqPart3
import Proofs.PolynomialRings.SharpFormMvpolyPoly116
import Proofs.ArtinGalois.SharpFormArtinGaloisEq
import Proofs.CoreArithmetic.SharpFormCoreArithmeticEqPart4
import Proofs.PolynomialRings.SharpFormMvpolyPolyEqPart2
import Proofs.PolynomialRings.SharpFormMvpolyPoly194
import Proofs.PolynomialRings.SharpFormMvpolyPolyMvpoly
import Proofs.PolynomialRings.SharpFormDerivEqMvpoly
import Proofs.PolynomialRings.SharpFormMvpolyPolyEqPart3
import Proofs.PolynomialRings.SharpFormPolynomialRingsLePart3
import Proofs.PolynomialRings.SharpFormPolynomialRingsLe

@[expose] public section

namespace Arithmetic2.V.SharpForm

theorem core_arithmetic_eq_lem_25154 : IsMatrixLinearEqPred1734 := by
  intro h_step_hyp_15928 h_step_hyp_25892 F _ _ 𝒢 a X L
  have matrix_linear_eq_lem_5150 := artin_galois_eq_lem_3918 h_step_hyp_15928
  have matrix_linear_eq_of_mvpoly_poly_lem_444 := core_arithmetic_eq_lem_11020 h_step_hyp_25892
  refine ⟨fun X' L' f h₁ h₂ h₃ hf ↦ core_arithmetic_eq_lem_1766 F 𝒢 X L X' L' f h₁ h₂ h₃ hf,
    fun hX ↦ polynomial_rings_eq_lem_5772 F 𝒢 X L hX, matrix_linear_eq_lem_5150 F 𝒢,
    fun ι _ y P h₁ h₂ h₃ h₄ h₅ h₆ ↦ matrix_linear_eq_of_mvpoly_poly_lem_444 F 𝒢 a X L ι y P h₁ h₂ h₃ h₄ h₅ h₆, ?_,
    fun f v h₁ h₂ h₃ ↦ polynomial_rings_eq_lem_3292 core_arithmetic_eq_lem_1766 polynomial_rings_eq_lem_5772 matrix_linear_eq_lem_5150 matrix_linear_eq_of_mvpoly_poly_lem_444 polynomial_rings_eq_lem_920
      polynomial_rings_eq_lem_6796 polynomial_rings_eq_lem_3304 polynomial_rings_eq_lem_2730 F 𝒢 a X L f v h₁ h₂ h₃, ?_⟩
  · intro f hR hf
    have hX : 1 ≤ X := le_trans (by norm_num) hR.2.2.1
    have coeff_ne_zero_of_val_lem := polynomial_rings_eq_lem_920 F 𝒢 a X L f hR hf
    exact ⟨coeff_ne_zero_of_val_lem, polynomial_rings_eq_lem_6796 F 𝒢 X L f hX hf coeff_ne_zero_of_val_lem⟩
  · intro L' J hD
    refine ⟨(polynomial_rings_eq_lem_6498 F 𝒢 a X L L' J hD).1, fun a₁ L₁ L₁' h₁ h₂ h₃ ↦
      ⟨fun h₄ ↦ (polynomial_rings_eq_lem_6498 F 𝒢 a X L L' J hD).2 a₁ L₁ L₁' h₁ h₂ h₃ h₄,
        fun k hk ↦ (polynomial_rings_eq_lem_972 F 𝒢 a X L L' J hD a₁ L₁ k h₁ h₂).1 hk,
        fun k hk ↦ (polynomial_rings_eq_lem_972 F 𝒢 a X L L' J hD a₁ L₁ k h₁ h₂).2 hk⟩⟩

end Arithmetic2.V.SharpForm
