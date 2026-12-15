module
public import Proofs.MatrixLinear.CurveReductionHelpersMatrixLinearHelpers
public import Proofs.MatrixLinear.CurveReductionDescentMatrixLinearEq

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

theorem core_arithmetic_eq_lem_5688 {Ω : Type} (F : Ω → Type) [∀ o, Field (F o)] [∀ o, NumberField (F o)] (H : Ω → ℝ)
    (k : Ω → Type) [∀ o, Field (k o)] [∀ o, Algebra (F o) (k o)] :
    MatrixLinearHelpersNs fun o => (algebraMap (F o) (k o)).comp (PolynomialRingsNs822.value_2 (F := F) (H := H) o) := by
  refine ⟨fun b hb => ?_, fun m n _ _ M b h => ?_, fun m n _ _ M c γ _ l hγ hl => ?_⟩
  · apply Subtype.ext
    funext o
    have := hb o
    rw [RingHom.comp_apply, map_eq_zero] at this
    exact this.trans (map_zero (PolynomialRingsNs822.value_2 (F := F) (H := H) o)).symm
  · exact PolynomialRingsNs822.matrix_linear_eq_of_matrix_lem_276 M b k h
  · exact PolynomialRingsNs822.matrix_linear_ne_zero_of_matrix_card_lem M k c γ hγ l hl

end Arithmetic2.CurveReduction
