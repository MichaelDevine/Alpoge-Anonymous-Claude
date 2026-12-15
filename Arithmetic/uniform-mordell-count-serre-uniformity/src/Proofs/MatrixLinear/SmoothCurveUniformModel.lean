import Proofs.CoreArithmetic.CurveBoundsStrongBound
import Proofs.ArtinGalois.SmoothCurveArtinGaloisExists

namespace Arithmetic2.SmoothCurve
open Corollaries.Curves Module NumberField Polynomial

def UniformModel (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F), 2 ≤ C.genus →
  G C.genus < ENat.card C.CoreArithmeticNs62 → ∃ (P : F[X][X]) (t y : C.field), IsModel P t y ∧ Corollaries.Curves.DegreeLe P (G C.genus) ∧
    height_2 P ≤ G (C.genus + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem CMFieldProperties.core_arithmetic_eq_lem_7248 (w : CMFieldProperties) {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) : MatrixLinearNs232 F C.field ∧
    C.genus = Corollaries.Curves.genus F C.field ∧ ENat.card C.CoreArithmeticNs62 = (points_2 F C.field).encard := by
  obtain ⟨h, forms, -, e, -⟩ := w F C
  exact ⟨h, congrArg (fun N : Submodule F _ => finrank F N) forms, ENat.card_congr e⟩

theorem matrix_linear_eq_lem_6168 (w : CMFieldProperties) {G : ℕ → ℕ} (h : FinrankNcardStruct2 G) : UniformPoints G := fun F _ _ C two => by
  obtain ⟨polynomial_rings_mem_of_has_deriv_deriv_lem, gen, card⟩ := w.core_arithmetic_eq_lem_7248 C
  rw [gen] at two ⊢
  exact card ▸ h F _ polynomial_rings_mem_of_has_deriv_deriv_lem two

theorem matrix_linear_eq_lem_4766 (w : CMFieldProperties) {G : ℕ → ℕ} (h : DiscrFinrankLogStruct32 G) : UniformModel G := fun F _ _ C two many => by
  obtain ⟨polynomial_rings_mem_of_has_deriv_deriv_lem, gen, card⟩ := w.core_arithmetic_eq_lem_7248 C
  rw [gen] at two many ⊢
  exact h F _ polynomial_rings_mem_of_has_deriv_deriv_lem two (card ▸ many)

end Arithmetic2.SmoothCurve
