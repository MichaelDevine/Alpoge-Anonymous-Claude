import Proofs.CoreArithmetic.CoreArithmeticNs258CoreArithmeticNs2632
import Proofs.CoreArithmetic.SmoothCurveCoreArithmetic2590Part2

namespace Arithmetic2.SmoothCurve
open Corollaries.Curves Module NumberField Polynomial

theorem card_ncard_eq_lem_2 {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) : MatrixLinearNs232 F C.field ∧
    C.genus = Corollaries.Curves.genus F C.field ∧ ENat.card C.CoreArithmeticNs62 = (points_2 F C.field).encard := by
  obtain ⟨h, forms, -, e, -⟩ := IsCombinatoricsGraphIffPred16 F C
  exact ⟨h, congrArg (fun N : Submodule F _ => finrank F N) forms, ENat.card_congr e⟩

theorem matrix_linear_eq_lem_8924 {G : ℕ → ℕ} (h : FinrankNcardStruct2 G) : UniformPoints G := fun F _ _ C two => by
  obtain ⟨polynomial_rings_mem_of_has_deriv_deriv_lem, gen, card⟩ := card_ncard_eq_lem_2 C
  rw [gen] at two ⊢
  exact card ▸ h F _ polynomial_rings_mem_of_has_deriv_deriv_lem two

theorem matrix_linear_eq_lem_2580 : UniformPoints fun b => ack 11 (b + 5) := matrix_linear_eq_lem_8924 CoreArithmeticNs258.deg_eq_lem_58

end Arithmetic2.SmoothCurve
