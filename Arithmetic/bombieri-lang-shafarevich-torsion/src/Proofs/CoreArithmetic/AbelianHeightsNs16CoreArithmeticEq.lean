import Proofs.AbelianHeights.AbelianHeightsNs16AbelianHeightsNe
import Proofs.CoreArithmetic.MatrixLinearNs184CoreArithmeticExists

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184.AbelianHeightsNs16
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

theorem core_arithmetic_eq_lem_20850 : MatrixLinearNs14 → LinearRecurrenceNs110 → IsFinrankCardExistsPred22 → ∀ de, MatrixLinearNs1690 de → IsFinrankCardExistsPred20 de := by
  intro m0 abelian_heights_eq_lem_2914 abelian_heights_eq_lem_1660 de h hde matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨c, hc, h⟩ := h hde matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨C, -, abelian_heights_eq_lem_2914⟩ := abelian_heights_eq_lem_2914 de hde
  refine ⟨c, hc, fun K _ _ f T hT => h K f T fun x hx => ?_⟩
  obtain ⟨m, n, hmn, a, ha, e⟩ := hT x hx
  have it : ∀ n, f.arithmeticAction^[n] (mvpolyPolyMatrixDef_112 x) ≠ 0 ∧ core_arithmetic_eq_lem_15176 f (f.arithmeticAction^[n] (mvpolyPolyMatrixDef_112 x)) = (de : ℝ) ^ n * core_arithmetic_eq_lem_15176 f (mvpolyPolyMatrixDef_112 x) := by
    intro n
    induction n with
    | zero => exact ⟨ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 x, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(m0 K de f).2.2.2.2.2.2.2.1 _ ih.1, by rw [(abelian_heights_eq_lem_2914 K f _ ih.1).2.2.2.1, ih.2, pow_succ']; ring⟩
  have k := (it n).2
  rw [e, (abelian_heights_eq_lem_2914 K f _ (it m).1).2.2.2.2.1 a ha, (it m).2] at k
  have lt : (de : ℝ) ^ m < (de : ℝ) ^ n := pow_lt_pow_right₀ (by exact_mod_cast hde) hmn
  have z : core_arithmetic_eq_lem_15176 f (mvpolyPolyMatrixDef_112 x) = 0 := (mul_eq_mul_right_iff.1 k).resolve_left lt.ne
  rw [abelian_heights_eq_lem_1628, z]
  exact div_nonneg ((Nat.cast_nonneg _).trans (abelian_heights_eq_lem_1660 de hde K f ∅).1)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))

end MatrixLinearNs184.AbelianHeightsNs16
