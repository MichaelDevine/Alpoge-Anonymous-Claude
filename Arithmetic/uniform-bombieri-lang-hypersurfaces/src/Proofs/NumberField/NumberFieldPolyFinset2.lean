import Proofs.NumberField.NumberFieldPolyMatrixNeZero5
import Proofs.NumberField.NumberFieldFinrankFinset

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604.AuxStruct23
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

theorem aux_lem_26952 : aux_sym_67 → aux_sym_7414 → numberFieldFinrankFinsetDef_32 → ∀ de, AuxNs4199 de → numberFieldFinrankFinsetDef_26 de := by
  intro m0 aux_sym_9946 aux_sym_5754 de h hde aux_sym_7269
  obtain ⟨c, hc, h⟩ := h hde aux_sym_7269
  obtain ⟨C, -, aux_sym_9946⟩ := aux_sym_9946 de hde
  refine ⟨c, hc, fun K _ _ f T hT => h K f T fun x hx => ?_⟩
  obtain ⟨m, n, hmn, a, ha, e⟩ := hT x hx
  have it : ∀ n, f.aux_sym_47^[n] (aux_sym_8458 x) ≠ 0 ∧ aux_sym_6589 f (f.aux_sym_47^[n] (aux_sym_8458 x)) = (de : ℝ) ^ n * aux_sym_6589 f (aux_sym_8458 x) := by
    intro n
    induction n with
    | zero => exact ⟨aux_sym_3628.aux_ne_zero_lem_1108 x, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(m0 K de f).2.2.2.2.2.2.2.1 _ ih.1, by rw [(aux_sym_9946 K f _ ih.1).2.2.2.1, ih.2, pow_succ']; ring⟩
  have k := (it n).2
  rw [e, (aux_sym_9946 K f _ (it m).1).2.2.2.2.1 a ha, (it m).2] at k
  have lt : (de : ℝ) ^ m < (de : ℝ) ^ n := pow_lt_pow_right₀ (by exact_mod_cast hde) hmn
  have z : aux_sym_6589 f (aux_sym_8458 x) = 0 := (mul_eq_mul_right_iff.1 k).resolve_left lt.ne
  rw [eq_of_option_lem_40, z]
  exact div_nonneg ((Nat.cast_nonneg _).trans (aux_sym_5754 de hde K f ∅).1)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))

end AuxNs604.AuxStruct23
