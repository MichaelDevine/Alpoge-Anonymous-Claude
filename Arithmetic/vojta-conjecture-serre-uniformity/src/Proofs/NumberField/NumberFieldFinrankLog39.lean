import Proofs.NumberField.NumberFieldMvpolyFinrank117
import Proofs.NumberField.NumberFieldPlaceMvpoly23

namespace aux_sym_5167.AuxNs4750.AuxNs3829
open aux_sym_10058 Module

def numberFieldDef_30 : Prop := ∀ k : ℕ, 5 ≤ k → ∃ B : ℕ, B ≤ k ^ 2 ^ 406 ∧ ∀ (F : Type) [Field F] [NumberField F] (J : ℝ),
  B * fieldTermInternal F ≤ J → auxDef_7476 F (Fin 5) (Fin 2) 2 1 k B J

theorem le_of_number_field_lem_14 (F : Type) [Field F] [NumberField F] : aux_sym_7889 F ≤ fieldTermInternal F := by
  have h : 1 + Real.log (finrank ℚ F) ≤ (1 + Real.log (finrank ℚ F)) ^ 2 ^ 55 :=
    le_self_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _)) (pow_ne_zero _ two_ne_zero)
  exact (add_comm _ _).trans_le (add_le_add le_rfl h)

end aux_sym_5167.AuxNs4750.AuxNs3829
