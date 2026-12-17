import Proofs.General.AuxModule88
import Proofs.IntermediateField.IntermediateFieldPolyAlgHom21
import Proofs.IntermediateField.IntermediateFieldMatrixDetNeZero3
set_option autoImplicit false
open Polynomial Filter IntermediateField
noncomputable section
namespace AuxNs5292
open aux_sym_6541
theorem aux_sym_6541.finrank_eq_lem_77 (K : aux_sym_10583.aux_sym_349) (a : K.F) : aux_decl_69 a = Height.logHeight₁ a / Module.finrank ℚ K.F := by
  rw [Height.logHeight₁_eq_logHeight, Height.logHeight_swap, ← aux_sym_10583.aux_eq_lem_7967]
  exact congrArg aux_sym_10583.aux_decl_372 (funext fun i => by fin_cases i <;> rfl)
theorem aux_sym_6541.aux_le_lem_2448 (a b : aux_sym_4014) : aux_decl_69 (a * b) ≤ aux_decl_69 a + aux_decl_69 b := by
  have k (K : aux_sym_10583.aux_sym_349) (a b : K.F) : aux_decl_69 (a * b : K.F) ≤ aux_decl_69 a + aux_decl_69 b := by
    rw [aux_sym_6541.finrank_eq_lem_77, aux_sym_6541.finrank_eq_lem_77, aux_sym_6541.finrank_eq_lem_77, ← add_div]
    exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le a b) (Nat.cast_nonneg _)
  exact k (.gen ![a, b]) ⟨a, aux_sym_10583.aux_sym_349.aux_sym_6336 ![a, b] 0⟩ ⟨b, aux_sym_10583.aux_sym_349.aux_sym_6336 ![a, b] 1⟩
theorem aux_sym_6541.aux_eq_lem_4408 (a : aux_sym_4014) (m : ℤ) : aux_decl_69 (a ^ m) = m.natAbs * aux_decl_69 a := by
  have p := aux_sym_6541.finrank_eq_lem_77 (.gen ![a])
  exact (p (⟨a, aux_sym_10583.aux_sym_349.aux_sym_6336 ![a] 0⟩ ^ m)).trans (by rw [Height.logHeight₁_zpow, mul_div_assoc, ← p])
end AuxNs5292
