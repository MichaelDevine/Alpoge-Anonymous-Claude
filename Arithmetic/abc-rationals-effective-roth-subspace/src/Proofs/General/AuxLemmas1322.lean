import Proofs.General.AuxLemmas1337

section

namespace aux_sym_4781.aux_sym_2335
open AuxNs5023 aux_sym_4781.aux_sym_2335.AuxNs239

def AllCountsWithInternal (C : ℕ → ℕ) : Prop :=
    finrankPrimeDef_4 C ∧ finrankDef_57 C ∧ finrankDef_14 C ∧
  finrankDef_74 C ∧ numberFieldFinrankCardDef C

theorem aux_le_lem_408 {a b : ℕ} (h : a ≤ b) {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : a * x ^ t ≤ b * x ^ t :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Real.rpow_nonneg hx t)

end aux_sym_4781.aux_sym_2335

end
