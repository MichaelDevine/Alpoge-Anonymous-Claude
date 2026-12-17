module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly106

@[expose] public section

namespace AuxNs3019

open NumberField Height Module aux_sym_4157

theorem aux_lem_9463 : numberFieldLogDef_20 := by
  intro F _ _ x y
  have hd : (0 : ℝ) < finrank ℚ F := mod_cast Module.finrank_pos
  have hsub := logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at hsub
  calc ht (x - y)
    _ ≤ (finrank ℚ F * Real.log 2 + logHeight₁ x + logHeight₁ y) / finrank ℚ F := by
        unfold ht; gcongr
    _ = ht x + ht y + Real.log 2 := by
        unfold ht; field_simp; ring

end AuxNs3019
