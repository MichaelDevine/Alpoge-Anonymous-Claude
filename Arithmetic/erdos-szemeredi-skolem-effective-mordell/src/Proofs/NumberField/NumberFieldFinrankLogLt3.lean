module
public import Proofs.NumberField.NumberFieldPlaceFinrank48

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

private lemma finrank_lt_of_number_field_lem (K : Type) [Field K] [NumberField K] :
    (0 : ℝ) < (Module.finrank ℚ K : ℝ) := by
  exact_mod_cast Module.finrank_pos

theorem aux_lem_31187 : auxDef_10912 := by
  intro hB K _ _ a b
  have hd := finrank_lt_of_number_field_lem K
  rw [hB.1 K (a * b), hB.1 K (a + b), hB.1 K a, hB.1 K b]
  constructor
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le a b) hd.le
  · have h := Height.logHeight₁_add_le a b
    rw [totalWeight_eq_finrank K] at h
    calc Height.logHeight₁ (a + b) / (Module.finrank ℚ K : ℝ)
        ≤ ((Module.finrank ℚ K : ℝ) * Real.log 2 + Height.logHeight₁ a + Height.logHeight₁ b) /
            (Module.finrank ℚ K : ℝ) := div_le_div_of_nonneg_right h hd.le
      _ = _ := by field_simp; ring

end aux_sym_5167.AuxNs191.AuxNs380
