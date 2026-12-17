module
public import Proofs.NumberField.NumberFieldPlaceFinrank42
public import Proofs.NumberField.NumberFieldPlaceValuationEq4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

theorem aux_lem_22813 : numberFieldDef_211 := by
  intro K _ _ a x h
  have ha : a 0 ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hx : x 0 = (a 0)⁻¹ := eq_inv_of_mul_eq_one_right h
  have ex : x = ![x 0] := by
    funext i
    fin_cases i
    rfl
  have aux_sym_10896 : a = ![a 0] := by
    funext i
    fin_cases i
    rfl
  have h2 := (aux_lem_3999 K).2.1 (a 0) (-1) ha
  rw [zpow_neg_one, ← hx] at h2
  rw [ex, aux_sym_10896, h2]
  simp

end aux_sym_5167.AuxNs191.AuxNs380
