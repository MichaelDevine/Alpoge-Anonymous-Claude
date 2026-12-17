module
public import Proofs.Weierstrass.WeierstrassNumberFieldPlace2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 AuxNs3019 NumberField Real Module

theorem aux_lem_22452 : weierstrassNumberFieldPrimeDef_3 := by
  intro h_step_8254 h_step_47409 h_step_36433 h_step_11312 h_step_44460 h_step_39660 h_step_44574 A B h_step_9851 hA hB F _ _ W p hΔ h_step_35176 hp hlt
  by_contra h_step_34892
  have hlt' : 1000 * B (60 * finrank ℚ F ^ 2) + A (finrank ℚ F) ^ 600 < p := hlt
  have aux_sym_1538 : 1 ≤ finrank ℚ F := Module.finrank_pos
  have h_step_33361 : finrank ℚ F ≤ finrank ℚ F ^ 7 := Nat.le_self_pow (by norm_num) _
  have aux_sym_1012 := (hA (finrank ℚ F)).1
  have h_step_8017 : 2 * finrank ℚ F < A (finrank ℚ F) := by
    have : 10 ^ 30 * finrank ℚ F ≤ 10 ^ 30 * finrank ℚ F ^ 7 := Nat.mul_le_mul_left _ h_step_33361
    omega
  have h_step_47505 : A (finrank ℚ F) ≤ A (finrank ℚ F) ^ 600 :=
    le_self_pow₀ (by omega) (by norm_num)
  have h5 : 5 ≤ p := by
    have : 10 ^ 30 * 1 ≤ 10 ^ 30 * finrank ℚ F ^ 7 :=
      Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ aux_sym_1538)
    omega
  obtain ⟨K, _, _, V, hK, h_step_23599⟩ :=
    h_step_8254 B hB F W p hΔ h_step_35176 hp h5 (by omega) (by omega) h_step_34892
  exact of_weierstrass_number_field_lem_9 h_step_36433 h_step_47409 h_step_11312 h_step_44460 h_step_39660 h_step_44574 h_step_9851 hA hB V p (finrank ℚ F)
    h_step_23599 hp hK hlt'

end AuxNs3019.AuxNs273
