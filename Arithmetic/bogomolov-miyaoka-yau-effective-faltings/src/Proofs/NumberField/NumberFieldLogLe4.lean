module
public import Proofs.NumberField.NumberFieldLogSumExists
public import Proofs.Computability.ComputableLe6
public import Proofs.NumberField.NumberFieldPolyCoeff
public import Proofs.NumberField.NumberFieldLog7
import all Proofs.NumberField.NumberFieldLog7

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157
open aux_sym_5167.V.aux_sym_7037

namespace aux_sym_5167.aux_sym_3096

private theorem aux_le_lem_2545 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (g d : ℕ) :
    aux_sym_1727^[4] G (g + d) * G^[30] (g + d) * ((auxDef_3974 g).factorial + 1) ≤ aux_sym_1727^[6] G (g + d) := by
  have hH := hG.aux_sym_9103 5
  have h1 : aux_sym_1727^[4] G (g + d) ≤ (aux_sym_1727^[5] G)^[1] (g + d) := by
    rw [Function.iterate_one]
    exact hG.aux_le_lem_8421 (k := 4) (le_refl _) (by norm_num)
  have h2 : G^[30] (g + d) ≤ (aux_sym_1727^[5] G)^[1] (g + d) := by
    have h0 : G^[30] (g + d) ≤ aux_sym_1727 G (g + d) := hG.aux_le_lem_498 (n := 30) (by norm_num) (le_refl _)
    rw [Function.iterate_one]
    exact hG.aux_le_lem_8421 (k := 1) (h0.trans_eq (by rw [Function.iterate_one])) (by norm_num)
  have h3 := hH.aux_le_lem_105 (hH.aux_le_lem_55 (aux_le_lem_9565 hH (hH.aux_sym_224 0 (Nat.le_add_right g d))))
  exact hG.aux_le_lem_2422 (by norm_num) (hH.aux_sym_351 (hH.up (hH.aux_sym_351 h1 h2) (by norm_num)) h3)

theorem aux_lem_33305 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (h : AuxNs2762 G) {g : ℕ} (hg : 2 ≤ g) (d : ℕ) :
    numberFieldFinrankFinsetDef_22 g d (aux_sym_1727^[6] G (g + d) : ℕ) := by
  intro F _ _ hd K L _ _ _ _ _ _ _ _ _ _ hgen S hS
  obtain ⟨S', h_step_28015, h_step_37850, hsize⟩ := log_finset_le_lem_14 (auxDef_3974 g) S
  obtain ⟨x, hx, r, J, e, he⟩ :=
    exists_of_number_field_finrank_lem hg F hd K L hgen S' fun l hl => hS l fun h => hl (h_step_28015 h)
  obtain ⟨e', aux_sym_7719⟩ := h.aux_lem_1419 (X := aux_sym_2482.mk F K L hd hgen x hx S' r) (i := 0) hG hg
    (Nat.le_add_right g d) (Nat.le_add_left d g) h_step_37850 ⟨J, e, he⟩
  have aux_sym_6094 : AuxNs5508 F K (8 * g - 8)
      ((aux_sym_1727^[4] G (g + d) : ℕ) * max 1 ((G^[30] (g + d) : ℕ) * conductorSize_2 F S')) :=
    aux_sym_7719.toAuxStruct.aux_lem_6360 hG hg (Nat.le_add_right g d) (Nat.le_add_left d g)
  refine aux_sym_6094.mono ?_
  have h1 := le_of_finset_lem_147 S'
  have h2 := le_of_finset_lem_147 S
  have hC : (1 : ℝ) ≤ (G^[30] (g + d) : ℕ) := by exact_mod_cast hG.aux_sym_95 (i := 29)
  have aux_sym_5417 : 1 + Real.log (auxDef_3974 g).factorial ≤ (((auxDef_3974 g).factorial + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [Real.log_le_self (Nat.cast_nonneg (α := ℝ) (auxDef_3974 g).factorial)]
  rw [max_eq_right (one_le_mul_of_one_le_of_one_le hC h1)]
  calc ((aux_sym_1727^[4] G (g + d) : ℕ) : ℝ) * ((G^[30] (g + d) : ℕ) * conductorSize_2 F S')
      ≤ (aux_sym_1727^[4] G (g + d) : ℕ) * ((G^[30] (g + d) : ℕ) *
          ((((auxDef_3974 g).factorial + 1 : ℕ) : ℝ) * conductorSize_2 F S)) := by
        gcongr
        exact hsize.trans (mul_le_mul_of_nonneg_right aux_sym_5417 (by linarith))
    _ = ((aux_sym_1727^[4] G (g + d) * G^[30] (g + d) * ((auxDef_3974 g).factorial + 1) : ℕ) : ℝ) * conductorSize_2 F S := by
        push_cast
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 (aux_le_lem_2545 hG g d)) (by linarith)

end aux_sym_5167.aux_sym_3096
