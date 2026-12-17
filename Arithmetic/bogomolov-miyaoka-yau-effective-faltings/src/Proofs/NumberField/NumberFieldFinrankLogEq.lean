import Proofs.NumberField.NumberFieldPlaceMvpoly67
import Proofs.NumberField.NumberFieldFinrankLogLe7
import Proofs.NumberField.NumberFieldMvpolyIdealLe2

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat.One
open aux_sym_4249 NumberField Module aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs477 aux_sym_5167.AuxNs477.AuxNs306

namespace AuxNs3610

theorem card_eq_lem_164 (r : ℕ) : Fintype.card (aux_sym_371 r) = 3 * (r ^ 2 + 1) := by
  simp [aux_sym_371, Fintype.card_prod, Fintype.card_option]

theorem card_eq_lem_82 (r : ℕ) : Fintype.card (AuxNs4792 r) = 2 + 9 * (r ^ 2 + 1) := by
  simp [AuxNs4792, aux_sym_371, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  ring

theorem aux_eq_lem_3907 (t : ℕ) : aux_sym_5647 (t + 1) = 18 * (t + 2) := by
  unfold aux_sym_5647 auxDef_4097
  ring

theorem aux_le_lem_4693 (t : ℕ) :
    order t ≤ auxDef_12073 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)) := by
  have hs : 0 < auxDef_10092 3 := by norm_num [auxDef_10092, auxDef_8804, auxDef_716, auxDef_7654]
  have h : 1 ≤ auxDef_79 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)) := by
    unfold auxDef_79 aux_sym_349.aux_sym_4230
    exact Nat.mul_pos (by positivity) (by omega)
  unfold order auxDef_12073
  exact Nat.le_mul_of_pos_right _ h

theorem aux_le_lem_1111 (t : ℕ) : aux_decl_297 t ≤ aux_sym_327 t := by
  have h1 := aux_le_lem_4693 t
  have h0 : 1 ≤ order t := by unfold order; omega
  have hm : 1 ≤ aux_sym_5647 t := by simp only [aux_sym_5647, auxDef_4097]; omega
  have hq : 1 ≤ aux_sym_5647 t ^ 2 := Nat.one_le_pow _ _ hm
  have he : 1 ≤ auxDef_12073 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t)) := le_trans h0 h1
  have aux_sym_5336 := Nat.mul_le_mul_left (aux_sym_5647 t ^ 2) he
  have aux_sym_5555 := Nat.mul_le_mul_right (auxDef_12073 (auxDef_10092 3) (aux_decl_250 t) (auxDef_9730 3 (aux_decl_250 t))) hq
  unfold aux_decl_297 aux_sym_327
  apply max_le <;> nlinarith

theorem card_le_lem_356 (t : ℕ) : Fintype.card (AuxNs4792 (aux_sym_5647 (t + 1))) ≤ aux_decl_297 (t + 1) := by
  rw [card_eq_lem_82, aux_eq_lem_3907]
  unfold aux_decl_297
  refine le_trans ?_ (le_max_left _ _)
  rw [aux_eq_lem_3907]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem card_le_lem_279 (t : ℕ) : Fintype.card (aux_sym_371 (aux_sym_5647 (t + 1))) ≤ aux_decl_297 (t + 1) := by
  rw [card_eq_lem_164, aux_eq_lem_3907]
  unfold aux_decl_297
  refine le_trans ?_ (le_max_left _ _)
  rw [aux_eq_lem_3907]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem card_le_lem_54 (t : ℕ) :
    Fintype.card (aux_sym_371 (aux_sym_5647 (t + 1))) * (Fintype.card Unit + 1) ≤ aux_decl_297 (t + 1) := by
  rw [card_eq_lem_164, Fintype.card_unit, aux_eq_lem_3907]
  unfold aux_decl_297
  refine le_trans ?_ (le_max_left _ _)
  rw [aux_eq_lem_3907]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

theorem finrank_log_of_number_field_lem_2 (t : ℕ) (F : Type) [Field F] [NumberField F] :
    (aux_sym_177 (t + 1) : ℝ) * numberFieldFinrankLogDef_47 (order (t + 1)) F =
      (auxDef_1331 t : ℝ) * ((1 + Real.log (finrank ℚ F)) ^ 2 + numberFieldFinrankLogDef_102 F) := by
  simp only [numberFieldFinrankLogDef_47, auxDef_1331]
  push_cast
  ring

theorem aux_le_lem_10560 (u N h : ℝ) (hu : 0 < u) (hN : (1 + 1 / u) * N ≤ h) : N ≤ (1 - 1 / (u + 1)) * h := by
  have hc : 0 ≤ 1 - 1 / (u + 1) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have e : (1 - 1 / (u + 1)) * ((1 + 1 / u) * N) = N := by
    field_simp
    ring
  calc N = (1 - 1 / (u + 1)) * ((1 + 1 / u) * N) := e.symm
    _ ≤ (1 - 1 / (u + 1)) * h := mul_le_mul_of_nonneg_left hN hc

end AuxNs3610

open AuxNs3610 in
theorem aux_lem_13901 : AuxNs3610 := by
  intro hcov E C hE hC t F _ _ x hx0 hx1
  by_contra hlt
  push_neg at hlt
  have h_step_47527 : Real.log |(discr F : ℝ)| / finrank ℚ F = numberFieldFinrankLogDef_102 F := rfl
  rw [h_step_47527] at hlt
  push_cast at hlt
  set l : ℝ := 1 + Real.log (finrank ℚ F)
  set L : ℝ := numberFieldFinrankLogDef_102 F
  set D : ℝ := (auxDef_1331 t : ℝ)
  set K : ℝ := (C t (aux_sym_327 (t + 1)) : ℝ)
  have hN := le_of_number_field_lem_37 x
  have hL : 0 ≤ L := aux_le_lem_9731 F
  have hd : (1 : ℝ) ≤ l := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg h1]
  have hX : l ^ 2 ≤ l ^ E t := pow_le_pow_right₀ hd (hE t)
  have h_step_54353 : 0 ≤ l ^ 2 := by positivity
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hu : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hs : 0 ≤ (1 + 1 / ((t : ℝ) + 1)) * aux_sym_4157.finrankIdealLogDef_6 x := mul_nonneg (by positivity) hN
  have hDL : 0 ≤ D * L := mul_nonneg hD0 hL
  have hDX : D * l ^ 2 ≤ D * l ^ E t := mul_le_mul_of_nonneg_left hX hD0
  have hKX : 0 ≤ K * l ^ E t := mul_nonneg hK0 (le_trans h_step_54353 hX)
  have h_step_13447 : aux_sym_4157.finrankIdealLogDef_6 x ≤ (1 - 1 / (((t + 1 : ℕ) : ℝ) + 1)) * aux_sym_4157.ht x := by
    push_cast
    exact aux_le_lem_10560 _ _ _ hu (by nlinarith)
  have hsize : (aux_sym_177 (t + 1) : ℝ) * numberFieldFinrankLogDef_47 (order (t + 1)) F ≤ aux_sym_4157.ht x := by
    rw [finrank_log_of_number_field_lem_2]
    nlinarith
  obtain ⟨c, h_step_39646, h_step_39849, hgen⟩ := hcov F x (t + 1) hx0 hx1 hsize h_step_13447
  have hθ := hC t F (AuxNs4792 (aux_sym_5647 (t + 1))) (aux_sym_371 (aux_sym_5647 (t + 1))) (aux_sym_371 (aux_sym_5647 (t + 1))) Unit (aux_sym_327 (t + 1)) c
    Sum.inl (card_le_lem_356 t) (card_le_lem_279 t) (card_le_lem_54 t) (aux_le_lem_1111 (t + 1)) h_step_39849 hgen
  nlinarith

end aux_sym_5167.Flat.One
