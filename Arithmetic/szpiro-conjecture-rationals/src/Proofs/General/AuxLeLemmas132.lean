module
public import Proofs.Computability.CoprimeComputableFinset2

public section

namespace AuxNs3019.AuxNs2509

open aux_sym_4157

private theorem aux_le_lem_3025 (A B : ℤ) :
    aux_sym_3874 A B ≤ max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (aux_sym_2112 A B).natAbs :=
  le_max_of_le_left (max_le_max (Nat.le_mul_of_pos_left _ (by norm_num))
    (Nat.le_mul_of_pos_left _ (by norm_num)))

private theorem aux_le_lem_2451 (A B : ℤ) :
    max (max (4 * A.natAbs ^ 3) (27 * B.natAbs ^ 2)) (aux_sym_2112 A B).natAbs ≤
      31 * aux_sym_3874 A B := by
  have hA : A.natAbs ^ 3 ≤ aux_sym_3874 A B := le_max_left _ _
  have hB : B.natAbs ^ 2 ≤ aux_sym_3874 A B := le_max_right _ _
  have hD : (aux_sym_2112 A B).natAbs ≤ 4 * A.natAbs ^ 3 + 27 * B.natAbs ^ 2 := by
    refine (Int.natAbs_add_le _ _).trans ?_
    simp [Int.natAbs_mul, Int.natAbs_pow]
  refine max_le (max_le ?_ ?_) ?_ <;> linarith

private theorem aux_le_lem_8560 (A B : ℤ) :
    (A.natAbs * B.natAbs : ℝ) ≤ (aux_sym_3874 A B : ℝ) ^ ((5 : ℝ) / 6) := by
  have hA : (A.natAbs : ℝ) ^ 3 ≤ aux_sym_3874 A B := by exact_mod_cast le_max_left _ _
  have hB : (B.natAbs : ℝ) ^ 2 ≤ aux_sym_3874 A B := by exact_mod_cast le_max_right _ _
  have aux_sym_10106 : ((aux_sym_3874 A B : ℝ) ^ ((5 : ℝ) / 6)) ^ 6 = (aux_sym_3874 A B : ℝ) ^ 5 := by
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)]
    norm_num
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by positivity) ?_
  calc (A.natAbs * B.natAbs : ℝ) ^ 6 = ((A.natAbs : ℝ) ^ 3) ^ 2 * ((B.natAbs : ℝ) ^ 2) ^ 3 := by
        ring
    _ ≤ (aux_sym_3874 A B : ℝ) ^ 2 * (aux_sym_3874 A B : ℝ) ^ 3 := by gcongr
    _ = _ := by rw [aux_sym_10106]; ring

theorem aux_lem_16047 : auxDef_7735 := by
  intro hT hR A B h_step_23599 hA hB hD
  obtain ⟨-, -, -, hg, -⟩ := hT A B hA hB hD
  have h_step_3470 := hR A B h_step_23599 hA hB hD
  set c := (aux_sym_9843 A B).1 + (aux_sym_9843 A B).2
  have hH : aux_sym_3874 A B ≤ c * auxDef_10842 A B := hg ▸ aux_le_lem_3025 A B
  have h_step_25605 : 0 < auxDef_10842 A B :=
    Nat.gcd_pos_of_pos_left _ (by positivity)
  refine ⟨?_, (Nat.le_mul_of_pos_right c h_step_25605).trans (hg ▸ aux_le_lem_2451 A B)⟩
  have aux_sym_1276 : aux_sym_9553 ((aux_sym_9843 A B).1 * (aux_sym_9843 A B).2 * c) * aux_sym_8484 A B * aux_sym_3874 A B ≤
      auxDef_6670 * aux_sym_9248 A B * A.natAbs * B.natAbs * c := by
    refine (Nat.mul_le_mul_left _ hH).trans ?_
    rw [show ∀ x y z w : ℕ, x * y * (z * w) = x * w * y * z by intros; ring]
    exact Nat.mul_le_mul_right _ h_step_3470
  have hpos : (0 : ℝ) < aux_sym_3874 A B := by
    have : 0 < A.natAbs ^ 3 := by positivity
    exact_mod_cast this.trans_le (le_max_left _ _)
  rw [show -(1 : ℝ) / 6 = 5 / 6 - 1 by norm_num, Real.rpow_sub hpos, Real.rpow_one,
    ← mul_div_assoc, le_div_iff₀ hpos]
  calc _ ≤ (auxDef_6670 * aux_sym_9248 A B * A.natAbs * B.natAbs * c : ℝ) := by
        exact_mod_cast aux_sym_1276
    _ = auxDef_6670 * aux_sym_9248 A B * c * (A.natAbs * B.natAbs : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (aux_le_lem_8560 A B) (by positivity)

end AuxNs3019.AuxNs2509
