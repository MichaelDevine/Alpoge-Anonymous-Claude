import Proofs.NumberField.NumberFieldDerivationMvpoly22

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
open aux_sym_5167.V.AuxNs1303

private lemma aux_le_lem_7026 (h : logDef_148) (a β : ℕ) :
    a ≤ auxDef_6511 a β ∧ 2 ^ (β + 1) ≤ auxDef_6511 a β ∧ 1 ≤ auxDef_6511 a β := by
  have hR : aux_sym_3113 a β ≤ auxDef_6511 a β := by
    have h1 : aux_sym_3113 a β ≤ auxDef_4738 0 (aux_sym_3113 a β) :=
      (h.1 0 0 (aux_sym_3113 a β) (aux_sym_3113 a β) le_rfl le_rfl).2.2.1
    exact h1.trans (Nat.le_self_pow (by norm_num) _)
  have hk : ∀ k, k ≤ (a + 11) ^ 163 * (β + 1) → 2 ^ k ≤ auxDef_6511 a β := by
    intro k hk
    refine le_trans (b := aux_sym_3113 a β) ?_ hR
    rw [aux_sym_3113]
    exact Nat.pow_le_pow_right (by norm_num) hk
  have hpos : 0 < (a + 11) ^ 163 := pow_pos (by omega) 163
  refine ⟨?_, ?_, ?_⟩
  · refine (Nat.lt_two_pow_self).le.trans (hk a ?_)
    calc a ≤ a + 11 := by omega
      _ ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
      _ ≤ (a + 11) ^ 163 * (β + 1) := Nat.le_mul_of_pos_right _ (by omega)
  · exact hk _ (Nat.le_mul_of_pos_left _ hpos)
  · exact (Nat.one_le_two_pow).trans (hk 0 (Nat.zero_le _))

private lemma aux_le_lem_9493 (h : logDef_148) (a β L d : ℕ) (hd : d ≤ a) :
    4 * auxDef_6511 a β ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 ≤
      size (L + aux_sym_4185 (auxDef_6511 a β) 1 + aux_sym_4185 (auxDef_6511 a β) 6) := by
  obtain ⟨ha, hb, h1⟩ := aux_le_lem_7026 h a β
  set A := auxDef_6511 a β
  set L' := L + aux_sym_4185 A 1 + aux_sym_4185 A 6
  have hb' : 2 ^ (β + 3) ≤ 4 * A := by
    rw [show β + 3 = β + 1 + 2 by omega, pow_add]; omega
  calc 4 * A ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 ≤ 4 * A ^ 2 * (3 * A) * (4 * A) * A ^ 2 := by
        gcongr; omega
    _ ≤ (1000 * (A + 1)) ^ 6 := by
        have : A ≤ 1000 * (A + 1) := by omega
        calc 4 * A ^ 2 * (3 * A) * (4 * A) * A ^ 2 = 48 * A ^ 6 := by ring
          _ ≤ 1000 * (A + 1) ^ 6 := by gcongr <;> omega
          _ ≤ (1000 * (A + 1)) ^ 6 := by rw [mul_pow]; gcongr; norm_num
    _ ≤ L' := by simp only [L', aux_sym_4185]; omega
    _ ≤ 2 ^ L' := (Nat.lt_two_pow_self).le
    _ ≤ size L' := Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le

private lemma aux_le_lem_2764 (h : logDef_148) (a β L : ℕ) (hL : auxDef_6511 a β ≤ L) :
    L + aux_sym_4185 (auxDef_6511 a β) 1 + aux_sym_4185 (auxDef_6511 a β) 6 + 1 ≤ depth a β * L := by
  obtain ⟨-, -, h1⟩ := aux_le_lem_7026 h a β
  set A := auxDef_6511 a β
  have hm : 1 ≤ aux_sym_199 (a ^ 2 + 1) A := (h.1 (a ^ 2 + 1) (a ^ 2 + 1) A A le_rfl le_rfl).2.2.2.2.1
  have hc : 2 ≤ 1000 * (A + 1) := by omega
  have aux_sym_9303 : 1 ≤ L := h1.trans hL
  set c := 1000 * (A + 1)
  have h_step_32633 : c ^ 9 ≤ depth a β := by
    simp only [depth, aux_sym_4185]; exact Nat.le_mul_of_pos_right _ hm
  have aux_sym_10106 : c + c ^ 6 + 1 ≤ c ^ 9 - 1 := by
    have e1 : c ≤ c ^ 6 := Nat.le_self_pow (by norm_num) c
    have e2 : 4 * c ^ 6 ≤ c ^ 9 := by
      calc 4 * c ^ 6 ≤ c ^ 3 * c ^ 6 := by
            gcongr; calc 4 ≤ 2 ^ 3 := by norm_num
              _ ≤ c ^ 3 := Nat.pow_le_pow_left hc 3
        _ = c ^ 9 := by ring
    have aux_sym_7858 : 1 ≤ c ^ 6 := Nat.one_le_pow _ _ (by omega)
    omega
  calc L + aux_sym_4185 A 1 + aux_sym_4185 A 6 + 1 = L + (c + c ^ 6 + 1) := by simp only [aux_sym_4185, c, pow_one]; ring
    _ ≤ L + (c ^ 9 - 1) * L := by
        have := Nat.le_mul_of_pos_right (c ^ 9 - 1) aux_sym_9303; omega
    _ = c ^ 9 * L := by
        have : 1 ≤ c ^ 9 := Nat.one_le_pow _ _ (by omega)
        zify [this]; ring
    _ ≤ depth a β * L := Nat.mul_le_mul_right _ h_step_32633

private lemma aux_lem_7311 (h : logDef_148) (a β L m d : ℕ) (hd : d ≤ a) (hL : auxDef_6511 a β ≤ L) :
    4 * auxDef_6511 a β ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 *
        size (L + aux_sym_4185 (auxDef_6511 a β) 1 + aux_sym_4185 (auxDef_6511 a β) 6) ≤
      (m + 2) ^ size (depth a β * L) := by
  set L' := L + aux_sym_4185 (auxDef_6511 a β) 1 + aux_sym_4185 (auxDef_6511 a β) 6
  set D := depth a β * L
  have hD : L' + 1 ≤ D := aux_le_lem_2764 h a β L hL
  calc _ ≤ size L' * size L' := Nat.mul_le_mul_right _ (aux_le_lem_9493 h a β L d hd)
    _ = size (L' + 1) := by simp only [size, pow_succ, pow_mul]; ring
    _ ≤ size D := Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hD)
    _ ≤ 2 ^ size D := (Nat.lt_two_pow_self).le
    _ ≤ (m + 2) ^ size D := Nat.pow_le_pow_left (by omega) _

theorem aux_lem_13826 : logDef_128 := by
  intro h a β X L m d J ha hd hX hL aux_sym_5952
  dsimp only
  have aux_sym_1276 := aux_lem_7311 h a β L m d hd hL
  obtain ⟨-, -, hA⟩ := aux_le_lem_7026 h a β
  generalize depth a β * L = D at aux_sym_5952 aux_sym_1276
  generalize auxDef_6511 a β = A at hA aux_sym_1276 ⊢
  generalize L + aux_sym_4185 A 1 + aux_sym_4185 A 6 = K at aux_sym_1276 ⊢
  have h_step_13788 : 0.6931471803 < Real.log X :=
    Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hX))
  have hM : Real.log ((X ^ size K : ℕ) : ℝ) = (size K : ℝ) * Real.log X := by
    push_cast; exact Real.log_pow _ _
  generalize Real.log ((X ^ size K : ℕ) : ℝ) = aux_sym_2908 at hM ⊢
  have hsize : (2 : ℝ) ≤ size K := by
    have : 2 ≤ size K := by
      simp only [size]; exact Nat.le_self_pow (by positivity) 2
    exact_mod_cast this
  have h_step_14570 : 1 ≤ aux_sym_2908 := by rw [hM]; nlinarith
  have h_step_7688 : ((4 * A ^ 2 * (d + 2) * 2 ^ (β + 3) * a ^ 2 * size K : ℕ) : ℝ) * Real.log X ≤ J :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_1276) (by linarith)).trans aux_sym_5952
  push_cast at h_step_7688
  clear aux_sym_1276
  have hc : (0 : ℝ) < 2 ^ (β + 3) * a ^ 2 := by
    have : (1 : ℝ) ≤ a := by exact_mod_cast ha
    positivity
  have h2 : 4 * (A : ℝ) ^ 2 * (d + 2) * aux_sym_2908 ≤ J / (2 ^ (β + 3) * a ^ 2) := by
    rw [le_div_iff₀ hc, hM]; linarith
  refine ⟨?_, h2, ?_⟩
  · have aux_sym_5406 : (2 : ℕ) ≤ (m + 2) ^ size D :=
      (show 2 ≤ m + 2 by omega).trans (Nat.le_self_pow (by simp [size]) _)
    have : (2 : ℝ) ≤ ((m + 2) ^ size D : ℕ) := by exact_mod_cast aux_sym_5406
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log X by linarith)
    linarith
  · have e2 : J / (2 ^ (β + 2) * a ^ 2) = 2 * (J / (2 ^ (β + 3) * a ^ 2)) := by
      rw [show β + 3 = β + 2 + 1 by omega, pow_succ]; field_simp; ring
    have e1 : J / (2 ^ (β + 1) * a ^ 2) = 4 * (J / (2 ^ (β + 3) * a ^ 2)) := by
      rw [show β + 3 = β + 1 + 2 by omega, pow_add]; field_simp; ring
    have hA1 : (1 : ℝ) ≤ A := by exact_mod_cast hA
    have h_step_34892 : 8 * aux_sym_2908 ≤ 4 * (A : ℝ) ^ 2 * (d + 2) * aux_sym_2908 := by
      have h_step_21241 : (8 : ℝ) ≤ 4 * (A : ℝ) ^ 2 * (d + 2) := by
        have h1 : (1 : ℝ) ≤ (A : ℝ) ^ 2 := one_le_pow₀ hA1
        have h0 : (0 : ℝ) ≤ d := by positivity
        calc (8 : ℝ) = 4 * 1 * (0 + 2) := by norm_num
          _ ≤ 4 * (A : ℝ) ^ 2 * (d + 2) := by gcongr
      exact mul_le_mul_of_nonneg_right h_step_21241 (by linarith)
    rw [e1, e2]; linarith

end aux_sym_5167.V.AuxNs1303.AuxNs3210.AuxNs1435
