import Proofs.Finset.LogFinsetCard25

namespace aux_sym_4781.AuxNs1710
open aux_sym_5167
open AuxNs6095

structure AuxNs1162 (X e a : ℕ) : Prop where
  le : a ≤ X ^ e

namespace AuxNs1162
variable {X e e' a b : ℕ}

theorem mono (hX : 2 ≤ X) (h : AuxNs1162 X e a) (he : e ≤ e') : AuxNs1162 X e' a :=
  ⟨h.le.trans (Nat.pow_le_pow_right (by omega) he)⟩
theorem aux_sym_224 (h : AuxNs1162 X e a) (hb : b ≤ a) : AuxNs1162 X e b := ⟨hb.trans h.le⟩
theorem mul (h : AuxNs1162 X e a) (h' : AuxNs1162 X e' b) : AuxNs1162 X (e + e') (a * b) :=
  ⟨(Nat.mul_le_mul h.le h'.le).trans_eq (pow_add _ _ _).symm⟩
theorem pow (h : AuxNs1162 X e a) (b : ℕ) : AuxNs1162 X (e * b) (a ^ b) :=
  ⟨(Nat.pow_le_pow_left h.le b).trans_eq (pow_mul _ _ _).symm⟩
theorem add (hX : 2 ≤ X) (h : AuxNs1162 X e a) (h' : AuxNs1162 X e b) : AuxNs1162 X (e + 1) (a + b) :=
  ⟨(Nat.add_le_add h.le h'.le).trans (by rw [pow_succ, ← mul_two]; exact Nat.mul_le_mul_left _ hX)⟩
theorem aux_decl_289 (hX : 2 ≤ X) (h : AuxNs1162 X e a) : AuxNs1162 X (e + 1) (a + 1) :=
  h.add hX ⟨Nat.one_le_pow _ _ (by omega)⟩
theorem const (hX : 30 ≤ X) (e : ℕ) (h : a ≤ 30 ^ e) : AuxNs1162 X e a :=
  ⟨h.trans (Nat.pow_le_pow_left hX e)⟩
end AuxNs1162

variable {X d : ℕ}

theorem aux_lem_20242 (hd : 1 ≤ d) (hX : 30 * d ≤ X) :
    AuxNs1162 X 22 (2 ^ logSqrtDef_11 (50 * d * 2) ^ 2) := by
  have h_step_38790 : 30 ≤ X := by omega
  have h₁ : logSqrtDef_11 (50 * d * 2) ^ 2 ≤ Nat.log 2 (6 * (50 * d * 2)) * 8 + 26 := by
    unfold logSqrtDef_11
    have h := Nat.sqrt_le' (Nat.log 2 (6 * (50 * d * 2)) + 1)
    generalize Nat.sqrt (Nat.log 2 (6 * (50 * d * 2)) + 1) = s at h ⊢
    generalize Nat.log 2 (6 * (50 * d * 2)) = l at h ⊢
    zify at h ⊢
    nlinarith [sq_nonneg (2 * (s : ℤ) - 3)]
  have h₂ : AuxNs1162 X 2 (2 ^ Nat.log 2 (6 * (50 * d * 2))) :=
    ⟨(Nat.pow_log_le_self 2 (by omega)).trans (by nlinarith)⟩
  refine ((h₂.pow 8).mul (AuxNs1162.const (a := 2 ^ 26) h_step_38790 6 (by norm_num))).aux_sym_224 ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos h₁

theorem aux_lem_23200 (hd : 1 ≤ d) (hX : 30 * d ≤ X) {E : ℕ} (hE : AuxNs1162 X 4608 E) :
    AuxNs1162 X (1860000 * d) (logDef_136 (50 * d) 2 E) := by
  have h_step_38790 : 30 ≤ X := by omega
  have hc := aux_lem_20242 hd hX
  have hc' : AuxNs1162 X 22 (logSqrtDef_11 (50 * d * 2) ^ 2) := hc.aux_sym_224 Nat.lt_two_pow_self.le
  have hb : AuxNs1162 X 2 (50 * d * 2) := ⟨by nlinarith⟩
  have hl : Nat.log 2 2 = 1 := Nat.log_eq_one_iff'.2 ⟨le_rfl, by norm_num⟩
  unfold logDef_136
  rw [hl, mul_comm (50 * d * (1 + 2) * 2 ^ 2), pow_mul 2]
  refine (((AuxNs1162.const (a := 4) h_step_38790 1 (by norm_num)).mul (hc.pow _)).mul
    (((((AuxNs1162.const (a := 128 * 2 ^ 3) h_step_38790 3 (by norm_num)).mul hc').mul (hb.pow 4)).mul
        (hE.pow 4)).pow _)).mono
    (by omega) ?_
  omega

end aux_sym_4781.AuxNs1710
