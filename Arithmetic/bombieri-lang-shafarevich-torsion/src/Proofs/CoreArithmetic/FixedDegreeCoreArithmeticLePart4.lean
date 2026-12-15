import Proofs.CoreArithmetic.FixedDegreeCoreArithmetic2110

namespace Arithmetic2.FixedDegree

private theorem core_arithmetic_le_lem_3900 {a b : ℕ} (h : a ≤ b) : 2 ^ 2 ^ a ≤ 2 ^ 2 ^ b :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private theorem core_arithmetic_le_lem_5598 (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    absDef_480 d n L ≤ absDef_480 d n L' := by
  unfold absDef_480 wittSubspaceDef_362
  exact Nat.mul_le_mul_left _ (by omega)

private theorem core_arithmetic_lt_lem_868 (d n L : ℕ) : L < absDef_480 d n L := by
  unfold absDef_480 wittSubspaceDef_362
  calc L < L + 8 * (d + 3) + 1 := by omega
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

private theorem core_arithmetic_le_lem_2612 (h_step_hyp_55878 : IsCoreArithmeticLePred160) (d L : ℕ) :
    (coreArithmeticDef_2668 d L + 1) ^ (d + 1) ≤ 2 ^ 2 ^ (L + coreArithmeticDef_2110 d) :=
  ((Nat.pow_le_pow_left (by omega) _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))).trans (h_step_hyp_55878 d L)

private theorem core_arithmetic_le_lem_1024 (h_eq_hyp_8428 : IsCoreArithmeticLePred12) (h_step_hyp_55878 : IsCoreArithmeticLePred160) (n d L : ℕ) :
    IsAbsPropPred10 d n 0 L ≤ 2 ^ 2 ^ (L + coreArithmeticDef_2110 d) := by
  have h : IsAbsPropPred10 d n 0 L ≤ coreArithmeticDef_2668 d L := by
    rw [IsAbsPropPred10]
    exact h_eq_hyp_8428 d _ _ (core_arithmetic_le_lem_3900 (Nat.le_add_right L (8 * (d + 3))))
  calc IsAbsPropPred10 d n 0 L ≤ coreArithmeticDef_2668 d L + 2 := by omega
    _ ≤ (coreArithmeticDef_2668 d L + 2) ^ (d + 3) := Nat.le_self_pow (by omega) _
    _ ≤ _ := h_step_hyp_55878 d L

private theorem core_arithmetic_le_lem_436 {a b c A s : ℕ} (ha : a ≤ 2 ^ 2 ^ A) (hb : b ≤ 2 ^ 2 ^ A)
    (hc : c ≤ 2 ^ 2 ^ (A + s + 2)) : a * b * c ≤ 2 ^ 2 ^ (A + (s + 1) + 2) := by
  have h_step_hyp_6654 : 2 ^ A + 2 ^ A ≤ 2 ^ (A + s + 2) := by
    rw [← two_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hTop : 2 ^ (A + (s + 1) + 2) = 2 ^ (A + s + 2) + 2 ^ (A + s + 2) := by
    rw [show A + (s + 1) + 2 = A + s + 2 + 1 by omega, pow_succ]
    ring
  calc a * b * c ≤ 2 ^ 2 ^ A * 2 ^ 2 ^ A * 2 ^ 2 ^ (A + s + 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    _ = 2 ^ (2 ^ A + 2 ^ A + 2 ^ (A + s + 2)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem abs_eq_lem_122 : IsCoreArithmeticEqPred1118 := by
  intro h_eq_hyp_8428 h_step_hyp_55878 d n s
  induction s with
  | zero =>
    intro L
    have h := core_arithmetic_lt_lem_868 d n (L + (0 + 1) * coreArithmeticDef_2110 d)
    exact (core_arithmetic_le_lem_1024 h_eq_hyp_8428 h_step_hyp_55878 n d L).trans (core_arithmetic_le_lem_3900 (by omega))
  | succ s ih =>
    intro L
    have h_step_hyp_6282 : L + coreArithmeticDef_2110 d + (s + 1) * coreArithmeticDef_2110 d = L + (s + 1 + 1) * coreArithmeticDef_2110 d := by
      ring
    have h_eq_hyp_2990 := ih (L + coreArithmeticDef_2110 d)
    rw [h_step_hyp_6282] at h_eq_hyp_2990
    have h_le_hyp_930 : L + coreArithmeticDef_2110 d ≤ L + (s + 1 + 1) * coreArithmeticDef_2110 d := by nlinarith
    have h_eq_hyp_5778 := core_arithmetic_lt_lem_868 d n (L + (s + 1 + 1) * coreArithmeticDef_2110 d)
    rw [IsAbsPropPred10]
    exact core_arithmetic_le_lem_436 (core_arithmetic_le_lem_3900 (core_arithmetic_le_lem_5598 d n (by omega)))
      ((core_arithmetic_le_lem_2612 h_step_hyp_55878 d L).trans (core_arithmetic_le_lem_3900 (by omega))) h_eq_hyp_2990

end Arithmetic2.FixedDegree
