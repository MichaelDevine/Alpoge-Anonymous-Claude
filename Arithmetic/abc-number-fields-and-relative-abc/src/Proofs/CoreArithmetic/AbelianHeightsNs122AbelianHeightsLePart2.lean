import Proofs.WittSubspace.RelativeFormDefsOrderPart2

namespace Arithmetic2.RelativeForm.AbelianHeightsNs122
open Arithmetic2.One Arithmetic2.V.WittSubspaceNs66

theorem abelian_heights_le_lem_744 (d : ℕ) : 6 ≤ wittSubspaceDef_38 d := by
  unfold wittSubspaceDef_38
  have h : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  exact h.trans (Nat.le_self_pow (by norm_num) _)

theorem abelian_heights_le_lem_1006 (d : ℕ) : 16 * d ^ 2 ≤ wittSubspaceDef_38 d := by
  unfold wittSubspaceDef_38
  have h1 : d ≤ (d + 3).factorial := le_trans (by omega) (Nat.self_le_factorial _)
  have h2 : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have h3 : 16 ≤ (d + 3).factorial ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  calc 16 * d ^ 2 ≤ (d + 3).factorial ^ 4 * (d + 3).factorial ^ 2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left h1 2)
    _ = (d + 3).factorial ^ 6 := by ring

private lemma abelian_heights_le_lem_894 (d : ℕ) : wittSubspaceDef_38 d ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := by
  unfold wittSubspaceDef_38
  have h : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) :=
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((d + 3) * (d + 3)) := by rw [← pow_mul]
  calc (d + 3).factorial ^ 6 ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul, mul_comm]

private lemma abelian_heights_le_lem_512 (d L : ℕ) : 6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7 ≤
    2 ^ (L + 8 * (d + 3)) := by
  have hu : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul hu.le hu.le
  have h_dvd_hyp_98 : 2 ^ (2 * (d + 3) + 4) ≤ 2 ^ (8 * (d + 3)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_norm_lt_hyp_22 : 6 * ((d + 3) * (d + 3)) + 10 ≤ 2 ^ (8 * (d + 3)) := by
    have h1 : 1 ≤ 2 ^ (2 * (d + 3)) := Nat.one_le_two_pow
    rw [pow_add] at h_dvd_hyp_98; omega
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; nlinarith

private lemma core_arithmetic_le_lem_4906 (d L : ℕ) :
    max (2 ^ 2 ^ L) (wittSubspaceDef_38 d) ≤ 2 ^ (2 ^ L + 6 * ((d + 3) * (d + 3))) ∧
      2 ^ L + 6 * ((d + 3) * (d + 3)) + 7 ≤ 2 ^ (L + 8 * (d + 3)) := by
  refine ⟨max_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)) ?_, ?_⟩
  · exact (abelian_heights_le_lem_894 d).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
  · have := abelian_heights_le_lem_512 d L
    omega

theorem abelian_heights_le_lem_334 (d n L : ℕ) :
    10 ^ 12 * (L + 8 * (d + 3) + 1) ≤ abelianHeightsDef_446 d n L ∧ 4 * (n + 2) * wittSubspaceDef_38 d ≤
        abelianHeightsDef_446 d n L := by
  have hC := abelian_heights_le_lem_744 d
  unfold abelianHeightsDef_446 wittSubspaceDef_372
  have hA : wittSubspaceDef_38 d ≤ (wittSubspaceDef_38 d ^ 3 + 1) ^ 3 :=
    calc wittSubspaceDef_38 d ≤ wittSubspaceDef_38 d ^ 3 := Nat.le_self_pow (by norm_num) _
      _ ≤ wittSubspaceDef_38 d ^ 3 + 1 := Nat.le_succ _
      _ ≤ (wittSubspaceDef_38 d ^ 3 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hA1 : 1 ≤ (wittSubspaceDef_38 d ^ 3 + 1) ^ 3 := le_trans (by omega) hA
  constructor
  · calc 10 ^ 12 * (L + 8 * (d + 3) + 1) = 10 ^ 12 * 1 * 1 * (L + 8 * (d + 3) + 1) := by ring
      _ ≤ 10 ^ 12 * (wittSubspaceDef_38 d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) :=    by
        gcongr; omega
  · calc 4 * (n + 2) * wittSubspaceDef_38 d ≤ 10 ^ 12 * wittSubspaceDef_38 d * (2 * (n + 2)) * 1 := by
          nlinarith [Nat.zero_le ((n + 2) * wittSubspaceDef_38 d)]
      _ ≤ 10 ^ 12 * (wittSubspaceDef_38 d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) := by
        gcongr; omega

theorem core_arithmetic_le_lem_3058 (d L : ℕ) :
    2 * max (2 ^ 2 ^ L) (wittSubspaceDef_38 d) + 1 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := by
  obtain ⟨hg, hB⟩ := core_arithmetic_le_lem_4906 d L
  generalize max (2 ^ 2 ^ L) (wittSubspaceDef_38 d) = g at hg
  generalize 2 ^ L + 6 * ((d + 3) * (d + 3)) = B at hg hB
  have h1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have h2 : 2 ^ (B + 2) = 2 ^ B * 4 := by rw [pow_add]; norm_num
  calc 2 * g + 1 ≤ 2 ^ (B + 2) := by omega
    _ ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem core_arithmetic_le_lem_6584 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsCoreArithmeticLePred296) (d n L : ℕ) :
    artinGaloisDef_40 d 3 (max (2 ^ 2 ^ L) (wittSubspaceDef_38 d)) ≤ 2 ^ 2 ^ abelianHeightsDef_446 d n L := by
  have h_step_hyp_24042 : artinGaloisDef_40 d 3 (max (2 ^ 2 ^ L) (wittSubspaceDef_38 d)) =
      (coreArithmeticDef_1626 d)^[9 ^ 3] (max (2 ^ 2 ^ L) (wittSubspaceDef_38 d)) := rfl
  have core_arithmetic_le_of_exp_norm_lem := (witt_subspace_eq_of_mvpoly_poly_lem_350 d).2.1 (9 ^ 3) (max (2 ^ 2 ^ L) (wittSubspaceDef_38 d))
  rw [← h_step_hyp_24042] at core_arithmetic_le_of_exp_norm_lem
  have hS := (abelian_heights_le_lem_334 d n L).1
  obtain ⟨hg, hB⟩ := core_arithmetic_le_lem_4906 d L
  have h_step_hyp_38314 : d + 2 ≤ 2 ^ L + 6 * ((d + 3) * (d + 3)) := by
    have : d + 2 ≤ 6 * ((d + 3) * (d + 3)) := by nlinarith
    exact le_trans this (Nat.le_add_left _ _)
  generalize artinGaloisDef_40 d 3 (max (2 ^ 2 ^ L) (wittSubspaceDef_38 d)) = v at core_arithmetic_le_of_exp_norm_lem ⊢
  generalize max (2 ^ 2 ^ L) (wittSubspaceDef_38 d) = g at hg core_arithmetic_le_of_exp_norm_lem
  generalize 2 ^ L + 6 * ((d + 3) * (d + 3)) = B at hg hB h_step_hyp_38314
  generalize abelianHeightsDef_446 d n L = T at hS ⊢
  generalize hk : 2 * 9 ^ 3 = k at core_arithmetic_le_of_exp_norm_lem
  have hk' : k = 1458 := by rw [← hk]; norm_num
  have h_lt_hyp_64 : B < 2 ^ B := Nat.lt_two_pow_self
  have hbase : d + g + 2 ≤ 2 ^ (B + 1) := by
    have : 2 ^ (B + 1) = 2 ^ B * 2 := pow_succ _ _
    omega
  have hE : (d + 11) ^ k ≤ 2 ^ ((d + 11) * k) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hB1 : B + 1 ≤ 2 ^ (L + 8 * (d + 3)) := by omega
  have h_mem_hyp_2636 : L + 8 * (d + 3) + (d + 11) * k ≤ T := by subst hk'; omega
  have matrix_linear_eq_lem_5150 : (B + 1) * (d + 11) ^ k ≤ 2 ^ T :=
    calc (B + 1) * (d + 11) ^ k ≤ 2 ^ (L + 8 * (d + 3)) * 2 ^ ((d + 11) * k) :=
          Nat.mul_le_mul hB1 hE
      _ = 2 ^ (L + 8 * (d + 3) + (d + 11) * k) := by rw [← pow_add]
      _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) h_mem_hyp_2636
  calc v ≤ (d + g + 2) ^ (d + 11) ^ k := core_arithmetic_le_of_exp_norm_lem
    _ ≤ (2 ^ (B + 1)) ^ (d + 11) ^ k := Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((B + 1) * (d + 11) ^ k) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ T := Nat.pow_le_pow_right (by norm_num) matrix_linear_eq_lem_5150

theorem abs_le_lem_356 (d n L : ℕ) (h : d + n + 2 ≤ L) : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) :=
  calc 2 * (n + 2) ≤ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (n + 3) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma abelian_heights_le_lem_550 (m j : ℕ) : (m + 2) * (j + 1) ≤ (m + 2) ^ (j + 1) := by
  have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ (m + 2) ^ j := Nat.pow_le_pow_left (by omega) j
  calc (m + 2) * (j + 1) ≤ (m + 2) * (m + 2) ^ j := Nat.mul_le_mul_left _ (h1.trans h2)
    _ = (m + 2) ^ (j + 1) := by rw [pow_succ, mul_comm]

theorem core_arithmetic_le_lem_4866 {Q G M : ℕ} (h : G ≤ 2 ^ 2 ^ M) : (Q + 1) * G ≤ (Q + 2) ^ 2 ^ 2 ^ M := by
  have h1 : 1 ≤ 2 ^ 2 ^ M := Nat.one_le_two_pow
  have h2 := abelian_heights_le_lem_550 Q (2 ^ 2 ^ M - 1)
  rw [Nat.sub_add_cancel h1] at h2
  exact le_trans (Nat.mul_le_mul (Nat.le_succ _) h) h2

theorem core_arithmetic_le_lem_2590 (Q M : ℕ) : M ≤ (Q + 2) ^ 2 ^ 2 ^ M :=
  calc M ≤ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ 2 ^ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ (Q + 2) ^ 2 ^ 2 ^ M := Nat.pow_le_pow_left (show 2 ≤ Q + 2 by omega) _

end Arithmetic2.RelativeForm.AbelianHeightsNs122
