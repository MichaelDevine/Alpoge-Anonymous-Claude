import Proofs.NumberField.NumberFieldPlaceMvpoly133

namespace aux_sym_5167.AuxNs108.AuxNs1516
open aux_sym_5167.One aux_sym_5167.V.AuxNs391

theorem aux_le_lem_6787 (d : ℕ) : 6 ≤ aux_sym_471 d := by
  unfold aux_sym_471
  have h : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  exact h.trans (Nat.le_self_pow (by norm_num) _)

theorem aux_le_lem_9055 (d : ℕ) : 16 * d ^ 2 ≤ aux_sym_471 d := by
  unfold aux_sym_471
  have h1 : d ≤ (d + 3).factorial := le_trans (by omega) (Nat.self_le_factorial _)
  have h2 : 6 ≤ (d + 3).factorial :=
    calc 6 = (3 : ℕ).factorial := rfl
      _ ≤ (d + 3).factorial := Nat.factorial_le (by omega)
  have h3 : 16 ≤ (d + 3).factorial ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  calc 16 * d ^ 2 ≤ (d + 3).factorial ^ 4 * (d + 3).factorial ^ 2 :=
        Nat.mul_le_mul h3 (Nat.pow_le_pow_left h1 2)
    _ = (d + 3).factorial ^ 6 := by ring

private lemma aux_le_lem_8147 (d : ℕ) : aux_sym_471 d ≤ 2 ^ (6 * ((d + 3) * (d + 3))) := by
  unfold aux_sym_471
  have h : (d + 3).factorial ≤ 2 ^ ((d + 3) * (d + 3)) :=
    calc (d + 3).factorial ≤ (d + 3) ^ (d + 3) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (d + 3)) ^ (d + 3) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ ((d + 3) * (d + 3)) := by rw [← pow_mul]
  calc (d + 3).factorial ^ 6 ≤ (2 ^ ((d + 3) * (d + 3))) ^ 6 := Nat.pow_le_pow_left h 6
    _ = 2 ^ (6 * ((d + 3) * (d + 3))) := by rw [← pow_mul, mul_comm]

private lemma aux_le_lem_4405 (d L : ℕ) : 6 * ((d + 3) * (d + 3)) + 3 * 2 ^ L + 7 ≤
    2 ^ (L + 8 * (d + 3)) := by
  have hu : d + 3 < 2 ^ (d + 3) := Nat.lt_two_pow_self
  have hsq : (d + 3) * (d + 3) ≤ 2 ^ (2 * (d + 3)) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul hu.le hu.le
  have h_step_21241 : 2 ^ (2 * (d + 3) + 4) ≤ 2 ^ (8 * (d + 3)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_step_17156 : 6 * ((d + 3) * (d + 3)) + 10 ≤ 2 ^ (8 * (d + 3)) := by
    have h1 : 1 ≤ 2 ^ (2 * (d + 3)) := Nat.one_le_two_pow
    rw [pow_add] at h_step_21241; omega
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  rw [pow_add]; nlinarith

private lemma aux_le_lem_7599 (d L : ℕ) :
    max (2 ^ 2 ^ L) (aux_sym_471 d) ≤ 2 ^ (2 ^ L + 6 * ((d + 3) * (d + 3))) ∧
      2 ^ L + 6 * ((d + 3) * (d + 3)) + 7 ≤ 2 ^ (L + 8 * (d + 3)) := by
  refine ⟨max_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)) ?_, ?_⟩
  · exact (aux_le_lem_8147 d).trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))
  · have := aux_le_lem_4405 d L
    omega

theorem aux_le_lem_2642 (d n L : ℕ) :
    10 ^ 12 * (L + 8 * (d + 3) + 1) ≤ auxDef_7008 d n L ∧ 4 * (n + 2) * aux_sym_471 d ≤
        auxDef_7008 d n L := by
  have hC := aux_le_lem_6787 d
  unfold auxDef_7008 auxDef_4408
  have hA : aux_sym_471 d ≤ (aux_sym_471 d ^ 3 + 1) ^ 3 :=
    calc aux_sym_471 d ≤ aux_sym_471 d ^ 3 := Nat.le_self_pow (by norm_num) _
      _ ≤ aux_sym_471 d ^ 3 + 1 := Nat.le_succ _
      _ ≤ (aux_sym_471 d ^ 3 + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hA1 : 1 ≤ (aux_sym_471 d ^ 3 + 1) ^ 3 := le_trans (by omega) hA
  constructor
  · calc 10 ^ 12 * (L + 8 * (d + 3) + 1) = 10 ^ 12 * 1 * 1 * (L + 8 * (d + 3) + 1) := by ring
      _ ≤ 10 ^ 12 * (aux_sym_471 d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) :=    by
        gcongr; omega
  · calc 4 * (n + 2) * aux_sym_471 d ≤ 10 ^ 12 * aux_sym_471 d * (2 * (n + 2)) * 1 := by
          nlinarith [Nat.zero_le ((n + 2) * aux_sym_471 d)]
      _ ≤ 10 ^ 12 * (aux_sym_471 d ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) := by
        gcongr; omega

theorem aux_le_lem_4681 (d L : ℕ) :
    2 * max (2 ^ 2 ^ L) (aux_sym_471 d) + 1 ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := by
  obtain ⟨hg, hB⟩ := aux_le_lem_7599 d L
  generalize max (2 ^ 2 ^ L) (aux_sym_471 d) = g at hg
  generalize 2 ^ L + 6 * ((d + 3) * (d + 3)) = B at hg hB
  have h1 : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have h2 : 2 ^ (B + 2) = 2 ^ B * 4 := by rw [pow_add]; norm_num
  calc 2 * g + 1 ≤ 2 ^ (B + 2) := by omega
    _ ≤ 2 ^ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem aux_le_lem_10311 (aux_sym_8186 : auxDef_8382) (d n L : ℕ) :
    aux_sym_217 d 3 (max (2 ^ 2 ^ L) (aux_sym_471 d)) ≤ 2 ^ 2 ^ auxDef_7008 d n L := by
  have h_step_21305 : aux_sym_217 d 3 (max (2 ^ 2 ^ L) (aux_sym_471 d)) =
      (aux_sym_6031 d)^[9 ^ 3] (max (2 ^ 2 ^ L) (aux_sym_471 d)) := rfl
  have aux_sym_6565 := (aux_sym_8186 d).2.1 (9 ^ 3) (max (2 ^ 2 ^ L) (aux_sym_471 d))
  rw [← h_step_21305] at aux_sym_6565
  have hS := (aux_le_lem_2642 d n L).1
  obtain ⟨hg, hB⟩ := aux_le_lem_7599 d L
  have h_step_33835 : d + 2 ≤ 2 ^ L + 6 * ((d + 3) * (d + 3)) := by
    have : d + 2 ≤ 6 * ((d + 3) * (d + 3)) := by nlinarith
    exact le_trans this (Nat.le_add_left _ _)
  generalize aux_sym_217 d 3 (max (2 ^ 2 ^ L) (aux_sym_471 d)) = v at aux_sym_6565 ⊢
  generalize max (2 ^ 2 ^ L) (aux_sym_471 d) = g at hg aux_sym_6565
  generalize 2 ^ L + 6 * ((d + 3) * (d + 3)) = B at hg hB h_step_33835
  generalize auxDef_7008 d n L = T at hS ⊢
  generalize hk : 2 * 9 ^ 3 = k at aux_sym_6565
  have hk' : k = 1458 := by rw [← hk]; norm_num
  have h_step_2064 : B < 2 ^ B := Nat.lt_two_pow_self
  have hbase : d + g + 2 ≤ 2 ^ (B + 1) := by
    have : 2 ^ (B + 1) = 2 ^ B * 2 := pow_succ _ _
    omega
  have hE : (d + 11) ^ k ≤ 2 ^ ((d + 11) * k) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  have hB1 : B + 1 ≤ 2 ^ (L + 8 * (d + 3)) := by omega
  have h_step_33949 : L + 8 * (d + 3) + (d + 11) * k ≤ T := by subst hk'; omega
  have aux_sym_4200 : (B + 1) * (d + 11) ^ k ≤ 2 ^ T :=
    calc (B + 1) * (d + 11) ^ k ≤ 2 ^ (L + 8 * (d + 3)) * 2 ^ ((d + 11) * k) :=
          Nat.mul_le_mul hB1 hE
      _ = 2 ^ (L + 8 * (d + 3) + (d + 11) * k) := by rw [← pow_add]
      _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) h_step_33949
  calc v ≤ (d + g + 2) ^ (d + 11) ^ k := aux_sym_6565
    _ ≤ (2 ^ (B + 1)) ^ (d + 11) ^ k := Nat.pow_le_pow_left hbase _
    _ = 2 ^ ((B + 1) * (d + 11) ^ k) := by rw [← pow_mul]
    _ ≤ 2 ^ 2 ^ T := Nat.pow_le_pow_right (by norm_num) aux_sym_4200

theorem aux_le_lem_1571 (d n L : ℕ) (h : d + n + 2 ≤ L) : 2 * (n + 2) ≤ 2 ^ (L + 8 * (d + 3)) :=
  calc 2 * (n + 2) ≤ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
    _ = 2 ^ (n + 3) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (L + 8 * (d + 3)) := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma aux_le_lem_4924 (m j : ℕ) : (m + 2) * (j + 1) ≤ (m + 2) ^ (j + 1) := by
  have h1 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
  have h2 : 2 ^ j ≤ (m + 2) ^ j := Nat.pow_le_pow_left (by omega) j
  calc (m + 2) * (j + 1) ≤ (m + 2) * (m + 2) ^ j := Nat.mul_le_mul_left _ (h1.trans h2)
    _ = (m + 2) ^ (j + 1) := by rw [pow_succ, mul_comm]

theorem aux_le_lem_7534 {Q G M : ℕ} (h : G ≤ 2 ^ 2 ^ M) : (Q + 1) * G ≤ (Q + 2) ^ 2 ^ 2 ^ M := by
  have h1 : 1 ≤ 2 ^ 2 ^ M := Nat.one_le_two_pow
  have h2 := aux_le_lem_4924 Q (2 ^ 2 ^ M - 1)
  rw [Nat.sub_add_cancel h1] at h2
  exact le_trans (Nat.mul_le_mul (Nat.le_succ _) h) h2

theorem aux_le_lem_3904 (Q M : ℕ) : M ≤ (Q + 2) ^ 2 ^ 2 ^ M :=
  calc M ≤ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ 2 ^ 2 ^ 2 ^ M := Nat.lt_two_pow_self.le
    _ ≤ (Q + 2) ^ 2 ^ 2 ^ M := Nat.pow_le_pow_left (show 2 ≤ Q + 2 by omega) _

end aux_sym_5167.AuxNs108.AuxNs1516
