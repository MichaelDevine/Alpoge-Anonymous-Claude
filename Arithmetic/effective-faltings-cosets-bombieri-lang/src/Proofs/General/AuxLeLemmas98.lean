import Proofs.General.AuxLemmas1132

namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
open aux_sym_5167.AuxNs477

namespace AuxNs5566

theorem aux_le_lem_5149 {y : ℕ} (hy : 20 ≤ y) : (y ^ 2 + 10) * (y + 1) + 1 ≤ 2 ^ y := by
  induction y, hy using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have h3 : 20 * n ^ 2 ≤ n ^ 3 := by
      have := Nat.mul_le_mul_right (n ^ 2) hn
      nlinarith [this]
    rw [h2]
    nlinarith [ih, hn, h3]

theorem aux_eq_lem_1439 (q t : ℕ) : auxDef_8679 q t = 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
  simp only [auxDef_8679, auxDef_3824, AuxNs306.auxDef_10092, AuxNs306.auxDef_8804, AuxNs306.auxDef_716, AuxNs306.auxDef_7654]
  ring

theorem aux_le_lem_4427 (d : ℕ) {q : ℕ} (t : ℕ) (hq : 3 ≤ q) :
    auxDef_4097 q t ≤ auxDef_6124 d q t ∧ 20 ≤ auxDef_6124 d q t := by
  have hl := aux_eq_lem_1439 q t
  have h1 : 6 * q * (t + 1) ≤ 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
    nlinarith [Nat.zero_le t, Nat.zero_le q]
  have h2 : 6 * 1 * 4 * 62 ≤ 6 * (t + 1) * (q + 1) * (7 * q + 41) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)) (by omega)
  simp only [auxDef_4097, auxDef_6124, hl]
  omega

end AuxNs5566

theorem aux_lem_11102 : AuxNs5566 := by
  intro d q t hq hm
  obtain ⟨hr, hy⟩ := AuxNs5566.aux_le_lem_4427 d t hq
  set y := auxDef_6124 d q t with h_step_11123
  have hd : d ≤ y := by simp only [h_step_11123, auxDef_6124]; omega
  have hm' : auxDef_10095 q t ≤ 2 ^ (y + 5) := by
    rw [pow_succ] at hm
    omega
  have h_step_6521 := AuxNs5566.aux_le_lem_5149 hy
  have hsq : auxDef_4097 q t ^ 2 + 10 ≤ y ^ 2 + 10 := by
    have := Nat.pow_le_pow_left hr 2
    omega
  have aux_sym_8200 : (auxDef_4097 q t ^ 2 + 10) * (d + 1) ≤ (y ^ 2 + 10) * (y + 1) :=
    Nat.mul_le_mul hsq (by omega)
  have h_step_19888 : auxDef_3782 d q t ≤ 2 ^ (y + 6) := by
    have h5 : 2 ^ (y + 5) = 2 ^ y * 32 := by rw [pow_add]; norm_num
    have aux_sym_10106 : 2 ^ (y + 6) = 2 ^ y * 64 := by rw [pow_add]; norm_num
    simp only [auxDef_3782]
    omega
  calc auxDef_3782 d q t ^ 4 ≤ (2 ^ (y + 6)) ^ 4 := Nat.pow_le_pow_left h_step_19888 4
    _ = 2 ^ (4 * y + 24) := by rw [← pow_mul]; ring_nf
    _ ≤ 2 ^ (4 * y + 40) := Nat.pow_le_pow_right (by norm_num) (by omega)

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
