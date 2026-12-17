import Proofs.Weierstrass.WeierstrassPrime2

namespace aux_sym_5167.AuxNs404.AuxNs2272

open AuxNs3019

def logDef_87 (d D : ℕ) : ℕ := 2 ^ 2 ^ (252500 * 2 ^ d + 8) * (2 + Nat.log 2 D) ^ 120

theorem aux_le_lem_464 {T K c d A L : ℕ} (hT : T ≤ A) (hK : K ≤ A) (hc : c ≤ A) (hd : 120 * d + 1 ≤ A)
    (hA : 202 ≤ A) (hL : 1 ≤ L) :
    T + 120 * d + 1 + K + c * (2 * (d + 100 * A * L)) ^ 120 ≤ A ^ 256 * L ^ 120 := by
  have h_step_42221 : A ≤ A * L := Nat.le_mul_of_pos_right _ hL
  have h1 : 2 * (d + 100 * A * L) ≤ A ^ 2 * L := by
    have : 202 * (A * L) ≤ A * (A * L) := Nat.mul_le_mul_right _ hA
    calc 2 * (d + 100 * A * L) = 2 * d + 200 * (A * L) := by ring
      _ ≤ A * (A * L) := by omega
      _ = A ^ 2 * L := by ring
  have h2 : c * (2 * (d + 100 * A * L)) ^ 120 ≤ A ^ 241 * L ^ 120 :=
    calc _ ≤ A * (A ^ 2 * L) ^ 120 := Nat.mul_le_mul hc (Nat.pow_le_pow_left h1 _)
      _ = A ^ 241 * L ^ 120 := by ring
  have h3 : A ≤ A ^ 241 * L ^ 120 :=
    (Nat.le_self_pow (by norm_num) A).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL))
  have h4 : 4 * (A ^ 241 * L ^ 120) ≤ A ^ 15 * (A ^ 241 * L ^ 120) :=
    Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_self_pow (by norm_num) A))
  calc _ ≤ 4 * (A ^ 241 * L ^ 120) := by omega
    _ ≤ A ^ 15 * (A ^ 241 * L ^ 120) := h4
    _ = A ^ 256 * L ^ 120 := by ring

def auxDef_2559 (k : ℕ) : ℕ := 2 ^ 2 ^ k

theorem aux_le_lem_7156 {m n : ℕ} (h : m ≤ n) : auxDef_2559 m ≤ auxDef_2559 n :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem aux_eq_lem_16153 : auxDef_12270 = auxDef_2559 2170 := rfl

theorem log_le_lem_89 {c d D E : ℕ} (hK : (c * 2 ^ 120 * (42 * 120) ^ (21 * 120)) ^ 2 ≤ auxDef_2559 17)
    (hc : c ≤ auxDef_2559 17) (hE : 2170 ≤ E) (hd : 120 * d + 1 ≤ E) :
    auxDef_4101 c 120 d (auxDef_2559 E) D ≤ auxDef_2559 (E + 8) * (2 + Nat.log 2 D) ^ 120 := by
  have h_step_16774 := aux_le_lem_7156 (show 17 ≤ E by omega)
  have h_step_266 : E ≤ auxDef_2559 E := (Nat.lt_two_pow_self (n := E)).le.trans Nat.lt_two_pow_self.le
  have h_step_21241 : auxDef_2559 (E + 8) = auxDef_2559 E ^ 256 := by
    unfold auxDef_2559
    rw [pow_add 2 E 8, pow_mul]
    norm_num
  rw [h_step_21241]
  exact aux_le_lem_464 (aux_eq_lem_16153.le.trans (aux_le_lem_7156 hE)) (hK.trans h_step_16774) (hc.trans h_step_16774)
    (hd.trans h_step_266) (le_trans (le_trans (by norm_num) hE) h_step_266) (le_trans one_le_two (Nat.le_add_right _ _))

theorem aux_le_lem_314 (d D : ℕ) : bound d D ≤ logDef_87 d D := by
  have hd : d < 2 ^ d := Nat.lt_two_pow_self
  have hA : auxDef_5791 d 99 = auxDef_2559 (252500 * 2 ^ d) :=
    congrArg auxDef_2559 (by ring : 2500 * 2 ^ d * (99 + 2) = 252500 * 2 ^ d)
  unfold bound
  rw [hA]
  exact log_le_lem_89 (by decide +kernel) (by decide +kernel) (by omega) (by omega)

theorem aux_lem_9061 : weierstrassNumberFieldFinrankDef_56 logDef_87 := fun F _ _ W p hΔ h_step_35176 hp hB hD =>
  aux_lem_30258 F W p hΔ h_step_35176 hp ((aux_le_lem_314 _ _).trans_lt hB) hD

end aux_sym_5167.AuxNs404.AuxNs2272
