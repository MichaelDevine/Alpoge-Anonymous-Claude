import Proofs.General.AuxLemmas1145

namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781

private theorem aux_le_lem_9917 {k n : ℕ} (h : 2 * k ≤ n) :
    2 * (4 ^ k - 1) ≤ 2 ^ (n + 1) := by
  have h4 : 4 ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  have hle : 2 ^ (2 * k) ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
  rw [pow_succ]
  omega

theorem aux_lem_30781 : auxDef_5225 := by
  intro d q t _
  unfold auxDef_10095 auxDef_6124 AuxNs477.AuxNs306.auxDef_9730 AuxNs477.AuxNs306.auxDef_716
  calc 2 * (4 ^ ((auxDef_8679 q t + (q + 4) + 1) / 2) - 1)
      ≤ 2 ^ (auxDef_8679 q t + q + 5 + 1) := aux_le_lem_9917 (by omega)
    _ ≤ 2 ^ (d + q + auxDef_8679 q t + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
