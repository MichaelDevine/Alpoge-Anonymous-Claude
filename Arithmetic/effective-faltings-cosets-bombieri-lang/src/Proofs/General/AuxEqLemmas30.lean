import Proofs.General.AuxLemmas1145

namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
open aux_sym_5167.AuxNs477

namespace AuxNs3671

theorem aux_eq_lem_1439 (q t : ℕ) : auxDef_8679 q t = 6 * (t + 1) * (q + 1) * (7 * q + 41) := by
  simp only [auxDef_8679, auxDef_3824, AuxNs306.auxDef_10092, AuxNs306.auxDef_8804, AuxNs306.auxDef_716, AuxNs306.auxDef_7654]
  ring

theorem aux_le_lem_8490 (q : ℕ) : 6 * (q + 1) * (7 * q + 41) ≤ 50 * (q + 6) ^ 2 := by
  nlinarith [Nat.zero_le q]

end AuxNs3671

theorem aux_lem_12816 : AuxNs3671 := by
  intro d q t
  have h1 := AuxNs3671.aux_le_lem_8490 q
  have h2 : (t + 1) * (6 * (q + 1) * (7 * q + 41)) ≤ (t + 1) * (50 * (q + 6) ^ 2) :=
    Nat.mul_le_mul_left _ h1
  have h3 : q + 300 ≤ 50 * (q + 6) ^ 2 := by nlinarith [Nat.zero_le q]
  rw [auxDef_6124, AuxNs3671.aux_eq_lem_1439]
  nlinarith [h2, h3]

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
