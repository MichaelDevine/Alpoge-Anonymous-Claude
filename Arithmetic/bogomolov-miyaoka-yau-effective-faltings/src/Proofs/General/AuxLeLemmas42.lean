module
public import Proofs.Computability.Computable26

@[expose] public section

namespace aux_sym_5167.AuxNs477.AuxNs306

namespace AuxNs2702

theorem aux_le_lem_286 (q : ℕ) : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self

end AuxNs2702

theorem aux_lem_17149 : AuxNs2702 := by
  intro q
  have h := AuxNs2702.aux_le_lem_286 q
  unfold auxDef_716 auxDef_7654
  constructor
  · calc 8 * (q + 1) * 2 = 16 * (q + 1) := by ring
      _ ≤ 16 * 2 ^ q := Nat.mul_le_mul_left 16 h
      _ = 2 ^ (q + 4) := by ring
  · calc 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((q + 4 + 1) * 2) = (q + 1) * 2 ^ (2 * q + 16) := by ring
      _ ≤ 2 ^ q * 2 ^ (2 * q + 16) := Nat.mul_le_mul_right _ h
      _ = 2 ^ (3 * q + 16) := by ring

end aux_sym_5167.AuxNs477.AuxNs306
