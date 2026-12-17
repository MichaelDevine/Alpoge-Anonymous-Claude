import Proofs.NumberField.NumberFieldMvpolyPoly93

namespace aux_sym_5167.AuxNs409.AuxNs3282

namespace AuxNs4845

theorem aux_le_lem_10525 (r n : ℕ) (hn : 1 ≤ n) :
    auxDef_811 r n + 1 ≤ (r + 1) * n * (auxDef_2815 r n + 1) := by
  have hk : 1 ≤ (r + 1) * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero r) (by omega))
  unfold auxDef_811
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem aux_le_lem_2024 (r n : ℕ) (hn : 1 ≤ n) :
    (auxDef_811 r n + 1) ^ r ≤ auxDef_2815 r n * (auxDef_2815 r n + 1) ^ r := by
  calc (auxDef_811 r n + 1) ^ r ≤ ((r + 1) * n * (auxDef_2815 r n + 1)) ^ r :=
        Nat.pow_le_pow_left (aux_le_lem_10525 r n hn) r
    _ = auxDef_2815 r n * (auxDef_2815 r n + 1) ^ r := by rw [mul_pow]; rfl

end AuxNs4845

theorem aux_decl_781 : AuxNs4845 := by
  intro r n hn
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  calc (auxDef_811 r n + 1) ^ r ≤ auxDef_2815 r n * (auxDef_2815 r n + 1) ^ r :=
        AuxNs4845.aux_le_lem_2024 r n hn
    _ < (auxDef_2815 r n + 1) * (auxDef_2815 r n + 1) ^ r :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos (Nat.succ_pos _) r)
    _ = (auxDef_2815 r n + 1) ^ r * (auxDef_2815 r n + 1) := Nat.mul_comm _ _

end aux_sym_5167.AuxNs409.AuxNs3282
