import Proofs.NumberField.NumberFieldMvpolyPoly93

namespace aux_sym_5167.AuxNs409.AuxNs3282

private theorem aux_le_lem_9899 {r n : ℕ} (h : r + 1 ≤ n) : auxDef_2815 r n ≤ (n + 2) ^ (2 * n) := by
  unfold auxDef_2815
  have hb : (r + 1) * n ≤ (n + 2) ^ 2 := by nlinarith
  calc ((r + 1) * n) ^ r ≤ ((n + 2) ^ 2) ^ r := Nat.pow_le_pow_left hb r
    _ ≤ ((n + 2) ^ 2) ^ n := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = (n + 2) ^ (2 * n) := by rw [← pow_mul]

private theorem aux_le_lem_10525 {r n : ℕ} (h : r + 1 ≤ n) : auxDef_811 r n + 1 ≤ (n + 2) ^ (2 * n + 3) := by
  unfold auxDef_811
  have hb : (r + 1) * n ≤ (n + 2) ^ 2 := by nlinarith
  have hX : 1 ≤ (n + 2) ^ (2 * n + 2) := Nat.one_le_pow _ _ (by omega)
  calc (r + 1) * n * auxDef_2815 r n + 1 ≤ (n + 2) ^ 2 * (n + 2) ^ (2 * n) + 1 := by
        gcongr
        exact aux_le_lem_9899 h
    _ = (n + 2) ^ (2 * n + 2) + 1 := by rw [← pow_add]; ring_nf
    _ ≤ (n + 2) ^ (2 * n + 2) * (n + 2) := by nlinarith
    _ = (n + 2) ^ (2 * n + 3) := by rw [← pow_succ]

private theorem aux_le_lem_4552 {r n : ℕ} (h : r + 1 ≤ n) : auxDef_1875 r n ≤ (n + 2) ^ ((2 * n + 3) * n) := by
  unfold auxDef_1875
  calc (auxDef_811 r n + 1) ^ r ≤ ((n + 2) ^ (2 * n + 3)) ^ r := Nat.pow_le_pow_left (aux_le_lem_10525 h) r
    _ ≤ ((n + 2) ^ (2 * n + 3)) ^ n := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = (n + 2) ^ ((2 * n + 3) * n) := by rw [← pow_mul]

theorem aux_lem_14437 : auxDef_12633 := by
  intro n r _ h
  have hD := aux_le_lem_9899 h
  have hM := aux_le_lem_10525 h
  have hR := aux_le_lem_4552 h
  have hr : r ≤ n + 2 := by omega
  have hn : n ≤ n + 2 := by omega
  have hN : 1 ≤ n + 2 := by omega
  unfold auxDef_10462
  constructor
  · unfold auxDef_9623
    calc r * (n * r * auxDef_2815 r n * auxDef_1875 r n)
        ≤ (n + 2) * ((n + 2) * (n + 2) * (n + 2) ^ (2 * n) * (n + 2) ^ ((2 * n + 3) * n)) := by
          gcongr
      _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 3) := by ring
      _ ≤ (n + 2) ^ (2 * (n + 2) ^ 2) := Nat.pow_le_pow_right hN (by nlinarith)
  · have h2 : 2 * n * (n + 1) ≤ (n + 2) ^ 3 :=
      calc 2 * n * (n + 1) ≤ (n + 2) * (n + 2) * (n + 2) := by nlinarith
        _ = (n + 2) ^ 3 := by ring
    have hX : 1 ≤ (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) := Nat.one_le_pow _ _ (by omega)
    have aux_sym_9572 : auxDef_1875 r n * (r * (auxDef_811 r n + 1)) ≤ (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) :=
      calc auxDef_1875 r n * (r * (auxDef_811 r n + 1))
          ≤ (n + 2) ^ ((2 * n + 3) * n) * ((n + 2) * (n + 2) ^ (2 * n + 3)) := by gcongr
        _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) := by ring
    have aux_sym_10464 : r * auxDef_2815 r n * auxDef_1875 r n * (2 * n * (n + 1)) ≤
        (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) :=
      calc r * auxDef_2815 r n * auxDef_1875 r n * (2 * n * (n + 1))
          ≤ (n + 2) * (n + 2) ^ (2 * n) * (n + 2) ^ ((2 * n + 3) * n) * (n + 2) ^ 3 := by gcongr
        _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) := by ring
    calc r * (auxDef_1875 r n * (r * (auxDef_811 r n + 1)) + r * auxDef_2815 r n * auxDef_1875 r n * (2 * n * (n + 1)) + 1)
        ≤ (n + 2) * ((n + 2) * (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4)) := by
          gcongr
          nlinarith
      _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 6) := by ring
      _ ≤ (n + 2) ^ (2 * (n + 2) ^ 2) := Nat.pow_le_pow_right hN (by nlinarith)

end aux_sym_5167.AuxNs409.AuxNs3282
