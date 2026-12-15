import Proofs.AbelianHeights.AbelianHeightsNs284AbelianHeights194

namespace Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284

private theorem core_arithmetic_le_lem_6314 {r n : ℕ} (h : r + 1 ≤ n) : abelianHeightsDef_194 r n ≤ (n + 2) ^ (2 * n) := by
  unfold abelianHeightsDef_194
  have hb : (r + 1) * n ≤ (n + 2) ^ 2 := by nlinarith
  calc ((r + 1) * n) ^ r ≤ ((n + 2) ^ 2) ^ r := Nat.pow_le_pow_left hb r
    _ ≤ ((n + 2) ^ 2) ^ n := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = (n + 2) ^ (2 * n) := by rw [← pow_mul]

private theorem core_arithmetic_le_lem_6722 {r n : ℕ} (h : r + 1 ≤ n) : IsSuppCoeffNatDegLePred r n + 1 ≤ (n + 2) ^ (2 * n + 3) := by
  unfold IsSuppCoeffNatDegLePred
  have hb : (r + 1) * n ≤ (n + 2) ^ 2 := by nlinarith
  have hX : 1 ≤ (n + 2) ^ (2 * n + 2) := Nat.one_le_pow _ _ (by omega)
  calc (r + 1) * n * abelianHeightsDef_194 r n + 1 ≤ (n + 2) ^ 2 * (n + 2) ^ (2 * n) + 1 := by
        gcongr
        exact core_arithmetic_le_lem_6314 h
    _ = (n + 2) ^ (2 * n + 2) + 1 := by rw [← pow_add]; ring_nf
    _ ≤ (n + 2) ^ (2 * n + 2) * (n + 2) := by nlinarith
    _ = (n + 2) ^ (2 * n + 3) := by rw [← pow_succ]

private theorem core_arithmetic_le_lem_2990 {r n : ℕ} (h : r + 1 ≤ n) : coreArithmeticDef_404 r n ≤ (n + 2) ^ ((2 * n + 3) * n) := by
  unfold coreArithmeticDef_404
  calc (IsSuppCoeffNatDegLePred r n + 1) ^ r ≤ ((n + 2) ^ (2 * n + 3)) ^ r := Nat.pow_le_pow_left (core_arithmetic_le_lem_6722 h) r
    _ ≤ ((n + 2) ^ (2 * n + 3)) ^ n := Nat.pow_le_pow_right (by positivity) (by omega)
    _ = (n + 2) ^ ((2 * n + 3) * n) := by rw [← pow_mul]

theorem core_arithmetic_eq_lem_11136 : IsAbelianHeightsLePred98 := by
  intro n r _ h
  have hD := core_arithmetic_le_lem_6314 h
  have hM := core_arithmetic_le_lem_6722 h
  have hR := core_arithmetic_le_lem_2990 h
  have hr : r ≤ n + 2 := by omega
  have hn : n ≤ n + 2 := by omega
  have hN : 1 ≤ n + 2 := by omega
  unfold abelianHeightsDef_638
  constructor
  · unfold mvpolyPolyMatrixDef_98
    calc r * (n * r * abelianHeightsDef_194 r n * coreArithmeticDef_404 r n)
        ≤ (n + 2) * ((n + 2) * (n + 2) * (n + 2) ^ (2 * n) * (n + 2) ^ ((2 * n + 3) * n)) := by
          gcongr
      _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 3) := by ring
      _ ≤ (n + 2) ^ (2 * (n + 2) ^ 2) := Nat.pow_le_pow_right hN (by nlinarith)
  · have h2 : 2 * n * (n + 1) ≤ (n + 2) ^ 3 :=
      calc 2 * n * (n + 1) ≤ (n + 2) * (n + 2) * (n + 2) := by nlinarith
        _ = (n + 2) ^ 3 := by ring
    have hX : 1 ≤ (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) := Nat.one_le_pow _ _ (by omega)
    have val_fld_5822 : coreArithmeticDef_404 r n * (r * (IsSuppCoeffNatDegLePred r n + 1)) ≤ (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) :=
      calc coreArithmeticDef_404 r n * (r * (IsSuppCoeffNatDegLePred r n + 1))
          ≤ (n + 2) ^ ((2 * n + 3) * n) * ((n + 2) * (n + 2) ^ (2 * n + 3)) := by gcongr
        _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) := by ring
    have val_fld_6406 : r * abelianHeightsDef_194 r n * coreArithmeticDef_404 r n * (2 * n * (n + 1)) ≤
        (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) :=
      calc r * abelianHeightsDef_194 r n * coreArithmeticDef_404 r n * (2 * n * (n + 1))
          ≤ (n + 2) * (n + 2) ^ (2 * n) * (n + 2) ^ ((2 * n + 3) * n) * (n + 2) ^ 3 := by gcongr
        _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4) := by ring
    calc r * (coreArithmeticDef_404 r n * (r * (IsSuppCoeffNatDegLePred r n + 1)) + r * abelianHeightsDef_194 r n * coreArithmeticDef_404 r n * (2 * n * (n + 1)) + 1)
        ≤ (n + 2) * ((n + 2) * (n + 2) ^ ((2 * n + 3) * n + 2 * n + 4)) := by
          gcongr
          nlinarith
      _ = (n + 2) ^ ((2 * n + 3) * n + 2 * n + 6) := by ring
      _ ≤ (n + 2) ^ (2 * (n + 2) ^ 2) := Nat.pow_le_pow_right hN (by nlinarith)

end Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284
