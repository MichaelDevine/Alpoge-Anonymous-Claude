import Proofs.AbelianHeights.AbelianHeightsNs284AbelianHeights194

namespace Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284

namespace CoreArithmeticNs2836

theorem core_arithmetic_le_lem_6722 (r n : ℕ) (hn : 1 ≤ n) :
    IsSuppCoeffNatDegLePred r n + 1 ≤ (r + 1) * n * (abelianHeightsDef_194 r n + 1) := by
  have hk : 1 ≤ (r + 1) * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero r) (by omega))
  unfold IsSuppCoeffNatDegLePred
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem core_arithmetic_le_lem_1392 (r n : ℕ) (hn : 1 ≤ n) :
    (IsSuppCoeffNatDegLePred r n + 1) ^ r ≤ abelianHeightsDef_194 r n * (abelianHeightsDef_194 r n + 1) ^ r := by
  calc (IsSuppCoeffNatDegLePred r n + 1) ^ r ≤ ((r + 1) * n * (abelianHeightsDef_194 r n + 1)) ^ r :=
        Nat.pow_le_pow_left (core_arithmetic_le_lem_6722 r n hn) r
    _ = abelianHeightsDef_194 r n * (abelianHeightsDef_194 r n + 1) ^ r := by rw [mul_pow]; rfl

end CoreArithmeticNs2836

theorem IsPrimeSpectrumIdealNormIdealExistsPred40 : CoreArithmeticNs2836 := by
  intro r n hn
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  calc (IsSuppCoeffNatDegLePred r n + 1) ^ r ≤ abelianHeightsDef_194 r n * (abelianHeightsDef_194 r n + 1) ^ r :=
        CoreArithmeticNs2836.core_arithmetic_le_lem_1392 r n hn
    _ < (abelianHeightsDef_194 r n + 1) * (abelianHeightsDef_194 r n + 1) ^ r :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos (Nat.succ_pos _) r)
    _ = (abelianHeightsDef_194 r n + 1) ^ r * (abelianHeightsDef_194 r n + 1) := Nat.mul_comm _ _

end Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284
