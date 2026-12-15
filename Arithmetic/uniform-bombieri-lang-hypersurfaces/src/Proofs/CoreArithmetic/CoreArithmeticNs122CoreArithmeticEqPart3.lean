import Proofs.CoreArithmetic.CoreArithmeticNs122CoreArithmeticEq
import Proofs.CoreArithmetic.AbelianHeightsNs352CoreArithmeticEq
import Proofs.CoreArithmetic.CoreArithmeticNs3564CoreArithmetic2140
import Proofs.CombinatoricsGraph.CorollariesCountCombinatoricsGraphLe
import Proofs.CoreArithmetic.ConvexMeasureNs62CoeffEq122

namespace Arithmetic2.CoreArithmeticNs202.CoreArithmeticNs122

open AbcStatement Corollaries Corollaries.ConvexMeasureNs62 Corollaries.AbelianHeightsNs352 Corollaries.CoreArithmeticNs3564 Module NumberField

theorem core_arithmetic_eq_lem_8720 : IsPrimeZmodExistsPred16 :=
  core_arithmetic_prop_lem_516 core_arithmetic_eq_lem_10724 core_arithmetic_eq_lem_25800 core_arithmetic_eq_lem_20694.1 core_arithmetic_eq_lem_20694.2.1 core_arithmetic_eq_lem_20694.2.2.2.2.2
    core_arithmetic_eq_lem_14404 core_arithmetic_eq_lem_24788 sum_mem_lem_824 core_arithmetic_eq_lem_23852
    core_arithmetic_eq_lem_20694.2.2.1

theorem core_arithmetic_eq_lem_322 : FinrankPrimeStruct (10 ^ 700) 120 :=
  (core_arithmetic_prop_lem_2140 zeta_lseries_eq_lem_36 core_arithmetic_eq_lem_6788 core_arithmetic_eq_lem_3544
    AbelianHeightsNs352.core_arithmetic_eq_lem_24286 matrix_linear_eq_lem_7662 combinatorics_graph_ne_lem_66).2

def coreArithmeticDef_2726 (d : ℕ) : ℕ := 2 ^ 2 ^ (17500 * 2 ^ d)

def degreeBound (B : ℕ → ℕ) (d : ℕ) : ℕ := 1000 * B (60 * d ^ 2) + coreArithmeticDef_2726 d ^ 600

theorem mono_le_lem_96 : Monotone coreArithmeticDef_2726 := fun _ _ h =>
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos h)))

theorem core_arithmetic_le_lem_2156 (d : ℕ) : 10 ^ 30 * d ^ 7 ≤ coreArithmeticDef_2726 d := by
  have hd : d < 2 ^ d := Nat.lt_two_pow_self
  calc 10 ^ 30 * d ^ 7 = 10 ^ 30 * d ^ 6 * d := by ring
    _ ≤ 10 ^ 54 * d ^ 6 * 2 ^ d := Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) hd.le
    _ ≤ coreArithmeticDef_2726 d := matrix_linear_le_lem_1804 (by omega)

theorem core_arithmetic_prop_lem_3150 (h0 : IsArtinGaloisEqPred308) (h1 : DiscrFinrankAbsStruct2) (h2 : IsPrimeMonoNeZeroPred)
    (h3 : IsMatrixZmodEqPred2) (h4 : IsMatrixDetPrimeExistsPred) (h5 : IsLinearRecurrenceLtPred6) (core_arithmetic_eq_lem_23628 : IsFinrankMatrixPrimeExistsPred)
    (h7 : PrimeSpectrumGaloisDiscrStruct) (h_dvd_hyp_98 : IsArtinGaloisEqPred1800) (B : ℕ → ℕ) (hB : FinrankStruct136 B) :
    FinrankPrimeStruct12 (degreeBound B) :=
  h2 (h0 core_arithmetic_eq_lem_3544 bij_abs_eq_lem_2 matrix_linear_eq_lem_7662 combinatorics_graph_ne_lem_66)
    h1 (h_dvd_hyp_98 h5 h7 core_arithmetic_eq_lem_23628 h4 (h3 core_arithmetic_eq_lem_8720)) core_arithmetic_eq_lem_7366
    (abelian_heights_lt_lem_146 core_arithmetic_eq_lem_21084) core_arithmetic_eq_lem_322
    (fun F _ _ W p hΔ hp h5 hN =>
      have hs := matrix_linear_eq_lem_8316 F W p hp h5 hN
      ⟨hs, by simpa [abelianHeightsDef_430] using core_arithmetic_eq_lem_1122 F W p hΔ hp (by omega) hs⟩)
    coreArithmeticDef_2726 B mono_le_lem_96 (fun d => ⟨core_arithmetic_le_lem_2156 d, core_arithmetic_eq_lem_4646 d⟩) hB

theorem core_arithmetic_eq_lem_13062 {B : ℕ → ℕ} (h : FinrankPrimeStruct12 B) :
    DiscrFinrankPrimeStruct8 fun d _ => B d + 20 := fun F _ _ W p hΔ h_step_hyp_39844 hp hB hD =>
  core_arithmetic_eq_lem_3388 F W p hΔ hp (le_trans (Nat.le_add_left _ _) hB.le) hD
    (h F W p hΔ h_step_hyp_39844 hp (lt_of_le_of_lt (Nat.le_add_right _ _) hB))

end Arithmetic2.CoreArithmeticNs202.CoreArithmeticNs122
