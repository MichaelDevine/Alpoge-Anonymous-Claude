import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmeticExists

namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open SchemesCurvesGaloisNs4

def IsMatrixSumExistsPred22 : Prop := ∀ (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (K : AlgClosureLoc10) [NumberField K] (n : ℕ)
  (β : Module.Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ), (∀ i j, β i * β j = ∑ k, T i k j • β k) →
    ∀ δ b, δ ≠ 0 → IsIntegral ℤ (coreArithmeticDef_110 β δ) →
      ∀ x ∈ coreArithmeticDef_1092 T e C δ b, ∃ A : SchemesCurvesNs602 K, AbsStruct18 b (coreArithmeticDef_110 β δ) A ∧ CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A

theorem core_arithmetic_eq_lem_10732 : IsMatrixSumExistsPred22 := fun _ _ _ _ _ _ _ table _ b δ₀ int => (core_arithmetic_exists_of_matrix_sum_lem_2 table δ₀ int _ b).1

end CoreArithmeticNs2522.CoreArithmeticNs1526
