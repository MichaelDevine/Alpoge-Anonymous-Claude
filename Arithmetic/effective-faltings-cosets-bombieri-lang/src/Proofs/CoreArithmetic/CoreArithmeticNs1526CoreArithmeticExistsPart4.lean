import Proofs.MatrixLinear.CoreArithmeticNs1526IdealAbsMemPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1526CoreArithmeticSumPart2
import Proofs.ArtinGalois.CoreArithmeticNs1526ArtinGaloisEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1526MatrixSumExistsPart4

open ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522.CoreArithmeticNs1526

open CoreArithmeticNs120

theorem core_arithmetic_exists_of_matrix_sum_lem_2 {n : ℕ} {K : schemesCurvesDef_174} [NumberField K]
    {β : Module.Basis (Fin n) ℚ K}
    {T : Fin n → Matrix (Fin n) (Fin n) ℤ} (table : ∀ i j, β i * β j = ∑ k,
      T i k j • β k) {δ : Fin n → ℚ} (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (coreArithmeticDef_110 β δ)) (E b : ℕ) :
    (∀ x ∈ coreArithmeticDef_2074 T E δ b, ∃ A : SchemesCurvesStruct128 K, AbsStruct18 b (coreArithmeticDef_110 β δ) A ∧
      CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A) ∧
      (Bounded2 (b + n) (detSumDef_2 T δ b) (abelianHeightsDef_378 (b + n) (detSumDef_2 T δ b) E) →
        ∀ A : SchemesCurvesStruct128 K, AbsStruct18 b (coreArithmeticDef_110 β δ) A → ∃ x ∈ coreArithmeticDef_2074 T E δ b,
          CoreArithmeticNs3336 (x.core_arithmetic_eq_lem_110 β) A) := by
  unfold coreArithmeticDef_2074
  generalize abelianHeightsDef_378 (b + n) (detSumDef_2 T δ b) E = S
  exact (core_arithmetic_exists_of_prime_norm_lem_4 table δ₀ int (Nat.factorial_ne_zero _) (core_arithmetic_lt_lem_824 _ S)
    (discr_prime_norm_ne_zero_lem table)
    (fun p _ ι l => (norm_eq_of_prime_lem_40 table δ₀ int p ι l).2) b (artin_galois_eq_of_matrix_sum_lem table _)).imp
      (matrix_linear_prop_lem_2414 int (core_arithmetic_lt_lem_824 _ S)) fun q bound =>
        matrix_linear_prop_lem_2096 table δ₀ int bound rfl rfl q

theorem core_arithmetic_eq_lem_5704 : IsMatrixSumExistsPred16 := fun e C h _ _ _ _ _ table _ b δ₀ int =>
  (core_arithmetic_exists_of_matrix_sum_lem_2 table δ₀ int _ b).imp_right fun q => q (core_arithmetic_eq_lem_3582 e C h _ _ _ le_rfl)

end CoreArithmeticNs2522.CoreArithmeticNs1526
