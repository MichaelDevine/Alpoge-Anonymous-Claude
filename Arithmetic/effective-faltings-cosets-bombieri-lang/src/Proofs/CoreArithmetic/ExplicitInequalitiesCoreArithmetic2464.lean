module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic2026
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart74

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries Arithmetic2.CoreArithmeticNs1844

theorem core_arithmetic_prop_lem_2464 {K : ℕ → ℕ} (hK : IsCoreArithmeticEqPred1018 K)
    (h_le_hyp_8558 : IsPolynomialRingsLePred86) (h_step_hyp_396 : CoreArithmeticNs3400) (coeffSumPolyDef : CoreArithmeticNs356)
    (h_step_hyp_48814 : CoreArithmeticNs1112)
    (h_eq_hyp_8170 : ∀ p n : ℕ, p ≠ 2 → p ≠ 5 → IsPrimeLePred102 p n →
      ¬ p ^ 2 ∣ Nat.fib (coreArithmeticDef_1434 p))
    (h₁ : CoreArithmeticNs3210) (h₂ : CoreArithmeticNs3122)
    (h₃ : CoreArithmeticNs1876) :
    IsLogPrimeNcardNePred 10 (coreArithmeticDef_876 (K 63)) := by
  have hε : (1 : ℝ) / (((63 : ℕ) : ℝ) + 1) = 1 / 64 := by norm_num
  have hB := core_arithmetic_eq_lem_25536 (by positivity) (hK 63)
  rw [hε] at hB
  exact h₃ _ (h₂ _ (h₁ h_le_hyp_8558 _ hB) h_step_hyp_396 coeffSumPolyDef h_step_hyp_48814) h_eq_hyp_8170 h_step_hyp_48814

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
