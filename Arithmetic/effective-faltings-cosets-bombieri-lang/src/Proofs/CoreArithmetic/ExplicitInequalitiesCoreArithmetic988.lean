module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmetic2574
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart74

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries Arithmetic2.CoreArithmeticNs1844

theorem core_arithmetic_prop_lem_988 {K : ℕ → ℕ} (hK : IsCoreArithmeticEqPred1018 K) (h₁ : CoreArithmeticNs3126)
    (h₂ : IsNcardAbsExistsPred6) (h₃ : CoreArithmeticNs3188) (h : CoreArithmeticNs3416) :
    IsNcardAbsLePred24 (coreArithmeticDef_2574 K) := by
  intro j x hx
  have hK' : NaturalInequalityAt (1 / (5 * ((j : ℝ) + 1))) (K (5 * j + 4)) := by
    have h' := hK (5 * j + 4)
    have he : (1 : ℝ) / (((5 * j + 4 : ℕ) : ℝ) + 1) = 1 / (5 * ((j : ℝ) + 1)) := by
      push_cast
      ring
    rwa [he] at h'
  exact h h₁ h₂ h₃ j (K (5 * j + 4)) x hK' hx

theorem core_arithmetic_prop_lem_2236 {K : ℕ → ℕ} (hK : IsCoreArithmeticEqPred1018 K)
    (h : CoreArithmeticNs352) : IsCoreArithmeticLePred126 (coreArithmeticDef_2738 K) := by
  have h' := hK 9
  have he : (1 : ℝ) / (((9 : ℕ) : ℝ) + 1) = 1 / 10 := by norm_num
  rw [he] at h'
  exact h (K 9) (core_arithmetic_eq_lem_24254 (by norm_num) h')

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
