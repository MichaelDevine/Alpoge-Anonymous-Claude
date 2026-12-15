import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticEqPart16

namespace Arithmetic2.SmoothCurve
open Module NumberField

def SharpMordellExplicit (G : ℕ → ℕ) : Prop := ∀ γ n : ℕ, 1 ≤ n → 3 < 2 * γ + n → IsAbsExistsPred194 γ n absDef_102 ∧
  ∀ (r s : ℕ) (ε : ℝ), r ≤ s → γ + n ≤ s + 1 → 1 ≤ ε * (s + 1) → ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F ≤ r → ∀ P : Pair F, P.C.genus = γ → P.degree_2 = n - 1 → absDef_102 F P ≤ (1 + ε) * P.conductor_2 + G s

theorem core_arithmetic_eq_lem_6840 {G : ℕ → ℕ} (matrix_linear_eq_lem_10600 : DiscMordell G) : SharpMordellExplicit G := by
  refine fun γ n hn hyp => ⟨abs_lt_lem_76 γ n hn hyp, fun r s ε hr hs hε F _ _ deg P gen e => ?_⟩
  have h₁ := core_arithmetic_prop_lem_1974 matrix_exists_of_lin_indep_lem core_arithmetic_eq_lem_11656 matrix_linear_eq_lem_10600 s F P (deg.trans hr) (by omega) (by omega)
  have h₂ : 1 / ((s : ℝ) + 1) ≤ ε := by rwa [div_le_iff₀ (by positivity)]
  nlinarith [P.log_le_lem_288]

end Arithmetic2.SmoothCurve
