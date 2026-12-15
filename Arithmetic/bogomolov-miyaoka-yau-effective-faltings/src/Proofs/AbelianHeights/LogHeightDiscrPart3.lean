import Proofs.MatrixLinear.AbelianHeightsSiegel

noncomputable section
namespace Arithmetic2.AbelianHeights

open NumberField Height Module

def IsLogHeightDiscrFinrankExistsPred26 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : CoreArithmeticNs3768 g M → L),
      finrank ℚ L = d → IsAbelianHeightsExistsPred10 i (matrixDef_668 M τ) y →
        2 * logHeight y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C

lemma discr_abs_le_lem_22 (L : Type) [Field L] [NumberField L] : 0 ≤ Real.log |(discr L : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero L)
  have : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
  rw [← this]
  exact_mod_cast h

end Arithmetic2.AbelianHeights

end
