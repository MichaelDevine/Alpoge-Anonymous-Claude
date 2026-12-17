import Proofs.NumberField.NumberFieldMatrixDet26

noncomputable section
namespace aux_sym_5167.aux_sym_6953

open NumberField Height Module

def numberFieldMatrixFinrankDef_14 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ, ∃ C : ℝ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      finrank ℚ L = d → ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
        2 * logHeight y ≤ (g + ε) * Real.log |(discr L : ℝ)| + C

lemma log_le_lem_384 (L : Type) [Field L] [NumberField L] : 0 ≤ Real.log |(discr L : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero L)
  have : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
  rw [← this]
  exact_mod_cast h

end aux_sym_5167.aux_sym_6953

end
