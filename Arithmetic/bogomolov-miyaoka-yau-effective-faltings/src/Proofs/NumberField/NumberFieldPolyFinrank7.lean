import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace76

noncomputable section

open NumberField Module Polynomial

namespace aux_sym_5167.aux_sym_7962

def AuxNs4397 : Prop := ∀ d : ℕ, 3 ≤ d → ∃ B : ℝ, ∀ M : ℝ, ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : ℚ[X])
  (α : Fin d → E), Function.Injective α ∧ f.map (algebraMap ℚ E) = ∏ i, (X - C (α i)) ∧ {w | ¬ AuxNs6688 f w}.Finite ∧
    M ≤ diffHeight_2 α / finrank ℚ E ∧ primeSum_2 {w | ¬ AuxNs6688 f w} ≤ diffHeight_2 α / finrank ℚ E + B

def AuxNs2458 : Prop := ∀ d : ℕ, 3 ≤ d → ∃ B : ℝ, ∀ M : ℝ, ∃ (F E : Type) (_ : Field F) (_ : NumberField F)
  (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (f : F[X]) (α : Fin d → E), finrank ℚ F ≤ d ∧
    Function.Injective α ∧ f.map (algebraMap F E) = ∏ i, (X - C (α i)) ∧ {w | ¬ AuxNs6688 f w}.Finite ∧
    M ≤ diffHeight_2 α / finrank F E ∧ primeSum_2 {w | ¬ AuxNs6688 f w} ≤ B ∧
    Real.log |(NumberField.discr F : ℝ)| ≤ diffHeight_2 α / finrank F E + B

def polyComplexNormDef_6 : Prop := ∀ d : ℕ, 3 ≤ d → Odd d → ∃ B : ℝ, ∀ M : ℝ, ∃ f : ℤ[X], f.Monic ∧ f.natDegree = d ∧
  M ≤ |(f.discr : ℝ)| ∧ ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, |(f.discr : ℝ)| ≤ B * ‖α - β‖

def AuxNs6075 : Prop := ∀ d : ℕ, 3 ≤ d → Odd d → ∃ B : ℝ, ∀ M : ℝ, ∃ f : ℤ[X], f.natDegree = d ∧ M ≤ |(f.discr : ℝ)| ∧
  ∃ α ∈ f.rootSet ℂ, ∃ β ∈ f.rootSet ℂ, ∃ q : ℚ, aeval q f ≠ 0 ∧ ‖α - q‖ ≤ ‖α - β‖ ∧
    size f * q.den ≤ B * |(f.discr : ℝ)| ∧ ‖α - q‖ * (|(f.discr : ℝ)| * (q.den : ℝ) ^ 2) ≤ B

end aux_sym_5167.aux_sym_7962
