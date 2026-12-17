import Proofs.Measure.MeasureIntegralNumberField6

noncomputable section
open NumberField Module
open scoped LaurentSeries
namespace aux_sym_5167.aux_sym_7962.AuxNs1254

def numberFieldPlaceLaurentDef_3 (g r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E], finrank ℚ F ≤ r → ∀ (A : Subalgebra F F⸨X⸩) (S : Finset (FinitePlace F)), IsPointedCurve2 g A →
  (∀ w ∉ S, AuxNs919 g A w.1) → ∀ m : ℕ, 0 < m → FormsLe2 m (aux_sym_383 A E) (m * finrank F E *
    (a * primeSum_2 (S : Set (FinitePlace F)) + b * Real.log |(NumberField.discr F : ℝ)| + B))

theorem aux_iff_lem_635 (g r : ℕ) (ε B : ℝ) : numberFieldPlaceLaurentDef_5 g r ε B ↔ numberFieldPlaceLaurentDef_3 g r (1 + ε) (1 + ε) B := by
  simp only [numberFieldPlaceLaurentDef_5, numberFieldPlaceLaurentDef_3, mul_add (1 + ε)]

def AuxNs4397 : Prop := ∀ a < (1 : ℝ), ∀ b B, ¬ numberFieldPlaceLaurentDef_3 2 1 a b B

def auxDef_4089 : Prop := ∀ b < (1 : ℝ), ∀ a B,
  ¬ numberFieldPlaceLaurentDef_3 2 2 a b B ∧ ∀ r, 2 ≤ r → ¬ numberFieldPlaceLaurentDef_3 (2 * r - 1) r a b B

end aux_sym_5167.aux_sym_7962.AuxNs1254
