import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyDefs7
import Proofs.NumberField.NumberFieldPlaceMvpoly132
import Proofs.NumberField.NumberFieldMvpoly10

noncomputable section
namespace aux_sym_5167.aux_sym_311
open aux_sym_4249 MvPolynomial NumberField Height Module aux_sym_4157 V V.aux_sym_286
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)

def numberFieldPlaceFinrankDef_21 : Prop := ∀ d : ℕ, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ),
  finrank ℚ F = d → 0 < A → (Function.support n).Finite →
  (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ ht (u : F) ≤
      C * (1 + ∑ᶠ w, n w + Real.log |(discr F : ℝ)|) ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A
def AuxNs5274 : Prop := AuxNs33 → numberFieldPlaceIdealDef_9 → numberFieldPlaceFinrankDef_21

end aux_sym_5167.aux_sym_311
