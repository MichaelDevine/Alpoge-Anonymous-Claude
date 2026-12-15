import Proofs.ArtinGalois.WittSubspaceNs64ComplexAnalyticNs64
import Proofs.WittSubspace.WittSubspaceNs1084MvpolyPoly1186Part2
import Proofs.PolynomialRings.AbelianHeightsStateNsExplicitInequalities

noncomputable section
namespace Arithmetic2.WittSubspaceNs64
open PlacedTensorLiouville MvPolynomial NumberField Height Module AbcStatement V V.CoreArithmeticNs174
open Arithmetic2.WittSubspaceWeightNs10.Core (ArtinGaloisNs80)

def IsFinPlaceIdealNormIdealExistsPred : Prop := ∀ d : ℕ, ∃ C : ℝ,
    ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ),
  finrank ℚ F = d → 0 < A → (Function.support n).Finite →
  (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ ht (u : F) ≤
      C * (1 + ∑ᶠ w, n w + Real.log |(discr F : ℝ)|) ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A
def WittSubspaceNs920 : Prop := WittSubspaceNs6 → FinPlaceIdealNormIdealStruct6 → IsFinPlaceIdealNormIdealExistsPred

end Arithmetic2.WittSubspaceNs64
