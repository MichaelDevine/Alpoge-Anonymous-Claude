module
public import Proofs.AbelianHeights.CoreArithmeticNs1128EvalMvpolyPoly108

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeightsRootsNs.Frame.CoreArithmeticNs1128
open Polynomial NumberField Height Module

open Classical in
def WittSubspaceNs562 : Prop := ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin M → F), (sumDef_62 b).Separable →
    (∑ᶠ w : FinitePlace F, if ArtinGaloisNs20 N (sumDef_62 b) w then 0 else Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
      C * (∑ j, logHeight₁ (b j) + finrank ℚ F)

def IsLogHeightFinrankSumExistsPred2 : Prop := ∀ M N : ℕ, 1 ≤ N → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (b : Fin M → F)
  (t y : F), y ^ N = (sumDef_62 b).eval t →
    logHeight₁ y ≤ M * logHeight₁ t + ∑ j, logHeight₁ (b j) + C * finrank ℚ F

end Arithmetic2.AbelianHeightsRootsNs.Frame.CoreArithmeticNs1128
