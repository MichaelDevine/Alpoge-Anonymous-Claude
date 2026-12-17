module
public import Proofs.NumberField.NumberFieldMvpolyPoly70

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs4620.Frame.aux_sym_2892
open Polynomial NumberField Height Module

open Classical in
def AuxNs3380 : Prop := ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin M → F), (polySumDef_5 b).Separable →
    (∑ᶠ w : FinitePlace F, if AuxNs168 N (polySumDef_5 b) w then 0 else Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
      C * (∑ j, logHeight₁ (b j) + finrank ℚ F)

def numberFieldFinrankEvalDef : Prop := ∀ M N : ℕ, 1 ≤ N → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (b : Fin M → F)
  (t y : F), y ^ N = (polySumDef_5 b).eval t →
    logHeight₁ y ≤ M * logHeight₁ t + ∑ j, logHeight₁ (b j) + C * finrank ℚ F

end aux_sym_5167.AuxNs4620.Frame.aux_sym_2892
