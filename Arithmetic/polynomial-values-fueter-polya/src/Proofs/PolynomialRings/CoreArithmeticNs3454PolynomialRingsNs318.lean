module
public import Proofs.PolynomialRings.CoreArithmeticNs3454FlowSchemesCurves680
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section
namespace Arithmetic2.CoreArithmeticNs3454

def PolynomialRingsNs318 : Prop := ∀ (k : Type) [Field k] (g n : ℕ) (v : Fin g → k) (H₁ H₂ : MvPolynomial (Fin g) k),
  H₁.IsHomogeneous n → H₂.IsHomogeneous n →
    (∀ c : k, IsMvpolyPolyMvpolyEqPred (mvpolyPolyMvpolyDef_32 n v H₁ H₂) (c • v)) ∧
      ∀ w : Fin g → k, IsMvpolyPolyMvpolyEqPred H₁ w → IsMvpolyPolyMvpolyEqPred H₂ w →
        IsMvpolyPolyMvpolyEqPred (mvpolyPolyMvpolyDef_32 n v H₁ H₂) w

end Arithmetic2.CoreArithmeticNs3454
