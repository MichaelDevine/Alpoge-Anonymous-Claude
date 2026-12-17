module
public import Proofs.MvPolynomial.MvpolyPolyPowerSeries3
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420

def AuxNs1049 : Prop := ∀ (k : Type) [Field k] (g n : ℕ) (v : Fin g → k) (H₁ H₂ : MvPolynomial (Fin g) k),
  H₁.IsHomogeneous n → H₂.IsHomogeneous n →
    (∀ c : k, mvpolyAevalDef_5 (mvpolyPolyDef_3 n v H₁ H₂) (c • v)) ∧
      ∀ w : Fin g → k, mvpolyAevalDef_5 H₁ w → mvpolyAevalDef_5 H₂ w →
        mvpolyAevalDef_5 (mvpolyPolyDef_3 n v H₁ H₂) w

end aux_sym_5167.aux_sym_9420
