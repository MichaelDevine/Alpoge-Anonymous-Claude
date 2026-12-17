import Proofs.NumberField.NumberFieldMvpolyMatrix21
import Proofs.NumberField.NumberFieldMvpolyFinrank45

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module aux_sym_4033.AuxNs954

namespace aux_sym_7646.AuxNs954

def AuxNs381 (a b : ℕ) (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (c N d (finrank ℚ K) * aux_decl_449 S) ∧
    (∀ J ∈ T, ∃ G : Set (MvPolynomial (Fin N) K), (∀ f, f ∈ J ↔ aux_sym_305 (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ c N d (finrank ℚ K) * aux_decl_449 S) ∧
    ∀ I : Ideal (MvPolynomial (Fin N) K), AuxNs6188 n d a b I → mvpolyIdealDef_45 I →
      (∀ v ∉ S, AuxNs919 n d a b (v.valuation K).valuationSubring I) → ∃ g : GL (Fin N) K, move g I ∈ T

def AuxNs219 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a, 0 < a → AuxNs381 a 0 fun N d r => (2 * r) ^ G (N + d + a)

def auxDef_10070 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → 0 < b → AuxNs381 a b fun N d r => G (N + d + a + b + r)

end aux_sym_7646.AuxNs954
