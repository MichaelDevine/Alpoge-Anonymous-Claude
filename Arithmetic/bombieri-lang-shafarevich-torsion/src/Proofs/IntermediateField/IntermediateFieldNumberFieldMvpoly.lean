import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly25

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module aux_sym_4033.AuxNs954 aux_sym_7646.BirationalCaseInternal

namespace aux_sym_7646.AuxNs6685

def AuxNs2938 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (κ : ℕ), κ = G (N + d + finrank ℚ K) →
  (∀ I : Ideal (MvPolynomial (Fin N) K), AuxNs168 n d S I → ∃ (L R : Type) (_ : Field L) (_ : NumberField L)
    (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R) (t : Fin (n + 1) → R)
    (χ : MvPolynomial (Fin (n + 1)) K), finrank ℚ L ≤ κ ∧ auxDef_3164 (I.map (map (algebraMap K L))) x ∧
      IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap K L) χ) = 0 ∧ χ.totalDegree ≤ κ ∧
        ∀ α, Height.logHeight₁ (χ.coeff α) ≤ κ * aux_decl_449 S) ∧
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * aux_decl_449 S) ∧
    ∀ I, AuxNs168 n d S I → ∃ J ∈ T, AuxNs164 K I J

def mvpolyIdealDef : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
  (I : Ideal (MvPolynomial (Fin N) K)), 0 < a → 0 < b → AuxNs6188 n d a b I →
    (∀ v ∉ S, AuxNs919 n d a b (v.valuation K).valuationSubring I) → AuxNs168 n d S I

end aux_sym_7646.AuxNs6685
