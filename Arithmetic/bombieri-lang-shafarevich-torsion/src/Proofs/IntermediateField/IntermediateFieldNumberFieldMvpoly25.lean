import Proofs.NumberField.NumberFieldMvpolyFinrankDefs4
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly25

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module aux_sym_4033.AuxNs954 aux_sym_7646.SmoothCaseInternal

namespace aux_sym_7646.BirationalCaseInternal

variable {N : ℕ} {K : Type} [Field K]

def auxDef_3164 (I : Ideal (MvPolynomial (Fin N) K)) {R : Type} [Field R] [Algebra K R] (x : Fin N → R) : Prop :=
  (∀ (f : MvPolynomial (Fin N) K) (m : ℕ), f.IsHomogeneous m → (f ∈ I ↔ aeval x f = 0)) ∧
    IntermediateField.adjoin K {w | ∃ i j, w = x i / x j} = ⊤

def AuxNs168 (n d : ℕ) [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  aux_decl_873 n I ∧ (∀ f, f ∈ I ↔ aux_sym_305 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), auxDef_3164 I x → GT.auxDef_13048 K R) ∧
      ∀ v ∉ S, mvpolyIdealComapDef n (v.valuation K).valuationSubring I

def AuxNs164 (L : Type) [Field L] [Algebra K L] (I J : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∃ (R : Type) (_ : Field R) (_ : Algebra L R) (x x' : Fin N → R), auxDef_3164 (I.map (map (algebraMap K L))) x ∧
    auxDef_3164 (J.map (map (algebraMap K L))) x'

def auxDef_4835 : Prop := ∀ N n d r : ℕ, ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = r →
  ∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (MvPolynomial (Fin N) K)), AuxNs168 n d S I →
    ∃ (L R : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R)
      (t : Fin (n + 1) → R) (χ : MvPolynomial (Fin (n + 1)) L), finrank ℚ L ≤ c ∧
      auxDef_3164 (I.map (map (algebraMap K L))) x ∧ IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧
      aeval t χ = 0 ∧ χ.totalDegree ≤ c ∧ ∀ α, Height.logHeight₁ (χ.coeff α) ≤ c * aux_decl_449 S

def AuxNs360 : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))),
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, AuxNs168 n d S I → ∃ J ∈ T, AuxNs164 (AlgebraicClosure K) I J

def AuxNs3857 : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))),
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, AuxNs168 n d S I → ∃ J ∈ T, AuxNs164 K I J

end aux_sym_7646.BirationalCaseInternal
