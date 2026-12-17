import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly31
import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal9

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module aux_sym_4033.AuxNs954 aux_sym_7646.BirationalCaseInternal aux_sym_7646.FieldCaseInternal

namespace aux_sym_7646.GeneralTypeCaseInternal

variable {N N' : ℕ} (K : Type) {R : Type} [Field K] [Field R] [Algebra K R]

def aux_sym_141 (x : Fin N → R) (O : ValuationSubring R) : Set R := {a | ∃ (f g : MvPolynomial (Fin N) K) (m : ℕ) (l : Fin N),
  f.IsHomogeneous m ∧ g.IsHomogeneous m ∧ x l ≠ 0 ∧ (∀ j, x j / x l ∈ O) ∧ O.valuation (aeval x g / x l ^ m) = 1 ∧
    a = aeval x f / aeval x g}

def SameModelInternal (x : Fin N → R) (x' : Fin N' → R) : Prop :=
  ∀ O : ValuationSubring R, (∀ c, algebraMap K R c ∈ O) → aux_sym_141 K x O = aux_sym_141 K x' O

def auxDef_5462 (n : ℕ) (x : Fin N → R) (ψ : Fin N' → R) : Prop := ∃ (z : Fin n → R) (D : Fin n → Derivation K R R) (m : ℕ),
  IsTranscendenceBasis K z ∧ (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ (∀ i, GT.AuxNs315 D m (ψ i)) ∧
    ∀ O : ValuationSubring R, (∀ c, algebraMap K R c ∈ O) → ∃ i, ∀ u : Fin n → R, (∀ j, u j ∈ aux_sym_141 K x O) →
      O.valuation (Matrix.of fun i j => D i (u j)).det ^ m ≤ O.valuation (ψ i)

variable {K}

def AuxNs6453 (I J : Ideal (MvPolynomial (Fin N) K)) : Prop := ∃ (R : Type) (_ : Field R) (_ : Algebra K R)
  (x x' : Fin N → R), auxDef_3164 I x ∧ auxDef_3164 J x' ∧ SameModelInternal K x x'

def IsCanonicallyPolarisedInternal (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  SmoothCaseInternal.aux_decl_873 n I ∧ (∀ f, f ∈ I ↔ aux_sym_305 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), auxDef_3164 I x →
      ∃ (r : ℕ) (ψ : Fin r → R), auxDef_5462 K n x ψ ∧ SameModelInternal K x ψ

def IsMinimalSurfaceInternal (d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop := IsGeneralInternal 2 d I ∧
  ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), auxDef_3164 I x → ∃ (r : ℕ) (ψ : Fin r → R), auxDef_5462 K 2 x ψ

def auxDef_12003 (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  IsCanonicallyPolarisedInternal n d I ∨ n = 2 ∧ IsMinimalSurfaceInternal d I

def AuxNs20 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (G (N + d + finrank ℚ K) * aux_decl_449 S) ∧
      ∀ I, auxDef_12003 n d I → GoodOutsideInternal n S I → ∃ J ∈ T, AuxNs6453 I J

def AuxNs5196 : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, auxDef_12003 n d I →
    (∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → SmoothCaseInternal.mvpolyIdealComapDef n O I) → ∃ J ∈ s, AuxNs6453 I J

def mvpolyIdealDef : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (MvPolynomial (Fin N) K)),
  0 < a → 0 < b → AuxNs6188 n d a b I → IsCanonicallyPolarisedInternal n d I

end aux_sym_7646.GeneralTypeCaseInternal
