import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly25

noncomputable section

open MvPolynomial aux_sym_7646.SmoothCaseInternal aux_sym_7646.BirationalCaseInternal

namespace aux_sym_7646.AuxNs6701

def AuxNs403 (a b : ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K),
  (⊤ : IntermediateField ℚ K).FG → ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, AuxNs6188 n d a b I →
    mvpolyIdealDef_45 I → (∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → mvpolyIdealComapDef n O I) →
      ∃ g : GL (Fin N) K, move g I ∈ s

def AuxNs219 : Prop := ∀ a, 0 < a → AuxNs403 a 0

def auxDef_10070 : Prop := ∀ a b, 0 < a → 0 < b → AuxNs403 a b

def AuxNs168 {N : ℕ} {K : Type} [Field K] (n d : ℕ) (T : Finset K) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  aux_decl_873 n I ∧ (∀ f, f ∈ I ↔ aux_sym_305 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    (∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), auxDef_3164 I x → GT.auxDef_13048 K R) ∧
      ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → mvpolyIdealComapDef n O I

def AuxNs1889 : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [CharZero K] (T : Finset K), (⊤ : IntermediateField ℚ K).FG →
  ∃ s : Finset (Ideal (MvPolynomial (Fin N) K)), ∀ I, AuxNs168 n d T I → ∃ J ∈ s, AuxNs164 K I J

end aux_sym_7646.AuxNs6701
