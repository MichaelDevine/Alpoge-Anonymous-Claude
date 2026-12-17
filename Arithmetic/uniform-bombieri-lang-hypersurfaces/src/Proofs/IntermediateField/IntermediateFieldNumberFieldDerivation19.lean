import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom13
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly9

set_option autoImplicit false
namespace AuxNs2186.AuxStruct27
open MvPolynomial IntermediateField AuxNs5946 GT AuxNs Set NumberField Module Height
open aux_sym_9017.AuxStruct27 (AuxNs200 aux_decl_252)
open aux_sym_3197 (aux_sym_2928)

def aux_sym_388 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ n : ℕ, ∀ m ≥ G n, ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  aux_sym_9017.AuxNs360 k K → auxDef_13048 k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → adjoin k {a | ∃ g g', AuxNs315 D m g ∧ AuxNs315 D m g' ∧ a = g / g'} = ⊤
def auxDef_13971 : Prop := computableAevalEvalDef fun _ B k L _ _ _ => {W : IntermediateField k L | auxDef_13048 k W}.encard ≤ B
def AuxNs8 : Prop := computableAevalEvalDef fun _ B k L _ _ _ => ∀ (W : Type) [Field W] [Algebra k W], auxDef_13048 k W → ENat.card (W →ₐ[k] L) ≤ B
def auxDef_122 : Prop := intermediateFieldDef_9 fun _ B K X => (∃ e, aux_sym_9017.AuxStruct27.AuxNs4911 e X) → AuxNs397 B K X
def AuxNs5666 : Prop := intermediateFieldDef_9 fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ aux_decl_252 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, auxDef_7465 X Z ∧ AuxNs200 B Z ∧ ∀ e, ¬ aux_sym_9017.AuxStruct27.AuxNs4911 e Z
def AuxNs20 : Prop := intermediateFieldDef_9 fun {k _ N} _ B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → auxDef_13048 k (adjoin k (range ξ))) → (aux_decl_252 K X).encard ≤ B
def AuxNs5459 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ) (X : Set (Fin N → k)), N ≤ σ → AuxNs200 σ X →
  ∀ (R : Type) [Field R] [Algebra k R] (ξ : Fin N → R), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → auxDef_13048 k (adjoin k (range ξ)) →
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ G σ ∧ aeval ξ P ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra k E] [AuxNs699 k E] (y : Fin N → E),
      (∀ Q : MvPolynomial (Fin N) k, aeval ξ Q = 0 → aeval y Q = 0) → aeval y P ≠ 0 → ∀ i, aux_sym_377 k (y i) ≤ G σ * (aux_sym_2928 k E - 1)
def aux_sym_10349 (q : ℕ → ∀ (Ω : Type) [Field Ω] {σ N : ℕ}, (Fin σ → MvPolynomial (Fin N) Ω) → MvPolynomial (Fin N) Ω → Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (Ω k R : Type) [Field Ω] [Field k] [IsAlgClosed k] [CharZero k] [Field R] [Algebra Ω k] [Algebra k R] (σ N : ℕ)
    (T : Fin σ → MvPolynomial (Fin N) Ω) (ξ : Fin N → R), N ≤ σ → (∀ i, (T i).totalDegree ≤ σ) →
    (∀ P : MvPolynomial (Fin N) k, aeval ξ P = 0 ↔ ∀ x : Fin N → k, (∀ i, aeval x (T i) = 0) → eval x P = 0) → adjoin k (range ξ) ≠ ⊥ → auxDef_13048 k (adjoin k (range ξ)) →
      ∃ P : MvPolynomial (Fin N) Ω, P.totalDegree ≤ G σ ∧ (∃ x : Fin N → k, (∀ i, aeval x (T i) = 0) ∧ aeval x P ≠ 0) ∧ q (G σ) Ω T P
def auxDef_42 : Prop := aux_sym_10349 fun B Ω _ _ N T P => ∀ (k E : Type) [Field k] [IsAlgClosed k] [Field E] [Algebra k E] [AuxNs699 k E] [Algebra Ω E] (H : ℕ),
  (∀ i α, aux_sym_377 k (algebraMap Ω E ((T i).coeff α)) ≤ H) → (∀ α, aux_sym_377 k (algebraMap Ω E (P.coeff α)) ≤ B * H) ∧
    ∀ y : Fin N → E, (∀ i, aeval y (T i) = 0) → aeval y P ≠ 0 → ∀ i, aux_sym_377 k (y i) ≤ B * (H + aux_sym_2928 k E)
def AuxNs4519 : Prop := aux_sym_10349 fun B Ω _ _ N T P => ∀ (F : Type) [Field F] [NumberField F] [Algebra Ω F] (H : ℝ),
  (∀ i α, logHeight₁ (algebraMap Ω F ((T i).coeff α)) ≤ H) → (∀ α, logHeight₁ (algebraMap Ω F (P.coeff α)) ≤ B * (H + finrank ℚ F)) ∧
    ∀ y : Fin N → F, (∀ i, aeval y (T i) = 0) → aeval y P ≠ 0 →
      ∀ i, logHeight₁ (y i) ≤ B * (H + Real.log |(discr F : ℝ)| + finrank ℚ F * (1 + Real.log (finrank ℚ F)) ^ B)
def aux_decl_398 : Prop := aux_sym_388 ∧ auxDef_13971 ∧ AuxNs8
def AuxNs395 : Prop := auxDef_122 ∧ AuxNs5666 ∧ AuxNs20
def AuxNs1028 : Prop := AuxNs5459 ∧ auxDef_42 ∧ AuxNs4519
end AuxNs2186.AuxStruct27
