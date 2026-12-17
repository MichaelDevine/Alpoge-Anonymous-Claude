import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal7

set_option autoImplicit false
noncomputable section
namespace AuxNs2186
open MvPolynomial IntermediateField AuxNs5946 GT
open aux_sym_9017.AuxStruct27 (AuxNs200 aux_decl_252)

def AuxNs345 (σ : ℕ) (k K : Type) [Field k] [Field K] [Algebra k K] : Prop :=
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ m ≤ σ ∧ g ≠ 0 ∧ AuxNs315 D m g ∧ ∀ i, AuxNs315 D m (g * z i)
section
variable {k : Type} [Field k] {N : ℕ}
def AuxNs4911 (σ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ σ) ∧ b.totalDegree ≤ σ ∧
    W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ AuxNs345 σ k W
def AuxNs397 (B : ℕ) (K : Set k) (X : Set (Fin N → k)) : Prop :=
  ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ aux_decl_252 K X, eval x P = 0
end
def intermediateFieldDef_9 (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ → ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ → ∀ X : Set (Fin N → k), AuxNs200 σ X → p σ (G σ) (K : Set k) X

def auxDef_122 : Prop := intermediateFieldDef_9 fun σ B K X => AuxNs4911 σ X → AuxNs397 B K X
def auxDef_101 : Prop := intermediateFieldDef_9 fun {k _ N} _ B K X => ∀ (F : MvPolynomial (Fin N) k) (δ : ℕ), 3 ≤ N → N < δ → F.IsHomogeneous δ →
  (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → X = {x | eval x F = 0} → AuxNs397 B K X
def aux_sym_280 : Prop := ∀ μ : ℕ → ℕ, Computable μ → intermediateFieldDef_9 fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ aux_decl_252 K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, auxDef_7465 X Z ∧ ∃ e ≤ B, AuxNs200 e Z ∧ ¬ AuxNs4911 (μ e) Z
def AuxNs20 : Prop := intermediateFieldDef_9 fun {k _ N} σ B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → AuxNs345 σ k (adjoin k (Set.range ξ))) → (aux_decl_252 K X).encard ≤ B

def AuxNs305 : Prop := auxDef_122 ∧ auxDef_101 ∧ aux_sym_280 ∧ AuxNs20
end AuxNs2186
