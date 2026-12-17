import Proofs.IntermediateField.IntermediateFieldMvpolyIdeal7

set_option autoImplicit false
namespace AuxNs2186.AuxNs395
open MvPolynomial IntermediateField AuxNs5946 GT aux_sym_9017.AuxStruct27 Set
def intermediateFieldDef_9 (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ → ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ → ∀ X : Set (Fin N → k), AuxNs200 σ X → p (ack 23 (σ + 1)) (K : Set k) X
def auxDef_122 : Prop := intermediateFieldDef_9 fun B K X => (∃ e, AuxNs4911 e X) → ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ aux_decl_252 K X, eval x P = 0
def AuxNs5666 : Prop := intermediateFieldDef_9 fun B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ aux_decl_252 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, auxDef_7465 X Z ∧ AuxNs200 B Z ∧ ∀ e, ¬ AuxNs4911 e Z
def AuxNs20 : Prop := intermediateFieldDef_9 fun {k _ N} B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → auxDef_13048 k (adjoin k (range ξ))) → (aux_decl_252 K X).encard ≤ B
end AuxNs2186.AuxNs395
