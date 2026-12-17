import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly48

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017.AuxStruct27
open MvPolynomial IntermediateField AuxNs5946 GT

section
variable {k : Type} [Field k] {N : ℕ}
def AuxNs200 (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ δ) ∧ X = {x | ∀ A ∈ T, eval x A = 0}
def AuxNs4911 (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (a : Fin δ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
    W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ auxDef_13048 k W
def aux_decl_252 (K : Set k) (X : Set (Fin N → k)) : Set (Fin N → k) := {x ∈ X | ∀ i, x i ∈ K}
end
def intermediateFieldDef_9 (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N δ d : ℕ), ∃ B, ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ d → ∀ X : Set (Fin N → k), AuxNs200 δ X → p δ B (K : Set k) X

def auxDef_122 : Prop := intermediateFieldDef_9 fun δ B K X => AuxNs4911 δ X →
  ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ aux_decl_252 K X, eval x P = 0
def aux_sym_280 : Prop := ∀ μ : ℕ → ℕ, intermediateFieldDef_9 fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ aux_decl_252 K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, auxDef_7465 X Z ∧ ∃ e ≤ B, AuxNs200 e Z ∧ ¬ AuxNs4911 (μ e) Z
def AuxNs20 : Prop := intermediateFieldDef_9 fun {k _ N} _ B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → auxDef_13048 k (adjoin k (Set.range ξ))) → (aux_decl_252 K X).encard ≤ B
def AuxNs125 : Prop := ∀ (ι ν : Type) [Fintype ι] [Fintype ν] (T : Set (MvPolynomial (ι ⊕ ν) ℚ)) (𝔭 : Ideal (MvPolynomial ι ℚ)), 𝔭.IsPrime →
  ∃ s ∉ 𝔭, ∃ g : Prop, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (c : ι → k), (∀ P ∈ 𝔭, aeval c P = 0) → aeval c s ≠ 0 →
    ∀ (L : Type) [Field L] [Algebra k L] (ξ : ν → L), (∀ P : MvPolynomial ν k, aeval ξ P = 0 ↔ ∀ x, (∀ A ∈ T, aeval (Sum.elim c x) A = 0) → eval x P = 0) →
      (auxDef_13048 k (adjoin k (Set.range ξ)) ↔ g)

def AuxNs305 : Prop := auxDef_122 ∧ aux_sym_280 ∧ AuxNs20

end aux_sym_9017.AuxStruct27
