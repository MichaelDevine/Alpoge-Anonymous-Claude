import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly24

set_option autoImplicit false
noncomputable section
namespace AuxNs2186
open MvPolynomial IntermediateField AuxNs5946 GT
open aux_sym_9017.AuxStruct27 (AuxNs200 aux_decl_252)

def AuxNs3403 {k : Type} [Field k] {N : ℕ} (σ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (W : IntermediateField k L),
    (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ W ≤ adjoin k (Set.range ξ) ∧ W ≠ ⊥ ∧ AuxNs345 σ k W
def auxDef_115 : Prop := intermediateFieldDef_9 fun σ B K X => AuxNs3403 σ X → AuxNs397 B K X
def AuxNs35 : Prop := intermediateFieldDef_9 fun σ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ aux_decl_252 K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, auxDef_7465 X Z ∧ AuxNs200 B Z ∧ ¬ AuxNs3403 σ Z
def AuxNs896 : Prop := ∀ n : ℕ, ∃ σ, ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], Algebra.trdeg k K ≤ n → auxDef_13048 k K → AuxNs345 σ k K
def numberFieldDerivationMvpolyDef : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ σ, ∀ n ∈ Set.Icc 1 σ, ∀ m ∈ Set.Icc 1 σ, ∀ (K R : Type) [Field K] [NumberField K] [Field R] [Algebra K R]
  (z : Fin n → R) (D : Fin n → Derivation K R R) (r : ℕ) (ψ : Fin r → R), Module.finrank ℚ K ≤ σ → aux_sym_9017.AuxNs360 K R →
  IsTranscendenceBasis K z → (Matrix.of fun i j => D i (z j)) = 1 →
  (∀ᶠ j : ℕ in Filter.atTop, Module.rank K (Submodule.span K {g | AuxNs315 D j g}) ≤ σ * j ^ n) →
  Submodule.span K (Set.range ψ) = {g | AuxNs315 D m g} → adjoin K {a | ∃ i j, a = ψ i / ψ j} = ⊤ →
    ∃ B ≤ G σ, ∃ P : MvPolynomial (Fin r) K, P.IsHomogeneous B ∧ aeval ψ P ≠ 0 ∧
      ∀ x, (∀ (e : ℕ) (Q : MvPolynomial (Fin r) K), Q.IsHomogeneous e → aeval ψ Q = 0 → eval x Q = 0) → eval x P = 0

def auxDef_8430 : Prop := auxDef_115 ∧ AuxNs35 ∧ AuxNs896 ∧ numberFieldDerivationMvpolyDef
end AuxNs2186
