import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly25

set_option autoImplicit false
noncomputable section
namespace aux_sym_9017
open MvPolynomial IntermediateField AuxNs5946 GT

def AuxNs6835 (p : ∀ (k Ω R : Type) [Field k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R], Prop) : Prop :=
  ∀ (k Ω R : Type) [Field k] [CharZero k] [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R], p k Ω R
def AuxNs360 (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] : Prop := ∀ a : R, IsAlgebraic Ω a → a ∈ (⊥ : IntermediateField Ω R)
def AuxNs216 {Ω R L I : Type} [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] (ι : I → R →ₐ[Ω] L) : Prop :=
  ⨆ i, (ι i).fieldRange = ⊤ ∧ Algebra.trdeg Ω L = Fintype.card I * Algebra.trdeg Ω R

def intermediateFieldAlgHomDef_16 : Prop := AuxNs6835 fun k Ω R _ _ _ _ _ _ => AuxNs360 Ω R → auxDef_13048 Ω R →
  ∃ n₀, ∀ n ≥ n₀, ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] (ι : Fin n → R →ₐ[Ω] L), AuxNs216 ι →
    ∃ W : IntermediateField k L, auxDef_13048 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
def auxDef_6544 : Prop := AuxNs6835 fun k Ω R _ _ _ _ _ _ => auxDef_13048 k Ω → auxDef_13048 Ω R → auxDef_13048 k R
def intermediateFieldRingHomAlgHomDef_2 : Prop := AuxNs6835 fun k Ω R _ _ _ _ _ _ => (⊤ : IntermediateField k R).FG → Algebra.trdeg k Ω = 1 →
  ∀ (O : ValuationSubring R) (S : Type) [Field S] [Algebra k S] (φ : O →+* S), Function.Surjective φ → IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k R c, h⟩ = algebraMap k S c) → (∃ t : Ω, algebraMap Ω R t ∉ O) →
    Algebra.trdeg k S = Algebra.trdeg Ω R → auxDef_13048 k S → auxDef_13048 Ω R

section
variable {N : ℕ}
def AuxNs200 (δ : ℕ) (X : Set (Fin N → aux_sym_7787)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) aux_sym_7787), (∀ A ∈ T, A.totalDegree ≤ δ) ∧ X = {x | ∀ A ∈ T, eval x A = 0}
def AuxNs4911 (δ : ℕ) (X : Set (Fin N → aux_sym_7787)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra aux_sym_7787 L) (ξ : Fin N → L) (a : Fin δ → MvPolynomial (Fin N) aux_sym_7787) (b : MvPolynomial (Fin N) aux_sym_7787)
    (W : IntermediateField aux_sym_7787 L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
    W = adjoin aux_sym_7787 (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ auxDef_13048 aux_sym_7787 W
def aux_decl_252 (K : IntermediateField ℚ aux_sym_7787) (X : Set (Fin N → aux_sym_7787)) : Set (Fin N → aux_sym_7787) := {x ∈ X | ∀ i, x i ∈ K}
end
def intermediateFieldDef_9 (p : ∀ {N : ℕ}, ℕ → ℕ → IntermediateField ℚ aux_sym_7787 → Set (Fin N → aux_sym_7787) → Prop) : Prop :=
  ∀ N δ d : ℕ, ∃ B, ∀ K : IntermediateField ℚ aux_sym_7787, Module.rank ℚ K ≤ d → ∀ X : Set (Fin N → aux_sym_7787), AuxNs200 δ X → p δ B K X

def auxDef_122 : Prop := intermediateFieldDef_9 fun δ B K X => AuxNs4911 δ X →
  ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ aux_decl_252 K X, eval x P = 0
def aux_sym_280 : Prop := ∀ μ : ℕ → ℕ, intermediateFieldDef_9 fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ aux_decl_252 K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, auxDef_7465 X Z ∧ ∃ e ≤ B, AuxNs200 e Z ∧ ¬ AuxNs4911 (μ e) Z
def AuxNs20 : Prop := intermediateFieldDef_9 fun {N} _ B K X => (∀ (L : Type) [Field L] [Algebra aux_sym_7787 L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → auxDef_13048 aux_sym_7787 (adjoin aux_sym_7787 (Set.range ξ))) → (aux_decl_252 K X).encard ≤ B
def AuxNs5871 : Prop := ∀ δ d : ℕ, ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (q : Polynomial K), Module.finrank ℚ K ≤ d →
  Squarefree q → q.natDegree ∈ Set.Icc 5 δ → {p : K × K | p.2 ^ 2 = q.eval p.1}.encard ≤ B

def aux_decl_398 : Prop := intermediateFieldAlgHomDef_16 ∧ auxDef_6544 ∧ intermediateFieldRingHomAlgHomDef_2
def AuxNs305 : Prop := aux_decl_398 ∧ auxDef_122 ∧ aux_sym_280 ∧ AuxNs20 ∧ AuxNs5871

end aux_sym_9017
