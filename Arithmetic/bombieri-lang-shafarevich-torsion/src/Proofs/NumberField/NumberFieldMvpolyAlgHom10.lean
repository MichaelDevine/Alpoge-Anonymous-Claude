import Mathlib
set_option autoImplicit false

noncomputable section
namespace aux_sym_4686
open MvPolynomial Filter

abbrev aux_sym_360 (K : Type) [Field K] := MvPolynomial (Fin 2) K
abbrev aux_sym_5908 (K : Type) [Field K] := aux_sym_360 K ≃ₐ[K] aux_sym_360 K
section
variable {K : Type} [Field K]
def aux_sym_47 (f : aux_sym_5908 K) (x : Fin 2 → K) : Fin 2 → K := fun i => eval x (f (X i))
def aux_sym_377 (f : aux_sym_5908 K) : ℕ := max (f (X 0)).totalDegree (f (X 1)).totalDegree
def auxDef_9158 (f : aux_sym_5908 K) : Prop := ¬ ∃ c, ∀ n : ℕ, aux_sym_377 (f ^ n) ≤ c
def AuxStruct325 (f : aux_sym_5908 K) : Set (Fin 2 → K) := Function.periodicPts (aux_sym_47 f)
def aux_sym_5085 (P : aux_sym_360 K) : Set (Fin 2 → K) := {x | eval x P = 0}
def auxDef_152 (f : aux_sym_5908 K) (C : Set (Fin 2 → K)) : Prop :=
  ∃ (σ : aux_sym_5908 K) (l : ℕ), 0 < l ∧ σ * σ = 1 ∧ σ * f ^ l * σ = (f ^ l)⁻¹ ∧ Function.fixedPoints (aux_sym_47 σ) = C
def AuxNs4985 (f g : aux_sym_5908 K) : Prop := ∃ m n : ℤ, m ≠ 0 ∧ n ≠ 0 ∧ f ^ m = g ^ n
def AuxNs1384 (f g : aux_sym_5908 K) (S : Set (Fin 2 → K)) : Prop :=
  ∃ T : Finset (aux_sym_360 K), (∀ P ∈ T, Irreducible P ∧ auxDef_152 f (aux_sym_5085 P) ∧ auxDef_152 g (aux_sym_5085 P)) ∧ (S \ ⋃ P ∈ T, aux_sym_5085 P).Finite
end

def auxDef_11933 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f : aux_sym_5908 K), auxDef_9158 f →
  ∀ P : aux_sym_360 K, Irreducible P → ((AuxStruct325 f ∩ aux_sym_5085 P).Infinite ↔ auxDef_152 f (aux_sym_5085 P))
def auxDef_1939 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (f g : aux_sym_5908 K), auxDef_9158 f → auxDef_9158 g →
  (¬ AuxNs4985 f g ↔ AuxNs1384 f g (AuxStruct325 f ∩ AuxStruct325 g))

abbrev aux_sym_7787 : Type := AlgebraicClosure ℚ
def aux_decl_136 (x : Fin 2 → aux_sym_7787) : ℝ := ∑ i, NumberField.absLogHeight₁ (x i)
def small (f : aux_sym_5908 aux_sym_7787) (ε : ℝ) : Set (Fin 2 → aux_sym_7787) :=
  {x | ∃ᶠ n : ℕ in atTop, aux_decl_136 (aux_sym_47 (f ^ n) x) + aux_decl_136 (aux_sym_47 (f ^ n)⁻¹ x) ≤ ε * aux_sym_377 (f ^ n)}
def AuxNs4944 : Prop := ∀ f : aux_sym_5908 aux_sym_7787, auxDef_9158 f → ∀ P : aux_sym_360 aux_sym_7787, Irreducible P → ¬ auxDef_152 f (aux_sym_5085 P) →
  ∃ ε > 0, (small f ε ∩ aux_sym_5085 P).Finite
def auxDef_5080 : Prop := ∀ f g : aux_sym_5908 aux_sym_7787, auxDef_9158 f → auxDef_9158 g → ¬ AuxNs4985 f g → ∃ ε > 0, AuxNs1384 f g (small f ε ∩ small g ε)

end aux_sym_4686
