import Proofs.Scheme.SchemeNumberFieldMvpolyDefs3

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField

def numberFieldFinsetDef_13 : Prop :=
  ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K) (X : Set A.X.left), IsClosed X →
    ∀ Γ Γ₀ : Subgroup (A.AuxStruct13 (algebraMap K aux_sym_335)), Γ₀.FG → (∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) →
      ∃ s : Finset (A.AuxStruct13 (algebraMap K aux_sym_335) × Subgroup (A.AuxStruct13 (algebraMap K aux_sym_335))),
        ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

namespace AuxNs1624

def numberFieldFinsetDef_13 : Prop :=
  ∀ (K : aux_decl_563) [NumberField K] (G : AuxNs1624 K) (X : Set G.X.left), IsClosed X →
    ∀ Γ Γ₀ : Subgroup G.AuxStruct13, Γ₀.FG → (∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) →
      ∃ s : Finset (G.AuxStruct13 × Subgroup G.AuxStruct13), ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def auxDef_11933 : Prop :=
  ∀ (K : aux_decl_563) [NumberField K] (G : AuxNs1624 K) (X : Set G.X.left), IsClosed X →
    ∃ s : Finset (G.AuxStruct13 × Subgroup G.AuxStruct13),
      ∀ P, (IsOfFinOrder P ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

end AuxNs1624
end AuxNs4536
