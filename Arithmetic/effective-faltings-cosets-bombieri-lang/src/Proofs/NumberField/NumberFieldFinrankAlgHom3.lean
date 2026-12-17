import Proofs.Scheme.SchemeIntermediateFieldNumberField28

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module

def auxDef_10677 : Prop :=
  ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K) (X : Set A.X.left), IsClosed X →
    ∀ Γ : Subgroup (A.AuxStruct13 (algebraMap K aux_sym_335)), Γ.FG →
      ∃ s : Finset (A.AuxStruct13 (algebraMap K aux_sym_335) × Subgroup (A.AuxStruct13 (algebraMap K aux_sym_335))),
        ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def numberFieldFinrankSubgroupDef : Prop :=
  ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K) (m : ℕ) (c : A.AuxNs6103 m) (X : Set A.X.left), IsClosed X →
    ∃ B : ℕ → ℝ, ∀ (F : aux_decl_563) [NumberField F], K ≤ F →
      ∀ (P : A.AuxStruct13 (algebraMap K aux_sym_335)) (z : Fin m → F), c.AuxNs5668 P (fun l => z l) →
        Set.range P.left ⊆ X →
        (∃ H : Subgroup (A.AuxStruct13 (algebraMap K aux_sym_335)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
          logHeight z ≤ B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end AuxNs4536
