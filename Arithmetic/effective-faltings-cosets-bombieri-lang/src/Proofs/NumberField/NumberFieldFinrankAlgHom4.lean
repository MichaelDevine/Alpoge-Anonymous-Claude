import Proofs.Scheme.SchemeNumberFieldMvpolyDefs3

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module

def numberFieldFinrankAlgHomDef_26 (α : ℕ → ℕ) : Prop :=
  ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K) (r : ℕ) (c : A.AuxNs6103 (r + 1)) (X : Set A.X.left), IsClosed X →
    ∃ (g : ℕ) (𝓗 : ℕ → Finset (Subgroup (A.AuxStruct13 (algebraMap K aux_sym_335)))), ∀ (F : aux_decl_563) [NumberField F], K ≤ F →
      ∀ (P : A.AuxStruct13 (algebraMap K aux_sym_335)) (n : ℕ) (z : Fin (r + 1) → F), Set.range P.left ⊆ X → n ≠ 0 →
        c.AuxNs5668 (P ^ n) (fun l => z l) → ∃ H ∈ 𝓗 (finrank ℚ F), ∃ (Q : A.AuxStruct13 (algebraMap K aux_sym_335))
          (F' : aux_decl_563) (_ : NumberField F') (y : Fin (r + 1) → F'), F ≤ F' ∧ c.AuxNs5668 Q (fun l => y l) ∧
          Q⁻¹ * P ∈ H ∧ (∀ b ∈ H, Set.range (Q * b).left ⊆ X) ∧ finrank ℚ F' ≤ α (g + finrank ℚ F) * finrank ℚ F ∧
          logHeight y ≤ α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

namespace AuxNs1624

def numberFieldFinrankSubgroupDef_2 (α : ℕ → ℕ) (β : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : aux_decl_563) [NumberField K] (G : AuxNs1624 K), ∃ (m : ℕ) (c : G.AuxNs6103 m),
    ∀ X : Set G.X.left, IsClosed X → ∃ (g : ℕ) (𝓗 : Finset (Subgroup G.AuxStruct13)), ∀ (F : aux_decl_563) [NumberField F], K ≤ F →
      ∀ (P : G.AuxStruct13) (z : Fin m → F), c.AuxNs5668 P (fun l => z l) → Set.range P.left ⊆ X →
        ∃ H ∈ 𝓗, ∃ (Q : G.AuxStruct13) (F' : aux_decl_563) (_ : NumberField F') (y : Fin m → F'), F ≤ F' ∧
          c.AuxNs5668 Q (fun l => y l) ∧ Q⁻¹ * P ∈ H ∧ (∀ b ∈ H, Set.range (Q * b).left ⊆ X) ∧
          finrank ℚ F' ≤ α g * finrank ℚ F ∧
          logHeight y ≤ α g * c.numberFieldIdealLogDef_6 z + β g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end AuxNs1624
end AuxNs4536
