import Proofs.NumberField.NumberFieldFinrankAlgHom3
import Proofs.NumberField.NumberFieldMvpolyFinrank88

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial AuxNs3019.AuxNs3294

def AuxNs6036.AuxNs6103.mvpolyAlgHomAevalDef_36 {F : aux_decl_563} {A : AuxNs6036 F} {r n : ℕ} (c : A.AuxNs6103 (r + 1)) (X : Set A.X.left)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) : Prop :=
  ∀ (P Q : A.AuxStruct13 (algebraMap F aux_sym_335)) x y, Set.range P.left ⊆ X → Set.range Q.left ⊆ X → c.AuxNs5668 P x →
    c.AuxNs5668 Q y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → c.AuxNs5668 (P * Q⁻¹) fun l => aeval (Sum.elim x y) (law j l)

def OffCosetsWithInternal (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : aux_decl_563) [NumberField F] (A : AuxNs6036 F) (r : ℕ) (c : A.AuxNs6103 (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), AuxNs70 σ →
    (∀ y : Fin (r + 1) → aux_sym_335, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.AuxNs5668 P y ∧ Set.range P.left ⊆ X)) → c.mvpolyAlgHomAevalDef_36 X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.AuxStruct13 (algebraMap F aux_sym_335)) (z : Fin (r + 1) → F), c.AuxNs5668 P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.AuxStruct13 (algebraMap F aux_sym_335)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, aux_decl_970 (σ i) + ∑ j, ∑ l, aux_decl_970 (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AdditionLawsExistInternal : Prop :=
  ∀ (F : aux_decl_563) [NumberField F] (A : AuxNs6036 F) (r : ℕ) (c : A.AuxNs6103 (r + 1)) (X : Set A.X.left),
    IsClosed X → ∃ (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), AuxNs70 σ ∧
      (∀ y : Fin (r + 1) → aux_sym_335, y ≠ 0 →
        ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.AuxNs5668 P y ∧ Set.range P.left ⊆ X)) ∧ c.mvpolyAlgHomAevalDef_36 X law

end AuxNs4536
