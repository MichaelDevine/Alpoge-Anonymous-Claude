import Proofs.NumberField.NumberFieldFinrankAlgHom3
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation44

namespace AuxNs4536

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial AuxNs3019.AuxNs4389

def numberFieldMvpolyFinrankDef_107 : Prop :=
  ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K) (r : ℕ) (c : A.AuxNs6103 (r + 1))
    (s : MvPolynomial (Fin (r + 1)) K) (e : ℕ), s.IsHomogeneous e → (∃ P y, c.AuxNs5668 P y ∧ aeval y s ≠ 0) →
    (∀ (f : MvPolynomial (Fin (r + 1)) K) (m : ℕ), f.IsHomogeneous m →
      (∀ P y, c.AuxNs5668 P y → aeval y s = 0 → aeval y f = 0) → ∀ j, ∃ t : MvPolynomial (Fin (r + 1)) K,
        ∀ P y, c.AuxNs5668 P y → y j = 1 → aeval y f = aeval y (s * t)) →
    ∀ ε > (0 : ℝ), ∃ (Z : Set A.X.left) (B : ℕ → ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ (F : aux_decl_563) [NumberField F] (h : K ≤ F)
      (P : A.AuxStruct13 (algebraMap K aux_sym_335)) (z : Fin (r + 1) → F), c.AuxNs5668 P (fun l => z l) →
      (∃ H : Subgroup (A.AuxStruct13 (algebraMap K aux_sym_335)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ Z) ∨
        (e - ε) * logHeight z ≤ sumDef_48 z (eval₂ (IntermediateField.inclusion h : K →+* F) z s) e +
          B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def numberFieldMvpolyFinrankDef_75 : Prop :=
  ∀ (K : aux_decl_563) [NumberField K] (A : AuxNs6036 K) (r : ℕ) (c : A.AuxNs6103 (r + 1)) (n : ℕ)
    (σ : Fin n → MvPolynomial (Fin (r + 1)) K) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) → ∀ W : Set A.X.left, IsClosed W →
    (∀ P y, c.AuxNs5668 P y → (∀ i, aeval y (σ i) = 0) → Set.range P.left ⊆ W) →
    (∀ Y ⊆ W, IsClosed Y → IsIrreducible Y → ∃ Y', IsClosed Y' ∧ IsIrreducible Y' ∧ Y ⊂ Y' ∧ Y' ≠ Set.univ) →
    ∀ ε > (0 : ℝ), ∃ (Z : Set A.X.left) (B : ℕ → ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ (F : aux_decl_563) [NumberField F] (h : K ≤ F)
      (P : A.AuxStruct13 (algebraMap K aux_sym_335)) (z : Fin (r + 1) → F), c.AuxNs5668 P (fun l => z l) →
      (∃ H : Subgroup (A.AuxStruct13 (algebraMap K aux_sym_335)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ Z) ∨
        (e - ε) * logHeight z ≤ logHeight (fun i => eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i)) +
          B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end AuxNs4536
