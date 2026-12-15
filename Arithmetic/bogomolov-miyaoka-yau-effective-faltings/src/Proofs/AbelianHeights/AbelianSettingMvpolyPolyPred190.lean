import Proofs.AbelianHeights.AbelianSettingClosedIff
import Proofs.AbelianHeights.LogCotangentCoeffHeight

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries.LogCotangent

def AbelianVariety.WittSubspaceNs1084.IsMvpolyPolyPropPred190 {F : Ground} {A : AbelianVariety F} {r n : ℕ} (c : A.WittSubspaceNs1084 (r + 1)) (X : Set A.X.left)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) : Prop :=
  ∀ (P Q : A.CoreArithmeticNs62 (algebraMap F Algebraic2)) x y, Set.range P.left ⊆ X → Set.range Q.left ⊆ X → c.SchemesCurvesNs798 P x →
    c.SchemesCurvesNs798 Q y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → c.SchemesCurvesNs798 (P * Q⁻¹) fun l => aeval (Sum.elim x y) (law j l)

def OffCosetsWith (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.WittSubspaceNs1084 (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous2 σ →
    (∀ y : Fin (r + 1) → Algebraic2, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.SchemesCurvesNs798 P y ∧ Set.range P.left ⊆ X)) → c.IsMvpolyPolyPropPred190 X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.CoreArithmeticNs62 (algebraMap F Algebraic2)) (z : Fin (r + 1) → F), c.SchemesCurvesNs798 P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.CoreArithmeticNs62 (algebraMap F Algebraic2)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, coeffHeight (σ i) + ∑ j, ∑ l, coeffHeight (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def AdditionLawsExist : Prop :=
  ∀ (F : Ground) [NumberField F] (A : AbelianVariety F) (r : ℕ) (c : A.WittSubspaceNs1084 (r + 1)) (X : Set A.X.left),
    IsClosed X → ∃ (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous2 σ ∧
      (∀ y : Fin (r + 1) → Algebraic2, y ≠ 0 →
        ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.SchemesCurvesNs798 P y ∧ Set.range P.left ⊆ X)) ∧ c.IsMvpolyPolyPropPred190 X law

end AbelianSetting
