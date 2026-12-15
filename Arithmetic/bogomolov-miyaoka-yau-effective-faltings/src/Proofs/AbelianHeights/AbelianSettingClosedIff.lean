import Proofs.SchemesCurves.AbelianSettingAlgebraic2Part2

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module

def IsClosedIffPred : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (X : Set A.X.left), IsClosed X →
    ∀ Γ : Subgroup (A.CoreArithmeticNs62 (algebraMap K Algebraic2)), Γ.FG →
      ∃ s : Finset (A.CoreArithmeticNs62 (algebraMap K Algebraic2) × Subgroup (A.CoreArithmeticNs62 (algebraMap K Algebraic2))),
        ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def IsClosedExistsPred : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (m : ℕ) (c : A.WittSubspaceNs1084 m) (X : Set A.X.left), IsClosed X →
    ∃ B : ℕ → ℝ, ∀ (F : Ground) [NumberField F], K ≤ F →
      ∀ (P : A.CoreArithmeticNs62 (algebraMap K Algebraic2)) (z : Fin m → F), c.SchemesCurvesNs798 P (fun l => z l) →
        Set.range P.left ⊆ X →
        (∃ H : Subgroup (A.CoreArithmeticNs62 (algebraMap K Algebraic2)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
          logHeight z ≤ B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end AbelianSetting
