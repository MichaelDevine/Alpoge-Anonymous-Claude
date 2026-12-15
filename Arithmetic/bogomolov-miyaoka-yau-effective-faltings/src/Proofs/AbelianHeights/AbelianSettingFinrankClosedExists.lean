import Proofs.SchemesCurves.AbelianSettingSchemesCurvesNs232

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module

def IsFinrankClosedExistsPred (α : ℕ → ℕ) : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (r : ℕ) (c : A.WittSubspaceNs1084 (r + 1)) (X : Set A.X.left), IsClosed X →
    ∃ (g : ℕ) (𝓗 : ℕ → Finset (Subgroup (A.CoreArithmeticNs62 (algebraMap K Algebraic2)))), ∀ (F : Ground) [NumberField F], K ≤ F →
      ∀ (P : A.CoreArithmeticNs62 (algebraMap K Algebraic2)) (n : ℕ) (z : Fin (r + 1) → F), Set.range P.left ⊆ X → n ≠ 0 →
        c.SchemesCurvesNs798 (P ^ n) (fun l => z l) → ∃ H ∈ 𝓗 (finrank ℚ F), ∃ (Q : A.CoreArithmeticNs62 (algebraMap K Algebraic2))
          (F' : Ground) (_ : NumberField F') (y : Fin (r + 1) → F'), F ≤ F' ∧ c.SchemesCurvesNs798 Q (fun l => y l) ∧
          Q⁻¹ * P ∈ H ∧ (∀ b ∈ H, Set.range (Q * b).left ⊆ X) ∧ finrank ℚ F' ≤ α (g + finrank ℚ F) * finrank ℚ F ∧
          logHeight y ≤ α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

namespace SchemesCurvesNs232

def IsClosedExistsPred4 (α : ℕ → ℕ) (β : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Ground) [NumberField K] (G : SchemesCurvesNs232 K), ∃ (m : ℕ) (c : G.WittSubspaceNs1084 m),
    ∀ X : Set G.X.left, IsClosed X → ∃ (g : ℕ) (𝓗 : Finset (Subgroup G.CoreArithmeticNs62)), ∀ (F : Ground) [NumberField F], K ≤ F →
      ∀ (P : G.CoreArithmeticNs62) (z : Fin m → F), c.SchemesCurvesNs798 P (fun l => z l) → Set.range P.left ⊆ X →
        ∃ H ∈ 𝓗, ∃ (Q : G.CoreArithmeticNs62) (F' : Ground) (_ : NumberField F') (y : Fin m → F'), F ≤ F' ∧
          c.SchemesCurvesNs798 Q (fun l => y l) ∧ Q⁻¹ * P ∈ H ∧ (∀ b ∈ H, Set.range (Q * b).left ⊆ X) ∧
          finrank ℚ F' ≤ α g * finrank ℚ F ∧
          logHeight y ≤ α g * c.IsMvpolyPolyFinPlaceExistsPred2 z + β g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end SchemesCurvesNs232
end AbelianSetting
