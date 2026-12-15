import Proofs.SchemesCurves.AbelianSettingSchemesCurvesNs232

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField

def MvpolyPolyStruct344 : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (X : Set A.X.left), IsClosed X →
    ∀ Γ Γ₀ : Subgroup (A.CoreArithmeticNs62 (algebraMap K Algebraic2)), Γ₀.FG → (∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) →
      ∃ s : Finset (A.CoreArithmeticNs62 (algebraMap K Algebraic2) × Subgroup (A.CoreArithmeticNs62 (algebraMap K Algebraic2))),
        ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

namespace SchemesCurvesNs232

def MvpolyPolyStruct344 : Prop :=
  ∀ (K : Ground) [NumberField K] (G : SchemesCurvesNs232 K) (X : Set G.X.left), IsClosed X →
    ∀ Γ Γ₀ : Subgroup G.CoreArithmeticNs62, Γ₀.FG → (∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) →
      ∃ s : Finset (G.CoreArithmeticNs62 × Subgroup G.CoreArithmeticNs62), ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def IsArtinGaloisEqPred1882 : Prop :=
  ∀ (K : Ground) [NumberField K] (G : SchemesCurvesNs232 K) (X : Set G.X.left), IsClosed X →
    ∃ s : Finset (G.CoreArithmeticNs62 × Subgroup G.CoreArithmeticNs62),
      ∀ P, (IsOfFinOrder P ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

end SchemesCurvesNs232
end AbelianSetting
