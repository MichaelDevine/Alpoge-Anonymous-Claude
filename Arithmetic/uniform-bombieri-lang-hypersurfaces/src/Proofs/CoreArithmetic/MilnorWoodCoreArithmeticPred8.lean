import Proofs.LinearRecurrence.MilnorWoodCoreArithmeticNs30

noncomputable section

namespace Arithmetic2.MilnorWood

def MatrixLinearNs626.IsCoreArithmeticPropPred8 {X : Type} [TopologicalSpace X] {n k d : ℕ} (U : MatrixLinearNs626 X n) (y : X → Plane k d)
    (ψ θ : X → ℝ) : Prop := ∀ σ, U.IsMvpolyPolyCoeffEqZeroPred2 σ →
  (∃ N e u, Plane.IsModel (y ∘ σ) N e u ∧ ¬Plane.IsLinearRecurrenceEqPred132 u ∧ IsLogNormAbsEventuallyPred σ ψ (e / N) ∧
    (e = 0 → (u 0).PolynomialRingsNs74 → IsLogNormAbsEventuallyPred σ θ 0)) ∧
  (IsLogNormAbsEventuallyPred σ θ 0 → ∃ N u, Plane.IsModel (y ∘ σ) N 0 u ∧ ¬Plane.IsLinearRecurrenceEqPred132 u ∧ (u 0).PolynomialRingsNs74)

def IsContExistsPred8 : Prop := ∀ (n k d : ℕ) (X : Type) [TopologicalSpace X] (U : MatrixLinearNs626 X n)
  (y : X → Plane k (d + 2)) (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y → (∀ x, (y x).CoreArithmeticNs3170) →
    U.IsCoreArithmeticPropPred8 y ψ θ → ∃ A : TowerConstants X, A.MatrixLinearStruct6 U ψ ∧ A.IsCoreArithmeticIffPred86 U θ

end Arithmetic2.MilnorWood
