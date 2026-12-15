module
public import Proofs.SchemesCurves.AbelianHeightsMatrixDetStruct26

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open CategoryTheory AlgebraicGeometry

def IsDiffOnDiffExistsPred2 : Prop :=
  ∀ (n : ℕ) (S : Set (Fin n → ℂ)) (k : (Fin n → ℂ) → ℂ), IsOpen S → Dense S →
    DifferentiableOn ℂ k S →
    (∀ z, ∃ r : ℝ, 0 < r ∧ ∃ a b : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ a (Metric.ball z r) ∧
      DifferentiableOn ℂ b (Metric.ball z r) ∧ (∃ w ∈ Metric.ball z r, b w ≠ 0) ∧
      ∀ w ∈ Metric.ball z r ∩ S, b w * k w = a w) →
    ∃ G H : (Fin n → ℂ) → ℂ, Differentiable ℂ G ∧ Differentiable ℂ H ∧ (∃ z, H z ≠ 0) ∧
      ∀ z ∈ S, H z * k z = G z

def MatrixDetStruct30 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points_2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety.SchemesCurvesStruct122 t u →
    N.det ≠ 0 →
    ∀ f : A.SchemesCurvesStruct8, ∃ (W : A.toOver.left.Opens) (_ : Nonempty W) (s : Γ(A.toOver.left, W)),
      (A.toOver.left.germToFunctionField W).hom s = f ∧
      ∀ z, ∃ r : ℝ, 0 < r ∧ ∃ a b : (Fin A.dim → ℂ) → ℂ, DifferentiableOn ℂ a (Metric.ball z r) ∧
        DifferentiableOn ℂ b (Metric.ball z r) ∧ (∃ w ∈ Metric.ball z r, b w ≠ 0) ∧
        ∀ w ∈ Metric.ball z r, ⊤ ≤ (Additive.toMul (A.matrixDef_676 u N M w)).left ⁻¹ᵁ W →
          b w * AbelianVariety.sectionValue (Additive.toMul (A.matrixDef_676 u N M w)).left W s = a w

def IsSchemesCurvesEqPred60 : Prop := MatrixDetStruct26 → MatrixDetStruct30

def IsSchemesCurvesEqPred8 : Prop :=
  MatrixDetStruct26 → MatrixDetStruct30 → IsDiffOnDiffExistsPred2 →
    MatrixDetStruct38

end Arithmetic2.AbelianHeights
