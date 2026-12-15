module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Sum86
public import Proofs.ArtinGalois.CombinatoricsGraphNs618TensorLiouvilleEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart91
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart97
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois706

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

abbrev CoreArithmeticNs706 (x y : ν) : Type := {γ : ν // γ ≠ x ∧ γ ≠ y}

def IsCoreArithmeticExistsPred320 (x y : ν) (hxy : x ≠ y) : Option (CoreArithmeticNs706 x y ⊕ Unit) ≃ ν where
  toFun := fun i => i.elim x (Sum.elim Subtype.val fun _ => y)
  invFun := fun γ => if h : γ = x then none else if h' : γ = y then some (.inr ()) else some (.inl ⟨γ, h, h'⟩)
  left_inv := by
    rintro (_ | (⟨γ, h, h'⟩ | ⟨⟩))
    · simp
    · simp [h, h']
    · simp [hxy.symm]
  right_inv := by
    intro γ
    by_cases h : γ = x
    · simp [h]
    · by_cases h' : γ = y
      · subst h'; simp [hxy.symm]
      · simp [h, h']

abbrev coreArithmeticDef_1582 (AlgebraicNumbers : ν → ℕ) (x y : ν) : CoreArithmeticNs706 x y ⊕ Unit → ℕ := Sum.elim (fun γ => AlgebraicNumbers γ.1) fun _ => AlgebraicNumbers y

instance h_step_hyp_26608 (AlgebraicNumbers : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (x y : ν) : ∀ i, NeZero (coreArithmeticDef_1582 AlgebraicNumbers x y i)
  | .inl γ => inferInstanceAs (NeZero (AlgebraicNumbers γ.1))
  | .inr _ => inferInstanceAs (NeZero (AlgebraicNumbers y))

abbrev ArtinGaloisStruct256 (w : CombinatoricsGraphNs232 L) (AlgebraicNumbers : ν → ℕ) (x y : ν) : Type := ∀ γ : CoreArithmeticNs706 x y, convexMeasureDef_696 w.D (AlgebraicNumbers γ.1)

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]

def IsArtinGaloisPropPred126 {c : ℕ} (x y : ν) (hxy : x ≠ y) (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (τ : L ≃ₐ[ℚ] L) (MatrixLinearNs298 : ℝ)
    (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c (CoreArithmeticNs706 x y) Unit (ArtinGaloisStruct256 w AlgebraicNumbers x y) (convexMeasureDef_696 w.D (AlgebraicNumbers y)) (AlgebraicNumbers x) (coreArithmeticDef_1582 AlgebraicNumbers x y)) :
    Prop :=
  MatrixLinearNs2022.τ = τ ∧ MatrixLinearNs2022.MatrixLinearNs298 = MatrixLinearNs298 ∧ MatrixLinearNs2022.X = X x ∧ (MatrixLinearNs2022.T₀ = fun o (γ : CoreArithmeticNs706 x y) => X γ.1 o) ∧ MatrixLinearNs2022.T₁ = X y ∧
    MatrixLinearNs2022.U (.inr ()) = X y ∧ (∀ γ, MatrixLinearNs2022.U (.inl γ) = X γ.1) ∧ ∀ i, MatrixLinearNs2022.a i = a (IsCoreArithmeticExistsPred320 x y hxy i.1, i.2)

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150
