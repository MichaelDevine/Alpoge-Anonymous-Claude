module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SchemesCurvesNs116

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NumberField
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3206
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

def matrix_linear_eq_lem_11738 (N : ℕ) {σ : Type} (AlgebraicNumbers : σ → ℕ) : Option σ → ℕ := fun α => α.elim N AlgebraicNumbers

instance h_step_hyp_14196 (N : ℕ) [NeZero N] {σ : Type} (AlgebraicNumbers : σ → ℕ) [∀ γ, NeZero (AlgebraicNumbers γ)] (α : Option σ) :
    NeZero (matrix_linear_eq_lem_11738 N AlgebraicNumbers α) := by
  cases α with
  | none => exact (inferInstance : NeZero N)
  | some γ => exact (inferInstance : NeZero (AlgebraicNumbers γ))

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ}
  {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734]
  {N : ℕ} [NeZero N] {AlgebraicNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] (MatrixLinearNs2022 : ArtinGaloisNs2146 w sc g c σ₀ σ₁ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers)

def zmodDef_102 (v : ℤ) : towerBound → convexMeasureDef_696 w.D N :=
  w.zmodDef_188 1 MatrixLinearNs2022.X fun o => (v : 𝓞 L) * w.artinGaloisDef_1058 1 (MatrixLinearNs2022.U (.inr MatrixLinearNs2022.j)) o

def IsMvpolyPolyEqPred104 (v : ℤ) : ∀ α : Option (σ₀ ⊕ σ₁), towerBound → convexMeasureDef_696 w.D (matrix_linear_eq_lem_11738 N AlgebraicNumbers α) := fun α =>
  Option.rec (motive := fun α => towerBound → convexMeasureDef_696 w.D (matrix_linear_eq_lem_11738 N AlgebraicNumbers α)) (zmodDef_102 MatrixLinearNs2022 v) (fun γ => MatrixLinearNs2022.U γ) α

def zmodZmodDef_12 {m : ℕ} (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod m) (s : ZMod m) :
    Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → towerBound → ZMod m := fun i o =>
  Option.elim i.1 (E i o + s * E (some (.inr MatrixLinearNs2022.j), i.2) o) fun _ => E i o

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs3206
