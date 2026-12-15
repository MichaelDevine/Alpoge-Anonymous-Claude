import Proofs.CoreArithmetic.MixedShimuraSchemesCurvesNs872

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open Matrix PureShimura CoreArithmeticNs3622
section
variable {n : ℕ} (D : SchemesCurvesNs262 n) (μ₀ a : IsPolynomialRingsEqPred490 n ℂ) (G : Submodule ℚ (Fin n ⊕ Fin n → ℚ))
def coreArithmeticDef_830 : Prop := (∀ x ∈ G, ∀ y ∈ G, Sum.elim (ad D.L ℚ (x ∘ .inl) *ᵥ y ∘ .inl) (ad D.L ℚ (x ∘ .inr) *ᵥ y ∘ .inr) ∈ G) ∧
  ∀ s ∈ D.u, Sum.elim s (fun _ => 0) ∈ G ∧ Sum.elim (fun _ => 0) s ∈ G
def convex_measure_eq_lem_120 : Set (IsPolynomialRingsEqPred490 n ℂ) := {μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | Sum.elim a μ ∈ OptimalSubvarieties.submoduleDef_192 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))}
end
def IsSaturated {g r : ℕ} (𝔲 : OptimalSubvarieties.Sub r) (𝔥 : MatrixLinearNs2372.Lie ((g + g) + (r + r))) : Prop := ∀ T T', OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (OptimalSubvarieties.zmodDef_96 T T') →
  ∀ Z ∈ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) T, ∀ Z' ∈ OptimalSubvarieties.submoduleAbsDef (OptimalSubvarieties.subsetEqualIndicator g 𝔲) T', OptimalSubvarieties.ConvexMeasureNs1540 𝔥 (OptimalSubvarieties.zmodDef_96 Z Z')
def IsMatrixLinearIffPred20 : Prop := ArtinGaloisStruct382 fun _ r B => ∀ 𝔲 (E₂ : PolynomialRingsNs280) e₂ 𝔥 (G : MatrixLinearNs1520 E₂.n) γ, ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 3, MatrixLinearNs806.MatrixLinearStruct24 (E := E₂) e₂ → OptimalSubvarieties.MatrixLinearNs1276 γ → IsSaturated 𝔲 𝔥 →
  ∃ h_step_hyp_41076 G', IsSaturated 𝔲 h_step_hyp_41076 ∧ ∀ a, ∀ z ∈ B.X r, CoreArithmeticNs6 B B e₂ 𝔥 G a z ↔ CoreArithmeticNs6 B B e₂ h_step_hyp_41076 G' a (matrix_linear_eq_lem_120 γ δ z)
def IsAbsExistsPred20 : Prop := IsPolynomialRingsEqPred1054 fun _ D μ₀ _ _ B 𝔲 e => ∀ a ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ (E₂ : PolynomialRingsNs280) e₂, MatrixLinearNs806.MatrixLinearStruct24 (E := E₂) e₂ →
  (∀ G, coreArithmeticDef_830 D G → (convex_measure_eq_lem_120 D μ₀ a G).Nonempty → ∃ 𝔥 G₂, IsSaturated 𝔲 𝔥 ∧ {z | CoreArithmeticNs6 B B e₂ 𝔥 G₂ (e.σ a) z} = e.σ '' convex_measure_eq_lem_120 D μ₀ a G) ∧
  ∀ 𝔥 G₂, IsSaturated 𝔲 𝔥 → ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, CoreArithmeticNs6 B B e₂ 𝔥 G₂ (e.σ a) (e.σ μ) →
    ∃ G, coreArithmeticDef_830 D G ∧ convex_measure_eq_lem_120 D μ₀ a G = {μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | CoreArithmeticNs6 B B e₂ 𝔥 G₂ (e.σ a) (e.σ μ')}
def IsMatrixLinearExistsPred498 : Prop := IsComplexAnalyticExistsPred34 → IsFinrankIffPred4 → IsMvpolyPolyMatrixExistsPred34 → IsComplexAnalyticExistsPred32 → MatrixLinearNs1186 → IsArtinGaloisExistsPred448 → IsComplexAnalyticIffPred12 → IsMatrixLinearExistsPred648 → IsMatrixExistsPred140 → IsWittSubspaceEqPred1246 → IsMatrixLinearIffPred20 → IsAbsExistsPred20 → IsCoreArithmeticEqPred1386 → IsCoreArithmeticMemPred → IsArtinGaloisIffPred40 → IsMatrixLinearEqPred1630 →
  (∃ S, IsCoreArithmeticMemPred8 S) → IsFinrankMemPred2
end MixedShimura
