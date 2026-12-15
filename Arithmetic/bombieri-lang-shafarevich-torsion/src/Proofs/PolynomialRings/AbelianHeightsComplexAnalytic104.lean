module
public import Proofs.WittSubspace.AbelianHeightsWittSubspace512
import Proofs.CombinatoricsGraph.AbelianHeightsAnalyticMvpolyPoly760
import Proofs.MatrixLinear.AbelianHeightsMatrixLinearAbsPart5
import Proofs.ComplexAnalytic.AbelianHeightsAnalyticEqMvpoly
import Proofs.ConvexMeasure.AbelianHeightsAbsEqZero

namespace Arithmetic2.AbelianHeights

open MvPolynomial MeasureTheory Filter CombinatoricsGraphAnalyticNs4

private theorem complex_analytic_prop_lem_104 {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
    {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F} (hτ : Siegel τ)
    (hρ : IsMvpolyPolyPropPred40 L i τ M F ρ) : MatrixLinearNs708 i τ ρ where
  cone := hρ
  differentiable c := differentiableOn_univ.mp (matrix_linear_eq_lem_6734 g M τ hτ c).differentiableOn
  prop_fld_1718 Q hQ :=
    complex_analytic_eq_lem_360 matrix_linear_eq_lem_6734 convex_measure_eq_lem_4448 g M τ hτ L i Q hQ

section

variable {g M : ℕ} {hM : 0 < M} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L]
  {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (CoreArithmeticNs3768 g M) L →ₐ[L] F}

private theorem polynomial_rings_eventually_lem_52 (hS : MatrixLinearNs708 i τ ρ) (c : CoreArithmeticNs3768 g M) :
    ∀ᶠ z in combinatoricsGraphDef_524 g, matrixDef_862 i τ (IsDiffMatrixMatrixEventuallyPred hM ρ c) z =
      matrixDef_362 M τ z c / matrixDef_362 M τ z (IsMatrixLinearLtPred38 hM) := by
  by_cases h0 : ρ (X (IsMatrixLinearLtPred38 hM)) = 0
  · have h_step_hyp_48100 : ρ (1 : MvPolynomial (CoreArithmeticNs3768 g M) L) ≠ 0 := by simp
    have hr : ((IsDiffMatrixMatrixEventuallyPred hM ρ c : mvpolyPolyDef_804 hM ρ) : F) = ρ            0 / ρ 1 := by
      change ρ (X c) / ρ (X (IsMatrixLinearLtPred38 hM)) = _
      rw [h0, div_zero, map_zero, zero_div]
    filter_upwards [combinatorics_graph_eventually_of_mvpoly_poly_lem hS h_step_hyp_48100 hr] with z hz
    have hθ : matrixDef_362 M τ z (IsMatrixLinearLtPred38 hM) = 0 := by
      simpa [mvpolyPolyDef_760, mvpolyPolyDef_88] using combinatorics_graph_eq_zero_of_mvpoly_poly_lem_6 hS.cone               h0 z
    change mvpolyPolyDef_244 i τ ρ _ z = _
    rw [hz.2, hθ]
    simp [mvpolyPolyDef_760, mvpolyPolyDef_88]
  · have hr : ((IsDiffMatrixMatrixEventuallyPred hM ρ c : mvpolyPolyDef_804 hM ρ) : F) =
        ρ (X c) / ρ (X (IsMatrixLinearLtPred38 hM)) := rfl
    filter_upwards [combinatorics_graph_eventually_of_mvpoly_poly_lem hS h0 hr] with z hz
    change mvpolyPolyDef_244 i τ ρ _ z = _
    rw [hz.2]
    simp [mvpolyPolyDef_760, mvpolyPolyDef_88]

private theorem polynomial_rings_eventually_of_mvpoly_poly_lem_20 (hS : MatrixLinearNs708 i τ ρ) {ι : Type}
    (k : ι → mvpolyPolyDef_804 hM ρ) (P : MvPolynomial ι L) :
    ∀ᶠ z in combinatoricsGraphDef_524 g,
      matrixDef_862 i τ (aeval k P) z = eval₂ i (fun j => matrixDef_862 i τ (k j) z) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [combinatorics_graph_eventually_lem_32 (hM := hM) hS a] with z hz
    rw [aeval_C, hz, eval₂_C]
  | add p q hp hq =>
    filter_upwards [hp, hq, combinatorics_graph_eventually_lem_2 hS (aeval k p) (aeval k q)] with z h1 h2 h3
    rw [map_add, h3, h1, h2, eval₂_add]
  | mul_X p j hp =>
    filter_upwards [hp, combinatorics_graph_eventually_lem_18 hS (aeval k p) (k j)] with z h1 h2
    rw [map_mul, aeval_X, h2, h1, eval₂_mul, eval₂_X]

end

public theorem polynomial_rings_eq_lem_3636 : IsMvpolyPolyMatrixLtPred4 := by
  intro g M hM L _ _ i τ F _ _ ρ hτ hρ
  have hS := complex_analytic_prop_lem_104 hτ hρ
  exact ⟨fun c => combinatorics_graph_prop_lem_462 (polynomial_rings_eventually_lem_52 hS c),
    fun ι _ P k => combinatorics_graph_prop_lem_462 (polynomial_rings_eventually_of_mvpoly_poly_lem_20 hS k P)⟩

end Arithmetic2.AbelianHeights
