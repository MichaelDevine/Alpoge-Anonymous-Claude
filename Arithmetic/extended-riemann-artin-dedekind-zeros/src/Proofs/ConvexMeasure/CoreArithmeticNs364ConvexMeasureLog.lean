module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBoxCompactAbsLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneSqrtLe62

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs364

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem convex_measure_prop_of_log_card_lem_56 {w : CombinatoricsGraphNs232} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' CoreArithmeticNs3504 : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (CoreArithmeticNs3504 α)]
    (y : ConvexMeasureNs1988 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {S Λ e : ℝ} (h : TensorLiouvilleNs16 y S Λ e)
    (hS : Real.log (Fintype.card (ZmodStruct32 N ch q CoreArithmeticNs3504)) ≤ S) :
    TensorLiouvilleNs16 (IsZmodZmodPropPred46 N ch q q' CoreArithmeticNs3504 y ρ) S (Λ + 2 * ρ) e := by
  classical
  have hcomap : ∀ {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (ξ : ConvexMeasureNs1988 w Γ) (f : Γ' → Γ)
      (hf : ∀ X : towerBound → Γ', MatrixLinearNs1134 X → MatrixLinearNs1134 fun o => f (X o)) {Λ' e' : ℝ},
      TensorLiouvilleNs16 ξ S Λ' e' → TensorLiouvilleNs16 (ξ.tensorLiouvilleDef_10 f hf) S Λ' e' := by
    intro Γ Γ' _ _ ξ f hf Λ' e' hξ X X' hX hX' τ h0 h1 hτ
    refine hξ _ _ (hf X hX) (hf X' hX') τ h0 h1 (le_trans ?_ hτ)
    unfold card_abs_prod_le_lem
    refine MeasureTheory.measureReal_mono ?_
    intro o ho heq
    exact ho (congrArg f heq)
  let F : (∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) × ZmodStruct32 N ch q CoreArithmeticNs3504 → ∀ k : σ × Fin N, ZMod (q k.1) :=
    fun p => IsZmodMemPred N ch q q' CoreArithmeticNs3504 (p.2, IsInjZmodZmodEqPred N ch q q' p.1)
  have hF : ∀ V : towerBound → (∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k)) × ZmodStruct32 N ch q CoreArithmeticNs3504, MatrixLinearNs1134 V →
      MatrixLinearNs1134 fun o => F (V o) := by
    intro V hV
    have hV' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => (V o).1) (fun o => (V o).2)) := hV
    obtain ⟨h1, h2, h3⟩ := convex_measure_iff_lem_102.mp hV'
    have hK := convex_measure_eq_of_zmod_lem_314 N ch q q' _ h1
    have hI : Indep (fun o => (V o).2) (fun o => IsInjZmodZmodEqPred N ch q q' (V o).1) :=
      Indep.symm (Indep.mono (Y := fun o => IsInjZmodZmodEqPred N ch q q' (V o).1) (Y' := fun o => (V o).2) h3
        (fun _ _ e => congrArg (IsInjZmodZmodEqPred N ch q q') e) (fun _ _ e => e))
    have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => (V o).2) (fun o => IsInjZmodZmodEqPred N ch q q' (V o).1)) :=
      convex_measure_iff_lem_102.mpr ⟨h2, hK, hI⟩
    exact convex_measure_eq_lem_4982 N ch q q' CoreArithmeticNs3504 _ hP
  have hG : TensorLiouvilleNs16 (PolynomialRingsNs52.push (PolynomialRingsNs52.convex_measure_prop_lem_130 ρ Prod.snd (y.tensorLiouvilleDef_10 F hF))) S (Λ + 2 * ρ) e :=
    PolynomialRingsNs52.convex_measure_eq_lem_7058 (PolynomialRingsNs52.convex_measure_prop_of_log_card_lem_44 ρ Prod.snd hS (hcomap y F hF h))
  have key : ∀ Z : towerBound → ∀ k : σ × Fin N, ZMod (IsCompactAbsLePred N ch q q' k), MatrixLinearNs1134 Z →
      (IsZmodZmodPropPred46 N ch q q' CoreArithmeticNs3504 y ρ).Y Z = (PolynomialRingsNs52.push (PolynomialRingsNs52.convex_measure_prop_lem_130 ρ Prod.snd (y.tensorLiouvilleDef_10 F hF))).Y Z := by
    intro Z IsConvexMeasureExistsPred82
    obtain ⟨U, hU, h_card_le_hyp_42⟩ := sum_eq_zero_of_submodule_card_lem (ZmodStruct32 N ch q CoreArithmeticNs3504) IsConvexMeasureExistsPred82.1
    have hZU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z U) := convex_measure_iff_lem_102.mpr ⟨IsConvexMeasureExistsPred82, hU, h_card_le_hyp_42.symm⟩
    have h_step_hyp_42118 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U Z) := convex_measure_iff_lem_102.mpr ⟨hU, IsConvexMeasureExistsPred82, h_card_le_hyp_42⟩
    rw [convex_measure_eq_of_zmod_lem_324 N ch q q' CoreArithmeticNs3504 y ρ U Z h_step_hyp_42118, PolynomialRingsNs52.matrix_linear_eq_lem_12342 _ Z U hZU]
    rfl
  intro X X' hX hX' τ h0 h1 hτ
  rw [key X hX, key X' hX']
  exact hG X X' hX hX' τ h0 h1 hτ

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs364
