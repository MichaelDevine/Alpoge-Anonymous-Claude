module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureLePart3
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmetic3990
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem convex_measure_eq_of_prime_lem_10 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Pl h_step_hyp_49496 σ : Type} [Fintype Pl] [Fintype h_step_hyp_49496] [Fintype σ] [DecidableEq σ]
    (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {N : σ → ℕ} [∀ α, NeZero (N α)] (P : Nat.Primes) (v : ℤ) (Z : towerBound → Box N)
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred16 e Z)) ⊞₂ w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (IsZmodEqPred40 e v Z)) =
      w.A.primeDef_126 P (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) := by
  classical
  have h_eq_hyp_2426 : ∀ (π : Pl) (i : Fin 2), i ≠ 0 → ¬ e.IsSchemesCurvesEqPred360 (e (Sum.inl (π, i))) := by
    rintro π i hi ⟨π', h⟩
    have h' := e.injective h
    simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
    exact hi h'.2.symm
  have h_step_hyp_30832 : ∀ j : h_step_hyp_49496, ¬ e.IsSchemesCurvesEqPred360 (e (Sum.inr j)) := by
    rintro j ⟨π', h⟩
    exact Sum.inl_ne_inr (e.injective h)
  have h_step_hyp_30948 : ∀ x : Pl ⊕ h_step_hyp_49496, ¬ e.IsSchemesCurvesEqPred360 (IsZmodEqPred30 e x) := by
    rintro (π | j)
    · exact h_eq_hyp_2426 π 1 (by decide)
    · exact h_step_hyp_30832 j
  have hY : MatrixLinearNs1134 ((e.wittSubspaceDef_454 v) ∘ Z) := PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134.comp IsConvexMeasureExistsPred82 (e.core_arithmetic_prop_lem_1088 v)
  have hT := ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := fun α o => (e.wittSubspaceDef_454 v) (Z o) α)).1 hY).2
  have val_fld_2864 := AnalyticZeroFree.core_arithmetic_eq_lem_16958 hT
    (A := fun α o => if e.IsSchemesCurvesEqPred360 α then (0 : ZMod (N α)) else (e.wittSubspaceDef_454 v) (Z o) α)
    (B := fun α o => if e.IsSchemesCurvesEqPred360 α then (e.wittSubspaceDef_454 v) (Z o) α else (0 : ZMod (N α)))
    (fun α o o' h => by simp only [h])
    (fun α o o' h => by simp only [h])
    (fun α => by
      by_cases hα : e.IsSchemesCurvesEqPred360 α
      · simp only [hα, if_true]
        exact AnalyticZeroFree.convex_measure_eq_lem_6748 0 (hT.1 α)
      · simp only [hα, if_false]
        exact (AnalyticZeroFree.convex_measure_eq_lem_6748 0 (hT.1 α)).symm)
  have h_step_hyp_26658 : PlacedTensorLiouville.MatrixLinearNs370.Indep (IsZmodEqPred16 e Z) (IsZmodEqPred40 e v Z) := by
    refine val_fld_2864.mono ?_ ?_
    · intro o o' h
      funext x
      have hx := congrFun h (IsZmodEqPred30 e x)
      simp only [h_step_hyp_30948 x, if_false] at hx
      show Z o (IsZmodEqPred30 e x) = Z o' (IsZmodEqPred30 e x)
      rw [← e.core_arithmetic_eq_lem_1172 v (Z o) _ (h_step_hyp_30948 x), ← e.core_arithmetic_eq_lem_1172 v (Z o') _ (h_step_hyp_30948 x)]
      exact hx
    · intro o o' h
      funext π
      have hx := congrFun h (e.up π)
      simp only [show e.IsSchemesCurvesEqPred360 (e.up π) from ⟨π, rfl⟩, if_true] at hx
      exact hx
  have h_step_hyp_18170 : PlacedTensorLiouville.MatrixLinearNs370.IsConvexMeasureEqPred184 (PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsZmodEqPred16 e Z) (IsZmodEqPred40 e v Z)) Z := by
    intro o o' h
    exact Prod.ext (show IsZmodEqPred16 e Z o = IsZmodEqPred16 e Z o' by unfold IsZmodEqPred16; rw [h])
      (show IsZmodEqPred40 e v Z o = IsZmodEqPred40 e v Z o' by unfold IsZmodEqPred40; rw [h])
  have h_step_hyp_12354 : PlacedTensorLiouville.MatrixLinearNs370.IsConvexMeasureEqPred184 Z (PlacedTensorLiouville.MatrixLinearNs370.mvpoly_poly_eq_lem_28 (IsZmodEqPred16 e Z) (IsZmodEqPred40 e v Z)) := by
    intro o o' h
    have h1 : IsZmodEqPred16 e Z o = IsZmodEqPred16 e Z o' := congrArg Prod.fst h
    have h2 : IsZmodEqPred40 e v Z o = IsZmodEqPred40 e v Z o' := congrArg Prod.snd h
    apply (e.wittSubspaceDef_454 v).injective
    funext α
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · by_cases hi : i = 0
      · subst hi
        exact congrFun h2 π
      · rw [e.core_arithmetic_eq_lem_1172 v (Z o) _ (h_eq_hyp_2426 π i hi), e.core_arithmetic_eq_lem_1172 v (Z o') _ (h_eq_hyp_2426 π i hi)]
        have hi1 : i = 1 := by fin_cases i <;> simp_all
        subst hi1
        exact congrFun h1 (Sum.inl π)
    · rw [e.core_arithmetic_eq_lem_1172 v (Z o) _ (h_step_hyp_30832 j), e.core_arithmetic_eq_lem_1172 v (Z o') _ (h_step_hyp_30832 j)]
      exact congrFun h1 (Sum.inr j)
  rw [PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_3152 P h_step_hyp_26658.1, PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_3152 P h_step_hyp_26658.2.1, PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_3152 P IsConvexMeasureExistsPred82.1,
    ← (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_zero_lem_1022 (W := w.A.res P) h_step_hyp_26658).1]
  exact PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_5488 h_step_hyp_18170 h_step_hyp_12354

end ArtinDedekindLSeries.PolynomialRingsNs34
