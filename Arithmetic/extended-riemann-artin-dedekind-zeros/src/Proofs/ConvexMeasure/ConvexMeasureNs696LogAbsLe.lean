module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs696

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem log_abs_le_of_inj_lem_8 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, IsMatrixLinearNePred4 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : towerBound → MatrixLinearNs2330 𝓔 N) (D : towerBound → (MatrixLinearNs1586 κ m → ZMod N₁)) (B' : towerBound → MatrixLinearNs796 (κ := κ) Q),
      MatrixLinearNs1134 (fun o => (X₀ o, D o, B' o)) →
      ((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y fun o => zmodDef_64 (X₀ o) (D o)).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs14 ((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y fun o => zmodDef_64 (X₀ o) (D o)) ∧ ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 X₀ D) ((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y fun o => zmodDef_64 (X₀ o) (D o)) ∧
      ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y
            (fun o => IsZmodZmodEqPred20 (Q := fun α : MatrixLinearNs1586 κ m => Q α.2) (q := fun _ => N₁) (convexMeasureDef_326 1 (B' o) (X₀ o)) (D o))).integrable_integral_eq_of_tendsto_lem = 0 ∧
      ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (fun o => convexMeasureDef_326 1 (B' o) (X₀ o)) D) ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y
            (fun o => IsZmodZmodEqPred20 (Q := fun α : MatrixLinearNs1586 κ m => Q α.2) (q := fun _ => N₁) (convexMeasureDef_326 1 (B' o) (X₀ o)) (D o))) := by
  refine ⟨0, 0, ?_⟩
  intro w sc g _ ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 _ 𝓔 _ IsMatrixLinearNePred4 _ _ Q _ _ _ J N₁ _ _ _ X₀ D B' hU
  have hU' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' (mvpoly_poly_eq_lem_28 X₀ D)) := by
    let e : MatrixLinearNs2330 𝓔 N × ((MatrixLinearNs1586 κ m → ZMod N₁) × MatrixLinearNs796 (κ := κ) Q) ≃ MatrixLinearNs796 (κ := κ) Q × (MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod N₁)) :=
      { toFun := fun p => (p.2.2, p.1, p.2.1), invFun := fun p => (p.2.1, p.2.2, p.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact PolynomialRingsNs52.convex_measure_eq_lem_5558 (matrix_linear_eq_of_bij_lem e.bijective) _ hU
  obtain ⟨-, hXD, -⟩ := (convex_measure_iff_lem_102).1 hU'
  have hf : Function.Bijective (fun p : MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod N₁) => (zmodDef_64 p.1 p.2, p.2)) := by
    constructor
    · rintro ⟨x, d⟩ ⟨x', d'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      have h2 : x.2 = x'.2 := by
        funext α
        have h3 := congrFun (congrArg Prod.snd h1) α
        simp only [zmodDef_64, IsZmodZmodEqPred20] at h3
        exact add_right_cancel h3
      have h_deriv_hyp_28 : (zmodDef_64 x d).1 = (zmodDef_64 x' d).1 := congrArg Prod.fst h1
      have h0 : x.1 = x'.1 := h_deriv_hyp_28
      exact Prod.ext (Prod.ext h0 h2) rfl
    · rintro ⟨z, d⟩
      refine ⟨((z.1, fun α => z.2 α - (((d α).val : ℕ) : ZMod N)), d), ?_⟩
      refine Prod.ext (Prod.ext rfl (funext fun α => ?_)) rfl
      simp only [zmodDef_64, IsZmodZmodEqPred20]
      exact sub_add_cancel _ _
  have h_det_hyp_82 : MatrixLinearNs1134 (fun o => zmodDef_64 (X₀ o) (D o)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := (fun o => zmodDef_64 (X₀ o) (D o))) (E' := D)
      (MatrixLinearNs1134.comp hXD (matrix_linear_eq_of_bij_lem hf))
  let B'' : towerBound → MatrixLinearNs796 (κ := κ) Q := fun o => convexMeasureDef_326 1 (B' o) (X₀ o)
  have hV : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B'' (mvpoly_poly_eq_lem_28 X₀ D)) := by
    have h := MatrixLinearNs1134.matrix_linear_eq_lem_2346 hU' (fun p : MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod N₁) =>
      (fun α => (((1 : ℤ) * convexMeasureDef_790 𝓔 N p.1 α : ℤ) : ZMod (Q α.2)) : MatrixLinearNs796 (κ := κ) Q))
    exact h
  obtain ⟨h_step_hyp_21408, h_step_hyp_45816, h_step_hyp_8856⟩ := (convex_measure_iff_lem_102).1 hV
  obtain ⟨-, h_step_hyp_36800, -⟩ := (convex_measure_iff_lem_102).1 h_step_hyp_45816
  have h_step_hyp_36744 : Indep B'' D := h_step_hyp_8856.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h; exact h.2)
  have h_step_hyp_33488 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B'' D) := (convex_measure_iff_lem_102).2 ⟨h_step_hyp_21408, h_step_hyp_36800, h_step_hyp_36744⟩
  let F : ∀ α : MatrixLinearNs1586 κ m, ConvexMeasureNs1988 w (ZMod (Q α.2)) := fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988
  let matrixLinearDef_644 : towerBound → MatrixLinearNs796 (κ := κ) Q := fun o => IsZmodZmodEqPred20 (Q := fun α : MatrixLinearNs1586 κ m => Q α.2) (q := fun _ => N₁) (B'' o) (D o)
  have h_step_hyp_49954 : MatrixLinearNs1134 matrixLinearDef_644 := by
    have h := MatrixLinearNs1134.matrix_linear_eq_lem_2346 h_step_hyp_33488 (fun d : MatrixLinearNs1586 κ m → ZMod N₁ =>
      (fun α => (((d α).val : ℕ) : ZMod (Q α.2)) : MatrixLinearNs796 (κ := κ) Q))
    exact ((convex_measure_iff_lem_102).1 h).1
  refine ⟨(IsPolynomialRingsLtPred96 (N := N) 𝓔 F).mean _ h_det_hyp_82, convex_measure_eq_lem_3976 ((IsPolynomialRingsLtPred96 (N := N) 𝓔 F).mean _ h_det_hyp_82),
    ConvexMeasureConeNs2.mono ((IsPolynomialRingsLtPred96 (N := N) 𝓔 F).fix _ h_det_hyp_82) ?_, (ConvexMeasureNs1988.coreArithmeticDef_34 F).mean matrixLinearDef_644 h_step_hyp_49954, ConvexMeasureConeNs2.mono ((ConvexMeasureNs1988.coreArithmeticDef_34 F).fix matrixLinearDef_644 h_step_hyp_49954) ?_⟩
  · intro ω ω' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    show zmodDef_64 (X₀ ω) (D ω) = zmodDef_64 (X₀ ω') (D ω')
    rw [h.1, h.2]
  · intro ω ω' h
    have h_eq_hyp_8490 : (mvpoly_poly_eq_lem_28 B'' D ω).1 = (mvpoly_poly_eq_lem_28 B'' D ω').1 := congrArg Prod.fst h
    have h2' : (mvpoly_poly_eq_lem_28 B'' D ω).2 = (mvpoly_poly_eq_lem_28 B'' D ω').2 := congrArg Prod.snd h
    have h1 : B'' ω = B'' ω' := h_eq_hyp_8490
    have h2 : D ω = D ω' := h2'
    show IsZmodZmodEqPred20 (Q := fun α : MatrixLinearNs1586 κ m => Q α.2) (q := fun _ => N₁) (B'' ω) (D ω) =
      IsZmodZmodEqPred20 (Q := fun α : MatrixLinearNs1586 κ m => Q α.2) (q := fun _ => N₁) (B'' ω') (D ω')
    rw [h1, h2]

end ArtinDedekindLSeries.Filter.ConvexMeasureNs696
