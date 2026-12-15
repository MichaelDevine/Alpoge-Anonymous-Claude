module

public import Proofs.CoreArithmetic.CoreArithmeticNs162CoreArithmetic154
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs364

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs162

private theorem core_arithmetic_eq_lem_20096 {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {A : towerBound → Γ}
    {X : towerBound → Δ'} (f : Δ' → Δ) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X)) (hf : MatrixLinearNs1134 fun o => f (X o)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A fun o => f (X o)) := by
  rw [convex_measure_iff_lem_102] at h ⊢
  exact ⟨h.1, hf, h.2.2.mono (fun _ _ e => e) (fun _ _ e => by rw [e])⟩

private theorem core_arithmetic_prop_lem_1548 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {A : towerBound → Γ} {B : towerBound → Δ}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B A) := by
  rw [convex_measure_iff_lem_102] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2.symm⟩

private theorem core_arithmetic_eq_lem_608 {w : CombinatoricsGraphNs232} {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ']
    {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ) (f : Δ' → Δ)
    (hf : ∀ X : towerBound → Δ', MatrixLinearNs1134 X → MatrixLinearNs1134 fun o => f (X o)) (y' : ConvexMeasureNs1988 w Δ')
    (hy : ∀ X : towerBound → Δ', MatrixLinearNs1134 X → y'.Y X = y.Y fun o => f (X o)) :
    Le (fun a d => act a (f d)) ξ y' δ := by
  refine ⟨fun d => h.1 (f d), fun A X h_log_hyp_334 => ?_⟩
  have hX : MatrixLinearNs1134 X := (convex_measure_iff_lem_102.mp h_log_hyp_334).2.1
  rw [hy X hX]
  exact h.2 A (fun o => f (X o)) (core_arithmetic_eq_lem_20096 f h_log_hyp_334 (hf X hX))

private theorem core_arithmetic_eq_lem_24626 {w : CombinatoricsGraphNs232} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : ConvexMeasureNs1988 w (Γ × Δ))
    (X : towerBound → Δ) :
    (ConvexMeasureNs1988.proj y).Y X = (push (PolynomialRingsNs52.tensorLiouvilleDef_10 (Equiv.prodComm Δ Γ) (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_4216 _) y)).Y X := by
  by_cases hU : ∃ U : towerBound → Γ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U)
  · rw [ConvexMeasureNs1988.convex_measure_eq_lem_4878 y hU.choose X (core_arithmetic_prop_lem_1548 hU.choose_spec)]
    show _ = IsConvexMeasureExistsPred14 _ X
    unfold IsConvexMeasureExistsPred14
    rw [dite_eq_left hU]
    rfl
  · show ConvexMeasureNs1988.IsConvexMeasureExistsPred106 y X = IsConvexMeasureExistsPred14 _ X
    unfold ConvexMeasureNs1988.IsConvexMeasureExistsPred106 IsConvexMeasureExistsPred14
    have hC : ¬∃ C : towerBound → Γ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 C X) := fun ⟨C, hC⟩ => hU ⟨C, core_arithmetic_prop_lem_1548 hC⟩
    rw [dite_eq_right hU, dite_eq_right hC]

theorem core_arithmetic_prop_of_zmod_lem_74 {w : CombinatoricsGraphNs232} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀]
    [DecidableEq σ₀] (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) (CoreArithmeticNs3504 : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)]
    [∀ i, NeZero (q' i)] [∀ α, NeZero (CoreArithmeticNs3504 α)] (y : ConvexMeasureNs1988 w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (ξ : ConvexMeasureNs1988 w (∀ k, ZMod (Q k))) (δ : ℝ) (h : Le IsZmodZmodPropPred14 ξ y δ) :
    Le IsZmodZmodPropPred14 ξ (IsZmodZmodPropPred46 N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') CoreArithmeticNs3504 y ρ) δ := by
  have hk : ∀ k : σ₁ × Fin N, ((Sum.inl k.1, k.2) : (σ₁ ⊕ σ₀) × Fin N).1 ∉ coreArithmeticDef_154 σ₁ σ₀ := by
    intro k; simp [coreArithmeticDef_154]
  have key : ∀ (C : ZmodStruct32 N (coreArithmeticDef_154 σ₁ σ₀) q CoreArithmeticNs3504) (K : ZmodStruct10 N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q'))
      (k : σ₁ × Fin N), IsZmodMemPred N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') CoreArithmeticNs3504 (C, K) (Sum.inl k.1, k.2) =
        K.2 ⟨(Sum.inl k.1, k.2), hk k⟩ := by
    intro C K k
    unfold IsZmodMemPred
    rw [dite_eq_right (hk k)]
  have h1 := core_arithmetic_eq_lem_608 h (IsZmodMemPred N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') CoreArithmeticNs3504)
    (convex_measure_eq_lem_4982 N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') CoreArithmeticNs3504)
    (y.tensorLiouvilleDef_10 (IsZmodMemPred N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') CoreArithmeticNs3504) (convex_measure_eq_lem_4982 N _ q _ CoreArithmeticNs3504)) (fun _ _ => rfl)
  have h2 := convex_measure_prop_lem_6 h1 ((ConvexMeasureNs1988.coreArithmeticDef_2316 (Γ := ZmodStruct32 N (coreArithmeticDef_154 σ₁ σ₀) q CoreArithmeticNs3504) ρ).tensorLiouvilleDef_10 Prod.fst
    (convex_measure_eq_lem_4686 N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') CoreArithmeticNs3504))
  have h3 := convex_measure_eq_lem_6596 h2 (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_4216
    (Equiv.prodComm (ZmodStruct10 N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q')) (ZmodStruct32 N (coreArithmeticDef_154 σ₁ σ₀) q CoreArithmeticNs3504)))
  have h4 := convex_measure_prop_lem_1648
    (h_step_hyp_41042 := fun (a : ∀ k, ZMod (Q k)) (K : ZmodStruct10 N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q')) (k : σ₁ × Fin N) =>
      a k + ((K.2 ⟨(Sum.inl k.1, k.2), hk k⟩).val : ZMod (Q k)))
    (fun a p => by
      funext k
      simp only [IsZmodZmodPropPred14, Equiv.prodComm_apply]
      rw [show p.swap = (p.2, p.1) from rfl, key]) h3
  have h5 := core_arithmetic_eq_lem_608 h4 (IsInjZmodZmodEqPred N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q'))
    (convex_measure_eq_of_zmod_lem_314 N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q')) (IsZmodZmodPropPred46 N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') CoreArithmeticNs3504 y ρ)
    (fun X _ => core_arithmetic_eq_lem_24626 _ _)
  convert h5 using 1
  funext a d k
  simp only [IsZmodZmodPropPred14, IsInjZmodZmodEqPred]
  congr 2
  rw [ZMod.val_natCast_of_lt]
  have hl := ZMod.val_lt (d (Sum.inl k.1, k.2))
  simpa [IsCompactAbsLePred, coreArithmeticDef_154] using hl

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs364
