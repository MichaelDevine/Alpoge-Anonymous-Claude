module

public import Proofs.CoreArithmetic.CoreArithmeticNs162CoreArithmetic154
public import Proofs.CoreArithmetic.CoreArithmeticNs364ZmodEq706

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs364

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs162

variable {w : CombinatoricsGraphNs232} {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

theorem core_arithmetic_eq_of_zmod_lem_164 (N : ℕ) (q : σ₁ ⊕ σ₀ → ℕ) (q' : σ₀ → ℕ) [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]
    (F₀ : ∀ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ coreArithmeticDef_154 σ₁ σ₀}, ConvexMeasureNs1988 w (ZMod (IsCoreArithmeticEqPred1000 q q' k.1.1)))
    (F₁ : ∀ α, ConvexMeasureNs1988 w (ZMod (q α))) :
    MatrixLinearExpansionNs (push (tensorLiouvilleDef_10 (zmodAbsZmodDef N q q') (zmod_eq_lem_136 N q q')
        ((ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 F₀) (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ coreArithmeticDef_154 σ₁ σ₀} => F₁ k.1.1)).tensorLiouvilleDef_10
          (IsInjZmodZmodEqPred N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q')) (convex_measure_eq_of_zmod_lem_314 N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q')))))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)) 0 := by
  intro X hX
  obtain ⟨U, hU, hUX⟩ := sum_eq_zero_of_submodule_card_lem (∀ k : σ₀ × Fin N, ZMod (q' k.1)) hX.1
  have h_le_hyp_10292 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X U) := convex_measure_iff_lem_102.2 ⟨hX, hU, hUX.symm⟩
  rw [matrix_linear_eq_lem_12342 _ X U h_le_hyp_10292]
  set b : towerBound → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (ArtinDedekindLSeries.IsCompactAbsLePred N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') k) :=
    fun o => zmodAbsZmodDef N q q' (mvpoly_poly_eq_lem_28 X U o)
  have h_subset_hyp_30 : MatrixLinearNs1134 b := convex_measure_eq_lem_5558 (zmod_eq_lem_136 N q q') _ h_le_hyp_10292
  set Z₂ := fun o => (ArtinDedekindLSeries.IsInjZmodZmodEqPred N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') (b o)).1
  set Z₃ := fun o => (ArtinDedekindLSeries.IsInjZmodZmodEqPred N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') (b o)).2
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z₂ Z₃) := convex_measure_eq_of_zmod_lem_314 N (coreArithmeticDef_154 σ₁ σ₀) q (IsCoreArithmeticEqPred1000 q q') b h_subset_hyp_30
  obtain ⟨h_step_hyp_59756, h_step_hyp_59536, hI⟩ := convex_measure_iff_lem_102.1 IsConvexMeasureExistsPred82
  have h_eq_hyp_7540 : ∀ o (k : σ₁ × Fin N), Z₃ o (bijDef_4 N k) = X o k := by
    intro o k
    exact zmod_eq_lem_706 (core_arithmetic_eq_lem_12748 N q q' k.1 k.2) (X o k)
  have h_eq_hyp_9734 : IsConvexMeasureEqPred184 X Z₃ := by
    intro ω ω' h
    funext k
    rw [← h_eq_hyp_7540 ω k, ← h_eq_hyp_7540 ω' k, h]
  have hY : ((ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 F₀) (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ coreArithmeticDef_154 σ₁ σ₀} =>
      F₁ k.1.1))).Y (mvpoly_poly_eq_lem_28 Z₂ Z₃) = (ConvexMeasureNs1988.coreArithmeticDef_34 F₀).Y Z₂ ⊞₂
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ coreArithmeticDef_154 σ₁ σ₀} => F₁ k.1.1).Y Z₃ := rfl
  change dist (absDef_484 X ((ConvexMeasureNs1988.box (ConvexMeasureNs1988.coreArithmeticDef_34 F₀) (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ coreArithmeticDef_154 σ₁ σ₀} =>
      F₁ k.1.1)).Y (mvpoly_poly_eq_lem_28 Z₂ Z₃))) _ ≤ 0
  rw [hY, convex_measure_eq_lem_982 hI h_eq_hyp_9734 (convex_measure_mem_lem_406 w.A.prod ((ConvexMeasureNs1988.coreArithmeticDef_34 F₀).mean Z₂ h_step_hyp_59756))
    ((ConvexMeasureNs1988.coreArithmeticDef_34 F₀).fix Z₂ h_step_hyp_59756) ((ConvexMeasureNs1988.coreArithmeticDef_34 _).fix Z₃ h_step_hyp_59536)]
  obtain ⟨h_step_hyp_46074, hindep⟩ := convex_measure_iff_lem_316.1 h_step_hyp_59536
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 hindep (x := fun k => (F₁ k.1.1).Y fun o => Z₃ o k)
    fun k => ⟨convex_measure_mem_lem_406 w.A.prod ((F₁ k.1.1).mean _ (h_step_hyp_46074 k)), (F₁ k.1.1).fix _ (h_step_hyp_46074 k)⟩
  have core_arithmetic_eq_of_has_deriv_lem_2 : (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∉ coreArithmeticDef_154 σ₁ σ₀} => F₁ k.1.1).Y Z₃ =
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X := by
    change core_arithmetic_prop_lem_1546 Finset.univ _ = core_arithmetic_prop_lem_1546 Finset.univ _
    rw [← Finset.map_univ_equiv (bijDef_4 (σ₀ := σ₀) N),
      CombinatoricsGraphVarNs.core_arithmetic_eq_lem_5520 h_step_hyp_13302 (bijDef_4 N).toEmbedding fun k _ => hmem _]
    refine convex_measure_eq_lem_5068 fun k _ => ?_
    change (F₁ (Sum.inl k.1)).Y (fun o => Z₃ o (bijDef_4 N k)) = _
    simp only [h_eq_hyp_7540]
  have hfix : absDef_484 X ((ConvexMeasureNs1988.coreArithmeticDef_34 fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X) =
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun k : σ₁ × Fin N => F₁ (Sum.inl k.1)).Y X :=
    CoreArithmeticNs176.convex_measure_mem_lem_500 ((closed_abs_eq_lem_2 X).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 X).2) ((ConvexMeasureNs1988.coreArithmeticDef_34 _).fix X hX)
  rw [core_arithmetic_eq_of_has_deriv_lem_2, hfix, dist_self]

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs364
