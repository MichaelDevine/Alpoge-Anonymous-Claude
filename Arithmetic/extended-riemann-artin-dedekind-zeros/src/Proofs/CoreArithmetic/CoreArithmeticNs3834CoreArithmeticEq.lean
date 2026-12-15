module
public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasure834
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodZmodEq
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476
public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1530.CoreArithmeticNs3834

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

private theorem core_arithmetic_eq_lem_9832 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {κ : ℕ} {K : Set w.A.M.F} (hK : CoreArithmeticNs488 K) (u : Fin κ → w.A.M.F)
    (hu : ∀ j, u j ∈ K) : core_arithmetic_prop_lem_1546 Finset.univ u = core_arithmetic_prop_lem_1546 Finset.univ fun φ : Unit × Fin κ => u φ.2 := by
  refine hK.core_arithmetic_eq_of_sum_lem_12 (fun j _ => hu j) (fun φ _ => hu φ.2) fun z _ => ?_
  simp only [Fintype.sum_prod_type, Fintype.sum_unique] <;> rfl

private theorem core_arithmetic_eq_lem_4340 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {κ m : ℕ} {K : Set w.A.M.F} (hK : CoreArithmeticNs488 K)
    (u : (Unit × Fin κ) × Fin (m + 1) → w.A.M.F) (hu : ∀ α, u α ∈ K) :
    core_arithmetic_prop_lem_1546 Finset.univ u =
      core_arithmetic_prop_lem_1546 Finset.univ fun j : Fin κ => core_arithmetic_prop_lem_1546 Finset.univ fun β : Unit × Fin (m + 1) => u (((), j), β.2) := by
  refine hK.core_arithmetic_eq_of_sum_lem_12 (fun α _ => hu α) (fun j _ => hK.core_arithmetic_mem_lem_430 fun β _ => hu _) fun z hz => ?_
  rw [Finset.sum_congr rfl fun j _ => hK.abs_sum_le_lem_160 hz fun β _ => hu _]
  simp only [Fintype.sum_prod_type, Fintype.sum_unique] <;> rfl

theorem core_arithmetic_prop_of_zmod_lem_88 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {m κ q' N₁ : ℕ} [NeZero q'] [NeZero N₁]
    (ξ : ConvexMeasureNs1988 w (Unit × Fin (m + 1) → ZMod q')) (ζ : Unit × Fin (m + 1) → ConvexMeasureNs1988 w (ZMod N₁)) (c s : ℝ≥0) {δ : ℝ}
    (h : Le (IsZmodZmodEqPred20 (Q := fun _ : ArtinDedekindLSeries.MatrixLinearNs28.ZmodStruct6 Unit κ m => q') (q := fun _ : ArtinDedekindLSeries.MatrixLinearNs28.ZmodStruct6 Unit κ m => N₁))
      (PolynomialRingsNs52.tensorLiouvilleDef_10 (CoreArithmeticNs32.convexMeasureDef_834 fun _ : (Unit × Fin κ) × Fin (m + 1) => q')
        (PolynomialRingsNs52.convex_measure_eq_lem_4216 (CoreArithmeticNs32.convexMeasureDef_834 fun _ : (Unit × Fin κ) × Fin (m + 1) => q'))
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Unit × Fin κ => ξ))
      (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 c) (ConvexMeasureNs1988.smul s (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : ArtinDedekindLSeries.MatrixLinearNs28.ZmodStruct6 Unit κ m => ζ ((), α.2)))) δ) :
    Le (fun (a : Fin κ → Unit × Fin (m + 1) → ZMod q') (d : Fin κ → Unit × Fin (m + 1) → ZMod N₁) j =>
        IsZmodZmodEqPred20 (a j) (d j))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin κ => ξ)
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin κ => ConvexMeasureNs1988.convexMeasureDef_800 (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Unit × Fin (m + 1) => ConvexMeasureNs1988.coreArithmeticDef_2316 c)
        (ConvexMeasureNs1988.smul s (ConvexMeasureNs1988.coreArithmeticDef_34 ζ))) δ := by
  obtain ⟨-, h2⟩ := h
  have hbij : ∀ d : Fin κ → Unit × Fin (m + 1) → ZMod N₁,
      Function.Bijective fun a : Fin κ → Unit × Fin (m + 1) → ZMod q' => fun j => IsZmodZmodEqPred20 (a j) (d j) := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun j β => b j β - ((d j β).val : ZMod q'), ?_⟩⟩
    · funext j β
      have := congrFun (congrFun hab j) β
      simpa [IsZmodZmodEqPred20] using this
    · funext j β
      simp [IsZmodZmodEqPred20]
  refine ⟨hbij, fun A X h_log_hyp_334 => ?_⟩
  beta_reduce
  obtain ⟨hA, hX, h_step_hyp_21134⟩ := convex_measure_iff_lem_102.mp h_log_hyp_334
  have hM : MatrixLinearNs1134 (fun o j => IsZmodZmodEqPred20 (A o j) (X o j)) :=
    (Indep.wittSubspaceDef_454 hA h_step_hyp_21134 fun d => Equiv.ofBijective _ (hbij d)).1
  let coreArithmeticDef_1016 : ∀ R : Type, (Fin κ → Unit × Fin (m + 1) → R) ≃ ((Unit × Fin κ) × Fin (m + 1) → R) := fun R =>
    { toFun := fun a α => a α.1.2 ((), α.2), invFun := fun b j β => b (((), j), β.2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  set A' : towerBound → (Unit × Fin κ) × Fin (m + 1) → ZMod q' := fun o α => A o α.1.2 ((), α.2) with hA'
  set X' : towerBound → (Unit × Fin κ) × Fin (m + 1) → ZMod N₁ := fun o α => X o α.1.2 ((), α.2) with hX'
  have hU' : MatrixLinearNs1134 (fun o => (A' o, X' o)) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (PolynomialRingsNs52.convex_measure_eq_lem_4216 ((coreArithmeticDef_1016 _).prodCongr (coreArithmeticDef_1016 _))) _ h_log_hyp_334
  have h_step_hyp_15522 : MatrixLinearNs1134 X' := (convex_measure_iff_lem_102.mp hU').2.1
  have key := h2 A' X' hU'
  have CoreArithmeticNs3744 : ∀ B : towerBound → Fin κ → Unit × Fin (m + 1) → ZMod q', MatrixLinearNs1134 B →
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin κ => ξ).Y B =
        (PolynomialRingsNs52.tensorLiouvilleDef_10 (CoreArithmeticNs32.convexMeasureDef_834 fun _ : (Unit × Fin κ) × Fin (m + 1) => q')
          (PolynomialRingsNs52.convex_measure_eq_lem_4216 (CoreArithmeticNs32.convexMeasureDef_834 fun _ : (Unit × Fin κ) × Fin (m + 1) => q'))
          (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Unit × Fin κ => ξ)).Y (fun o α => B o α.1.2 ((), α.2)) := by
    intro B hB
    obtain ⟨hU, hI⟩ := (convex_measure_iff_lem_316 (E := fun j ω => B ω j)).mp hB
    obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 hI (x := fun j => ξ.Y fun ω => B ω j)
      fun j => ⟨convex_measure_mem_lem_406 w.A.prod (ξ.mean _ (hU j)), ξ.fix _ (hU j)⟩
    exact core_arithmetic_eq_lem_9832 hK _ hmem
  have E2 : (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Fin κ => ConvexMeasureNs1988.convexMeasureDef_800 (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Unit × Fin (m + 1) => ConvexMeasureNs1988.coreArithmeticDef_2316 c)
        (ConvexMeasureNs1988.smul s (ConvexMeasureNs1988.coreArithmeticDef_34 ζ))).Y X =
      (PolynomialRingsNs52.add (ConvexMeasureNs1988.coreArithmeticDef_2316 c) (ConvexMeasureNs1988.smul s (ConvexMeasureNs1988.coreArithmeticDef_34 fun α : ArtinDedekindLSeries.MatrixLinearNs28.ZmodStruct6 Unit κ m => ζ ((), α.2)))).Y X' := by
    obtain ⟨hU', hI'⟩ := (convex_measure_iff_lem_316 (E := fun α ω => X' ω α)).mp h_step_hyp_15522
    obtain ⟨h_eq_hyp_1366, h_step_hyp_16554⟩ := (convex_measure_iff_lem_316 (E := fun j ω => X ω j)).mp hX
    have h_step_hyp_45158 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' = core_arithmetic_prop_lem_1546 Finset.univ fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => X' o α :=
      (artin_galois_eq_lem_10080 w.A hI' hI'.1).symm
    obtain ⟨K₁, hK₁, hm₁, -⟩ := convex_measure_mem_lem_294 hI' (x := fun α => c • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => X' o α)
      fun α => ⟨convex_measure_mem_lem_406 w.A.prod ((ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) c).mean _ (hU' α)), (ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) c).fix _ (hU' α)⟩
    obtain ⟨K₂, hK₂, hm₂, -⟩ := convex_measure_mem_lem_294 hI' (x := fun α => s • (ζ ((), α.2)).Y fun o => X' o α)
      fun α => ⟨convex_measure_mem_lem_406 w.A.prod ((ConvexMeasureNs1988.smul s (ζ ((), α.2))).mean _ (hU' α)),
        (ConvexMeasureNs1988.smul s (ζ ((), α.2))).fix _ (hU' α)⟩
    have hP : ∀ j, (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Unit × Fin (m + 1) => ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) c).Y (fun o => X o j) ∈
        absDef_476 w.A (fun o => X o j) :=
      fun j => ⟨(ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Unit × Fin (m + 1) => ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) c).fix _ (h_eq_hyp_1366 j),
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Unit × Fin (m + 1) => ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) c).mean _ (h_eq_hyp_1366 j)⟩
    have hQ : ∀ j, (ConvexMeasureNs1988.smul s (ConvexMeasureNs1988.coreArithmeticDef_34 ζ)).Y (fun o => X o j) ∈ absDef_476 w.A (fun o => X o j) :=
      fun j => ⟨(ConvexMeasureNs1988.smul s (ConvexMeasureNs1988.coreArithmeticDef_34 ζ)).fix _ (h_eq_hyp_1366 j), (ConvexMeasureNs1988.smul s (ConvexMeasureNs1988.coreArithmeticDef_34 ζ)).mean _ (h_eq_hyp_1366 j)⟩
    have hsplit := (sum_eq_lem_1954 w.A h_step_hyp_16554 hP hQ).2
    have h_sum_hyp_22 : core_arithmetic_prop_lem_1546 Finset.univ (fun j => (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Unit × Fin (m + 1) => ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) c).Y
        (fun o => X o j)) = c • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' := by
      rw [h_step_hyp_45158, PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_336]
      exact (core_arithmetic_eq_lem_4340 hK₁ _ hm₁).symm
    have h_step_hyp_46174 : core_arithmetic_prop_lem_1546 Finset.univ (fun j => (ConvexMeasureNs1988.smul s (ConvexMeasureNs1988.coreArithmeticDef_34 ζ)).Y (fun o => X o j)) =
        s • core_arithmetic_prop_lem_1546 Finset.univ (fun α : (Unit × Fin κ) × Fin (m + 1) => (ζ ((), α.2)).Y fun o => X' o α) := by
      rw [PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_336, core_arithmetic_eq_lem_4340 hK₂ _ hm₂]
      refine convex_measure_eq_lem_5068 fun j _ => ?_
      show s • core_arithmetic_prop_lem_1546 Finset.univ (fun β => (ζ β).Y fun o => X o j β) = _
      exact PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_336 _ _ _
    show core_arithmetic_prop_lem_1546 Finset.univ (fun j : Fin κ =>
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Unit × Fin (m + 1) => ConvexMeasureNs1988.coreArithmeticDef_2316 (w := w) c).Y (fun o => X o j) ⊞₂
          (ConvexMeasureNs1988.smul s (ConvexMeasureNs1988.coreArithmeticDef_34 ζ)).Y (fun o => X o j)) =
      c • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' ⊞₂ s • core_arithmetic_prop_lem_1546 Finset.univ (fun α : (Unit × Fin κ) × Fin (m + 1) => (ζ ((), α.2)).Y fun o => X' o α)
    rw [← hsplit, h_sum_hyp_22, h_step_hyp_46174]
  rw [CoreArithmeticNs3744 A hA, CoreArithmeticNs3744 (fun o j => IsZmodZmodEqPred20 (A o j) (X o j)) hM, E2]
  exact key

end ArtinDedekindLSeries.Full.ConvexMeasureNs1530.CoreArithmeticNs3834

end
