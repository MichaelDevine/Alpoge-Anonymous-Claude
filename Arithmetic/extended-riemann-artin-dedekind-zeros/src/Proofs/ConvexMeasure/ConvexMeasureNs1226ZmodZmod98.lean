module
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesSplitConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)]

private def zmodZmodDef_98 (n m : ℕ) (p : ZMod n × ZMod m) : ZMod n := p.1 - ((p.2.val : ℕ) : ZMod n)

private theorem zmod_eq_lem_634 (n m : ℕ) [NeZero n] [NeZero m] : CoreArithmeticNs118 (zmodZmodDef_98 n m) := by
  intro c
  have e : {p : ZMod n × ZMod m // zmodZmodDef_98 n m p = c} ≃ ZMod m :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod n), x), by simp [zmodZmodDef_98]⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        simp only [zmodZmodDef_98] at h
        apply Subtype.ext
        apply Prod.ext
        · show c + ((b.val : ℕ) : ZMod n) = a
          rw [← h]; ring
        · rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private def IsZmodZmodEqPred16 (lam c : ℝ≥0) (F : ∀ α, ConvexMeasureNs1988 w (ZMod (q α))) (G : ∀ α, ConvexMeasureNs1988 w (ZMod (q' α))) (α : σ) :
    ConvexMeasureNs1988 w (ZMod (q α) × ZMod (q' α)) :=
  convex_measure_prop_lem_130 lam Prod.snd
    (add (tensorLiouvilleDef_10 (zmodZmodDef_98 (q α) (q' α)) (zmod_eq_lem_634 (q α) (q' α)) (F α))
      (tensorLiouvilleDef_10 Prod.snd matrix_linear_eq_lem_9380 (ConvexMeasureNs1988.smul c (G α))))

private theorem convex_measure_eq_of_zmod_lem_260 (lam c : ℝ≥0) (F : ∀ α, ConvexMeasureNs1988 w (ZMod (q α))) (G : ∀ α, ConvexMeasureNs1988 w (ZMod (q' α)))
    (V : towerBound → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : MatrixLinearNs1134 V) :
    (IsZmodZmodPropPred48 lam c (ConvexMeasureNs1988.coreArithmeticDef_34 F) (ConvexMeasureNs1988.coreArithmeticDef_34 G)).Y V =
      (tensorLiouvilleDef_10 (IsConvexMeasureEqPred198 (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α))) (PolynomialRingsNs52.convex_measure_eq_lem_4216 _)
        (ConvexMeasureNs1988.coreArithmeticDef_34 (IsZmodZmodEqPred16 lam c F G))).Y V := by
  have hW : MatrixLinearNs1134 fun o α => ((V o).1 α, (V o).2 α) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hV IsConvexMeasureEqPred198
  obtain ⟨h_le_hyp_8298, h_integrable_hyp_114⟩ := convex_measure_iff_lem_316.1 hW
  have hU : MatrixLinearNs1134 fun o α => (V o).2 α := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := fun o => (V o).1) hV
  obtain ⟨h_eq_hyp_734, h_step_hyp_61630⟩ := convex_measure_iff_lem_316.1 hU
  have hS : ∀ α, MatrixLinearNs1134 fun o => zmodZmodDef_98 (q α) (q' α) ((V o).1 α, (V o).2 α) := fun α =>
    convex_measure_eq_lem_5558 (zmod_eq_lem_634 (q α) (q' α)) _ (h_le_hyp_8298 α)
  have ha : ∀ α, (F α).Y (fun o => (V o).1 α - (((V o).2 α).val : ZMod (q α))) ∈
      absDef_476 w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨ConvexMeasureConeNs2.mono ((F α).fix _ (hS α)) (fun ω ω' h => congrArg (zmodZmodDef_98 (q α) (q' α)) h),
      (F α).mean _ (hS α)⟩
  have hg : ∀ α, (G α).Y (fun o => (V o).2 α) ∈ absDef_476 w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨ConvexMeasureConeNs2.mono ((G α).fix _ (h_eq_hyp_734 α)) (fun ω ω' h => congrArg Prod.snd h), (G α).mean _ (h_eq_hyp_734 α)⟩
  have hu : ∀ α, IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2 α) ∈
      absDef_476 w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (h_eq_hyp_734 α).1) (fun ω ω' h => congrArg Prod.snd h), convex_measure_eq_zero_lem_636 _ (h_eq_hyp_734 α).1⟩
  have hC := fun α => core_arithmetic_mem_lem_642 w.A (fun o => ((V o).1 α, (V o).2 α))
  have h_step_hyp_61286 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2) =
      core_arithmetic_prop_lem_1546 Finset.univ fun α => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2 α) :=
    (artin_galois_eq_lem_10080 w.A h_step_hyp_61630 fun α => (h_eq_hyp_734 α).1).symm
  show ((core_arithmetic_prop_lem_1546 Finset.univ (fun α => (F α).Y (fun o => (V o).1 α - (((V o).2 α).val : ZMod (q α)))) ⊞₂
      c • core_arithmetic_prop_lem_1546 Finset.univ (fun α => (G α).Y (fun o => (V o).2 α))) ⊞₂
      lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (V o).2)) = _
  rw [h_step_hyp_61286, MatrixLinearNs370.convex_measure_eq_lem_336, MatrixLinearNs370.convex_measure_eq_lem_336,
    (sum_eq_lem_1954 w.A h_integrable_hyp_114 ha fun α => (hC α).smul c _ (hg α)).2,
    (sum_eq_lem_1954 w.A h_integrable_hyp_114 (fun α => (hC α).box _ (ha α) _ ((hC α).smul c _ (hg α)))
      fun α => (hC α).smul lam _ (hu α)).2]
  rfl

theorem sum_prop_of_zmod_lem (lam c : ℝ≥0) {F H : ∀ α, ConvexMeasureNs1988 w (ZMod (q α))} {G : ∀ α, ConvexMeasureNs1988 w (ZMod (q' α))}
    {e : σ → ℝ} (he : ∀ α, 0 ≤ e α)
    (h : ∀ α (Z : towerBound → ZMod (q α)) (X' : towerBound → ZMod (q' α)), MatrixLinearNs1134 (fun o => (Z o, X' o)) →
      dist (absDef_484 Z (((F α).Y (fun o => Z o - ((X' o).val : ZMod (q α))) ⊞₂ c • (G α).Y X') ⊞₂
        lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X')) ((H α).Y Z) ≤ e α) :
    MatrixLinearExpansionNs (push (IsZmodZmodPropPred48 lam c (ConvexMeasureNs1988.coreArithmeticDef_34 F) (ConvexMeasureNs1988.coreArithmeticDef_34 G))) (ConvexMeasureNs1988.coreArithmeticDef_34 H) (√(∑ α, e α ^ 2)) := by
  have h_step_hyp_31246 : ∀ X : towerBound → (∀ α, ZMod (q α)), MatrixLinearNs1134 X →
      (push (IsZmodZmodPropPred48 lam c (ConvexMeasureNs1988.coreArithmeticDef_34 F) (ConvexMeasureNs1988.coreArithmeticDef_34 G))).Y X =
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => push (IsZmodZmodEqPred16 lam c F G α)).Y X := by
    intro X hX
    rw [← convex_measure_eq_lem_2932 (IsZmodZmodEqPred16 lam c F G) X hX]
    show IsConvexMeasureExistsPred14 _ X = IsConvexMeasureExistsPred14 _ X
    unfold IsConvexMeasureExistsPred14
    split_ifs with hU
    · rw [convex_measure_eq_of_zmod_lem_260 lam c F G _ hU.choose_spec]
    · rfl
  have h_step_hyp_47996 : ∀ α, MatrixLinearExpansionNs (push (IsZmodZmodEqPred16 lam c F G α)) (H α) (e α) := by
    intro α Z IsConvexMeasureExistsPred82
    obtain ⟨X', hX', h_step_hyp_26658⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (q' α)) IsConvexMeasureExistsPred82.1
    have h_eq_hyp_4346 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X') := convex_measure_iff_lem_102.2 ⟨IsConvexMeasureExistsPred82, hX', h_step_hyp_26658.symm⟩
    rw [matrix_linear_eq_lem_12342 _ Z X' h_eq_hyp_4346]
    exact h α Z X' h_eq_hyp_4346
  intro X hX
  rw [h_step_hyp_31246 X hX]
  exact MatrixLinearExpansionNs.coreArithmeticDef_34 h_step_hyp_47996 X hX

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226
