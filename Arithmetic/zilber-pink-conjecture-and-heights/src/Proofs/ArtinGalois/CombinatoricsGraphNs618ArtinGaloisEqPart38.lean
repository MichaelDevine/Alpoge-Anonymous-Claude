module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1158
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart5
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart4
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.WittSubspaceNs138
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ConvexMeasureNs1988.artin_galois_eq_lem_5960 {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {AlgebraicNumbers : κ ⊕ ι → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.ConvexMeasureNs1988 sc (κ ⊕ ι) AlgebraicNumbers a o) (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (hX : MatrixLinearNs1134 (fun t γ => X γ t)) :
    Λ.IsConvexMeasureExistsPred2 X = core_arithmetic_prop_lem_1546 Finset.univ (fun α => Λ.part (Sum.inl α) (X (Sum.inl α))) ⊞₂
        core_arithmetic_prop_lem_1546 Finset.univ (fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∧
      ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∧
      norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ^ 2 =
        ∑ i, norm_integral_eq_of_measurable_lem (Λ.part (Sum.inr i) (X (Sum.inr i))) ^ 2 ∧
      norm_integral_eq_of_measurable_lem (Λ.IsConvexMeasureExistsPred2 X) ^ 2 = ∑ γ, norm_integral_eq_of_measurable_lem (Λ.part γ (X γ)) ^ 2 := by
  classical
  have hU := convex_measure_iff_lem_316.1 hX
  have hx : ∀ γ, ConvexMeasureConeNs14 (Λ.part γ (X γ)) ∧ ConvexMeasureConeNs2 (X γ) (Λ.part γ (X γ)) :=
    fun γ => ⟨Λ.coreArithmeticDef_824 γ _ (hU.1 γ), Λ.fix γ _ (hU.1 γ)⟩
  haveI : w.W.IsDense := AnalyticZeroFree.Field.Ext.artin_galois_eq_lem_1964 w.toExt
  obtain ⟨𝒦, h_step_hyp_13302, hmem, hN⟩ := convex_measure_mem_lem_294 hU.2 hx
  have hA : core_arithmetic_prop_lem_1546 Finset.univ (fun α => Λ.part (Sum.inl α) (X (Sum.inl α))) ∈ 𝒦 :=
    h_step_hyp_13302.core_arithmetic_mem_lem_430 fun α _ => hmem _
  have hB : core_arithmetic_prop_lem_1546 Finset.univ (fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∈ 𝒦 :=
    h_step_hyp_13302.core_arithmetic_mem_lem_430 fun i _ => hmem _
  have hP : Λ.IsConvexMeasureExistsPred2 X ∈ 𝒦 := h_step_hyp_13302.core_arithmetic_mem_lem_430 fun γ _ => hmem γ
  refine ⟨?_, hN _ hB, ?_, (AnalyticZeroFree.Field.Quantitative.IsMvpolyPolyEqPred34 (h := w.toConvexMeasureReductionNs) hU.2 hx hx).2.1⟩
  · refine h_step_hyp_13302.ext hP (h_step_hyp_13302.box _ hA _ hB) fun z hz => ?_
    rw [h_step_hyp_13302.add _ hA _ hB z hz, AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs1988.IsConvexMeasureExistsPred2, h_step_hyp_13302.abs_sum_le_lem_160 hz fun γ _ => hmem γ, h_step_hyp_13302.abs_sum_le_lem_160 hz fun α _ => hmem _,
      h_step_hyp_13302.abs_sum_le_lem_160 hz fun i _ => hmem _, Fintype.sum_sum_type]
  · let v : κ ⊕ ι → w.W.M.F := Sum.elim (fun _ => 0) fun i => Λ.part (Sum.inr i) (X (Sum.inr i))
    have core_arithmetic_eq_lem_15176 : ∀ γ, ConvexMeasureConeNs14 (v γ) ∧ ConvexMeasureConeNs2 (X γ) (v γ) := by
      rintro (α | i)
      · exact ⟨CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_170, Chain2.zmod_eventually_lem_12 _⟩
      · exact hx _
    have h_step_hyp_7498 : ∀ γ, v γ ∈ 𝒦 := by
      rintro (α | i)
      · exact h_step_hyp_13302.zero
      · exact hmem _
    have h_eq_hyp_2418 : core_arithmetic_prop_lem_1546 Finset.univ v = core_arithmetic_prop_lem_1546 Finset.univ (v ∘ Function.Embedding.inr) :=
      h_step_hyp_13302.core_arithmetic_eq_lem_23568 Function.Embedding.inr h_step_hyp_7498 (by
        rintro (α | i) h
        · rfl
        · exact absurd ⟨i, rfl⟩ h)
    have hr := (AnalyticZeroFree.Field.Quantitative.IsMvpolyPolyEqPred34 (h := w.toConvexMeasureReductionNs) hU.2 core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_15176).2.1
    rw [h_eq_hyp_2418, Fintype.sum_sum_type] at hr
    refine Eq.trans hr ?_
    simp [v, norm_integral_eq_of_measurable_lem]

theorem ConvexMeasureNs1988.artin_galois_prop_lem_2048 {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {AlgebraicNumbers : κ ⊕ ι → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.ConvexMeasureNs1988 sc (κ ⊕ ι) AlgebraicNumbers a o) (X : ∀ γ, towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)) (hX : MatrixLinearNs1134 (fun t γ => X γ t))
    {witt_fld : Type} (Z : towerBound → witt_fld) (IsConvexMeasureExistsPred82 : ∀ i, ∃ f : witt_fld → convexMeasureDef_696 w.D (AlgebraicNumbers (Sum.inr i)), ∀ t, X (Sum.inr i) t = f (Z t)) :
    ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) := by
  classical
  have hU := convex_measure_iff_lem_316.1 hX
  refine (closed_abs_eq_lem_2 Z).1.core_arithmetic_prop_lem_1546 fun i _ => ?_
  obtain ⟨f, hf⟩ := IsConvexMeasureExistsPred82 i
  exact (Λ.fix _ _ (hU.1 _)).mono fun t t' h => by rw [hf t, hf t', h]

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.WittSubspaceNs138
