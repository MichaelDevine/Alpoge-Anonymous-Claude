import Proofs.ConvexMeasure.MatrixLinearNs116SumMem1240
import Proofs.ConvexMeasure.ConvexMeasureNs886NcardEq18

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs886
open Hyperbolic (Space2 matrixNormSumDef)

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ} {U : MatrixLinearNs626 X n} {π : X' → X}

theorem matrix_linear_eq_lem_2582 (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hπ : U.AbelianHeightsNs8 π d) : (U.pull π).IsMvpolyPolyAbsNeZeroPred2 := by
  refine ⟨hU.1, fun z hz => hU.2.1 _ hz, ?_, fun ξ => ?_⟩
  · have hq := mvpoly_poly_abs_ne_zero_lem_4 (ϖ := U.Ω.restrictPreimage π) hU.2.2.1
      (fun ξ _ => ((hU.2.2.2 ξ).preimage Subtype.val_injective.injOn).subset fun x hx => ⟨x.2, hx⟩)
      (hπ.1.isCoveringMap_restrictPreimage.isCoveringMapOn.mono (subset_univ _))
    exact hq
  · exact (hU.2.2.2 ξ).preimage' fun x hx => finite_of_encard_eq_coe (hπ.2 x hx.1)

theorem matrix_linear_eq_lem_4196 (sh : IsMvpolyPolyDerivNeZeroPred) (hU : U.IsMvpolyPolyAbsNeZeroPred2) (hπ : U.AbelianHeightsNs8 π d) : (U.pull π).deg_ne_lem = d * U.deg_ne_lem := by
  obtain ⟨ξ, hξ⟩ := polynomial_rings_ne_zero_of_mvpoly_poly_lem_10 hU.1
  rw [← (sh n X' _ (matrix_linear_eq_lem_2582 hU hπ)).2.1 ξ hξ, ← (sh n X U hU).2.1 ξ hξ]
  have h := ncard_eq_lem_18 (hU.2.2.2 ξ) fun x hx => hπ.2 x hx.1
  have e : (U.pull π).abs_le_lem_6 ξ = π ⁻¹' U.abs_le_lem_6 ξ := rfl
  rw [e, ncard_def, h, ← (hU.2.2.2 ξ).cast_ncard_eq, ← Nat.cast_mul, ENat.toNat_natCast]

theorem matrix_linear_prop_of_cont_lem_6 (hπ : U.AbelianHeightsNs8 π d) {O : Set (Space2 n)} {σ : Space2 n → X'} (h : (U.pull π).IsDiffOnDiffMemPred O σ) :
    U.IsDiffOnDiffMemPred O (π ∘ σ) :=
  ⟨h.1, hπ.1.continuousOn.comp h.2.1 fun ξ hξ => (h.2.2 ξ hξ).1, h.2.2⟩

theorem matrix_linear_eq_lem_9738 (hπ : U.AbelianHeightsNs8 π d) {f : X → ℂ} (hf : U.ComplexAnalyticNs154 f) : (U.pull π).ComplexAnalyticNs154 (f ∘ π) :=
  fun O _ h => hf O _ (matrix_linear_prop_of_cont_lem_6 hπ h)

theorem matrix_linear_eq_lem_3528 (hπ : U.AbelianHeightsNs8 π d) {f : X → ℂ} (hf : U.MatrixLinearNs1264 f) : (U.pull π).MatrixLinearNs1264 (f ∘ π) := by
  obtain ⟨artin_galois_prop_lem_1672, a, C, h⟩ := hf
  exact ⟨matrix_linear_eq_lem_9738 hπ artin_galois_prop_lem_1672, a, C, fun z hz => h _ hz⟩

theorem matrix_linear_eq_lem_9560 (hπ : U.AbelianHeightsNs8 π d) {B : X → ℝ} (hB : U.MatrixLinearNs220 B) : (U.pull π).MatrixLinearNs220 (B ∘ π) := by
  obtain ⟨r, W, hW, h⟩ := hB
  exact ⟨r, fun i => W i ∘ π, fun i => matrix_linear_eq_lem_3528 hπ (hW i), fun z hz => h _ hz⟩

theorem submodule_abs_lt_lem (hπ : U.AbelianHeightsNs8 π d) {φ : X → ℝ} (hφ : U.ConvexMeasureAlgebraNs φ) : (U.pull π).ConvexMeasureAlgebraNs (φ ∘ π) := by
  induction hφ using Submodule.span_induction with
  | mem B hB => exact Submodule.subset_span (matrix_linear_eq_lem_9560 hπ hB)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => exact Submodule.smul_mem _ c h

theorem matrix_linear_prop_lem_2124 (hπ : U.AbelianHeightsNs8 π d) {V : MatrixLinearNs626 X n} {J : X → ℂ} (hd : 0 < d) (hV : U.IsCoeffEqZeroPred6 V J)
    (hm : ∀ f, (U.pull π).MatrixLinearNs1264 f → (V.pull π).MatrixLinearNs1264 f) : (U.pull π).IsCoeffEqZeroPred6 (V.pull π) (J ∘ π) := by
  obtain ⟨hs, ⟨x, hx⟩, ⟨h, hh, h_step_hyp_61992, hp⟩, -, matrix_eq_zero_lem_168, hJ₀, diff_det_eq_of_matrix_lem_6⟩ := hV
  have hsub : V.Ω ⊆ U.Ω := h_step_hyp_61992 ▸ sep_subset _ _
  have h_step_hyp_30716 : V.AbelianHeightsNs8 π d := ⟨hπ.1.mono hsub, fun y hy => hπ.2 y (hsub hy)⟩
  refine ⟨matrix_linear_eq_lem_2582 hs h_step_hyp_30716, ?_, ⟨h ∘ π, matrix_linear_eq_lem_3528 hπ hh, ?_, fun i => ?_⟩, hm, matrix_linear_eq_lem_3528 h_step_hyp_30716 matrix_eq_zero_lem_168,
    fun z hz => hJ₀ _ hz, fun O σ hσ ξ hξ hz => diff_det_eq_of_matrix_lem_6 O _ (matrix_linear_prop_of_cont_lem_6 hπ hσ) ξ hξ hz⟩
  · obtain ⟨z, hz⟩ : (π ⁻¹' {x}).Nonempty := by
      rw [← encard_pos, h_step_hyp_30716.2 x hx]
      exact_mod_cast hd
    exact ⟨z, show π z ∈ V.Ω from (mem_singleton_iff.mp hz).symm ▸ hx⟩
  · change π ⁻¹' V.Ω = _
    rw [h_step_hyp_61992]
    rfl
  · obtain ⟨f, hf, he⟩ := hp i
    exact ⟨f ∘ π, matrix_linear_eq_lem_3528 hπ hf, fun z hz => he _ hz⟩

end Arithmetic2.MilnorWood.MatrixLinearNs116.ConvexMeasureNs886
