import Proofs.CoreArithmetic.GenusMatrixLinearLe
import Proofs.LinearRecurrence.WittSubspaceLawsNs2DerivSumEq

noncomputable section

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)
open Genus LinearRecurrenceNs130
open Hyperbolic (Space2 matrixNormSumDef)

theorem convex_measure_prop_lem_1234 {B : Type} [TopologicalSpace B] {U : MatrixLinearNs626 B 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → B} {r : ℝ} (hE : U.IsConvexMeasurePropPred2 β e σ r)
    (i : Fin k) : U.IsMvpolyPolyCoeffEqZeroPred2 (σ i) := by
  obtain ⟨hr, -, hσ, -⟩ := hE
  obtain ⟨he, -, hcont, hmem⟩ := hσ i
  have hopen : IsOpen (IsNormAbsNeZeroPred2 (e i) r) :=
    isOpen_ne.inter (isOpen_lt (continuous_norm.pow _) continuous_const)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ IsNormAbsNeZeroPred2 (e i) r := by
    have h0 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ (e i) < r :=
      ((continuous_norm.pow (e i)).continuousAt).eventually_lt continuousAt_const
        (by simpa [zero_pow he.ne'] using hr)
    filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with s hs hs'
    exact ⟨hs', hs⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with s hs
    exact ⟨hcont.continuousAt (hopen.mem_nhds hs), (hmem s hs).1⟩
  · intro j
    rw [Fin.fin_one_eq_zero j]
    have h_step_hyp_58956 : MeromorphicAt (fun s => convexMeasureDef_864 (β i) (e i) s) 0 := by
      cases hb : β i with
      | none =>
        simp only [convexMeasureDef_864, Option.elim]
        exact ((analyticAt_id.pow (e i)).meromorphicAt).inv
      | some b =>
        simp only [convexMeasureDef_864, Option.elim]
        exact (analyticAt_const.add (analyticAt_id.pow (e i))).meromorphicAt
    refine h_step_hyp_58956.congr ?_
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12] with s hs
    exact ((hmem s hs).2).symm

theorem convex_measure_eq_lem_2742 : IsLinearRecurrenceEqPred232 := by
  intro _ prop_fld_480 h_eq_hyp_9156 hAB h_mem_hyp_3828 hPos h_step_hyp_6892 g B _ U C G ψ k β e σ r hU hE hNF
  have h_step_hyp_44144 := convex_measure_prop_lem_1234 hE
  choose N E C' absDef_164 h_step_hyp_30152 using fun i => hNF.model (σ i) (h_step_hyp_44144 i)
  choose v abs_sum_le_lem_246 h_step_hyp_40776 c hc0 h_step_hyp_9926 using fun i =>
    hAB g (N i) (E i) (C ∘ σ i) (C' i) hNF.pos (absDef_164 i) (fun s =>
      ⟨(hNF.fibre (σ i s)).1, (hNF.fibre (σ i s)).2.1, (hNF.fibre (σ i s)).2.2.1,
        ((hNF.fibre (σ i s)).2.2.2.1.trans (hNF.fibre (σ i 0)).2.2.2.1.symm),
        (hNF.fibre (σ i s)).2.2.2.2⟩)
  choose H hH using fun x => ((h_eq_hyp_9156 g (C x) (hNF.fibre x).1 (hNF.fibre x).2.2.2.2).1)
  have hwt : ∀ x, ((∑ a, nat_deg_exists_lem_2 (C x) a : ℕ) : ℝ) = ((∑ i ∈ G, i : ℕ) : ℝ) := by
    intro x
    rw [(prop_fld_480 g (C x) (hNF.fibre x).1).2.2.1.1, (hNF.fibre x).2.2.2.1]
  obtain ⟨T, h, hT, h_eq_hyp_1070, hbasis⟩ := h_step_hyp_6892 g B U C G hNF.pos hU
    (fun x => ⟨(hNF.fibre x).1, (hNF.fibre x).2.2.1, (hNF.fibre x).2.2.2.1,
      (hNF.fibre x).2.2.2.2⟩) hNF.matrix_linear_prop_of_norm_lem_16
  have h_step_hyp_7254 : ∀ (l : ℕ) t, ∃ ξ, U.ComplexAnalyticNs154 ξ ∧ (∀ x ∈ U.abs_le_lem_6 t, ξ x = 1) ∧
      U.mass_2 (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l / (1 + matrixNormSumDef (U.p x)) ^ 2)) < ⊤ :=
    fun l => h_mem_hyp_3828 g l B (B × ℂ × ℂ) U T Prod.fst h H hT h_eq_hyp_1070 (fun x hx => hbasis x hx (H x) (hH x))
  set b : Fin k → ℝ := fun i => (E i : ℝ) / N i with hb
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      c * ‖s‖ ^ (2 * (((∑ i ∈ G, i : ℕ) : ℝ) * b i - v i)) ≤ (H (σ i s)).det.re := by
    intro i
    refine ⟨c i, hc0 i, ?_⟩
    filter_upwards [h_step_hyp_9926 i] with s hs
    have := hs (H (σ i s)) (hH (σ i s))
    simpa [hwt, hb] using this
  have hP := hPos B U k β e σ r (fun x => (H x).det.re)
    (fun i => ((∑ i ∈ G, i : ℕ) : ℝ) * b i - v i) hU hE polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_7254
  refine ⟨b, v, ?_, fun i => ⟨abs_sum_le_lem_246 i, ?_, fun j w => ?_⟩⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hP
    linarith
  · have := h_step_hyp_30152 i
    simpa [hb, neg_div] using this
  · simpa [hb] using h_step_hyp_40776 i j w

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2
