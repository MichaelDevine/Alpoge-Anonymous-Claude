import Proofs.CoreArithmetic.PolynomialRingsNs10PolynomialRingsPred54

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.PolynomialRingsNs10

open Set Filter Topology Metric
open Genus (small WittSubspaceStruct108)
open WittSubspaceLawsNs2 (mvpolyPolyMvpolyDef nat_deg_exists_lem_2 IsSumMatrixLtPred)
open Genus (small WittSubspaceStruct108)
open WittSubspaceLawsNs2 (mvpolyPolyMvpolyDef nat_deg_exists_lem_2 IsSumMatrixLtPred)

theorem core_arithmetic_prop_lem_3596 {B : Type} [TopologicalSpace B] {U : MatrixLinearNs626 B 1} {k : ℕ}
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
  intro _ h_mem_hyp_2988 hAB g n S₀ X _ U M ψ hg hU absDef_164 sumDef_264 h_step_hyp_7706 k β e σ r hE
  have h_step_hyp_44144 := core_arithmetic_prop_lem_3596 hE
  choose N E M' hM h_step_hyp_30152 using fun i => h_step_hyp_7706 (σ i) (h_step_hyp_44144 i)
  have h_step_hyp_30238 : ∀ x, (M x).card_le_of_prime_lem_16 = S₀ := fun x => (sumDef_264 x).1.1.2.2.2
  choose v abs_sum_le_lem_246 h_step_hyp_1538 c hc0 h_step_hyp_9926 using fun i =>
    hAB g n (N i) (E i) (M ∘ σ i) (M' i) hg (hM i) (fun s => by
      refine ⟨?_, (sumDef_264 (σ i s)).2⟩
      have h := (sumDef_264 (σ i s)).1
      simp only [Function.comp_apply, h_step_hyp_30238]
      exact h)
  choose H hH using fun x =>
    ((h_mem_hyp_2988.val_fld_1956 g (M x).toCoreArithmeticNs2430 (sumDef_264 x).1.1.1 (sumDef_264 x).2).1)
  have hwt : ∀ x, ((∑ a, nat_deg_exists_lem_2 (M x).toCoreArithmeticNs2430 a : ℕ) : ℝ) = ((∑ i ∈ S₀, i : ℕ) : ℝ) := by
    intro x
    rw [(h_mem_hyp_2988.val_fld_4122 g (M x).toCoreArithmeticNs2430 (sumDef_264 x).1.1.1).2.2.1.1]
    exact_mod_cast congrArg (fun G => ∑ i ∈ G, i) (h_step_hyp_30238 x)
  obtain ⟨T, h, hT, h_eq_hyp_1070, hbasis⟩ := h_mem_hyp_2988.IdealSurjStruct2 g X U (fun x => (M x).toCoreArithmeticNs2430) S₀ hg hU
    (fun x => ⟨(sumDef_264 x).1.1.1, (sumDef_264 x).1.1.2.2.1, h_step_hyp_30238 x, (sumDef_264 x).2⟩)
    (fun j w => absDef_164 (Sum.inl (j, w)))
  have h_step_hyp_7254 : ∀ (l : ℕ) t, ∃ ξ, U.ComplexAnalyticNs154 ξ ∧ (∀ x ∈ U.abs_le_lem_6 t, ξ x = 1) ∧
      U.mass_2 (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l /
        (1 + Hyperbolic.matrixNormSumDef (U.p x)) ^ 2)) < ⊤ :=
    fun l => h_mem_hyp_2988.val_fld_766 g l X (X × ℂ × ℂ) U T Prod.fst h H hT h_eq_hyp_1070
      (fun x hx => hbasis x hx (H x) (hH x))
  set b : Fin k → ℝ := fun i => (E i : ℝ) / N i with hb
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      c * ‖s‖ ^ (2 * (((∑ i ∈ S₀, i : ℕ) : ℝ) * b i - v i)) ≤ (H (σ i s)).det.re := by
    intro i
    refine ⟨c i, hc0 i, ?_⟩
    filter_upwards [h_step_hyp_9926 i] with s hs
    have := hs (H (σ i s)) (hH (σ i s))
    simpa [hwt, hb] using this
  have hP := h_mem_hyp_2988.positive X U k β e σ r (fun x => (H x).det.re)
    (fun i => ((∑ i ∈ S₀, i : ℕ) : ℝ) * b i - v i) hU hE polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_7254
  refine ⟨b, v, ?_, fun i => ⟨abs_sum_le_lem_246 i, ?_, fun p => ?_⟩⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hP
    push_cast at hP ⊢
    linarith
  · have := h_step_hyp_30152 i
    simpa [hb, neg_div] using this
  · simpa [hb] using h_step_hyp_1538 i p

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.PolynomialRingsNs10
