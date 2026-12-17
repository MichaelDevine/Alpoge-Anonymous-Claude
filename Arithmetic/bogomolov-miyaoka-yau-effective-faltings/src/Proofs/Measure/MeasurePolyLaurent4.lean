import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.Measure.MeasureIntegralMvpoly7

noncomputable section

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)

theorem of_complex_option_lem_11 {B : Type} [TopologicalSpace B] {U : aux_sym_2191 B 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → B} {r : ℝ} (hE : U.mvpolyComplexContinuousDef β e σ r)
    (i : Fin k) : U.auxDef_9398 (σ i) := by
  obtain ⟨hr, -, hσ, -⟩ := hE
  obtain ⟨he, -, hcont, hmem⟩ := hσ i
  have hopen : IsOpen (complexNormDef_42 (e i) r) :=
    isOpen_ne.inter (isOpen_lt (continuous_norm.pow _) continuous_const)
  have aux_sym_398 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ complexNormDef_42 (e i) r := by
    have h0 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ (e i) < r :=
      ((continuous_norm.pow (e i)).continuousAt).eventually_lt continuousAt_const
        (by simpa [zero_pow he.ne'] using hr)
    filter_upwards [nhdsWithin_le_nhds h0, self_mem_nhdsWithin] with s hs hs'
    exact ⟨hs', hs⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [aux_sym_398] with s hs
    exact ⟨hcont.continuousAt (hopen.mem_nhds hs), (hmem s hs).1⟩
  · intro j
    rw [Fin.fin_one_eq_zero j]
    have h_step_52181 : MeromorphicAt (fun s => complexOptionDef_17 (β i) (e i) s) 0 := by
      cases hb : β i with
      | none =>
        simp only [complexOptionDef_17, Option.elim]
        exact ((analyticAt_id.pow (e i)).meromorphicAt).inv
      | some b =>
        simp only [complexOptionDef_17, Option.elim]
        exact (analyticAt_const.add (analyticAt_id.pow (e i))).meromorphicAt
    refine h_step_52181.congr ?_
    filter_upwards [aux_sym_398] with s hs
    exact ((hmem s hs).2).symm

theorem aux_lem_11970 : auxDef_13666 := by
  intro _ aux_sym_2575 h_step_52494 hAB h_step_48966 hPos h_step_6024 g B _ U C G ψ k β e σ r hU hE hNF
  have h_step_38998 := of_complex_option_lem_11 hE
  choose N E C' aux_sym_3024 h_step_26621 using fun i => hNF.model (σ i) (h_step_38998 i)
  choose v aux_sym_10642 h_step_36023 c hc0 h_step_8739 using fun i =>
    hAB g (N i) (E i) (C ∘ σ i) (C' i) hNF.pos (aux_sym_3024 i) (fun s =>
      ⟨(hNF.fibre (σ i s)).1, (hNF.fibre (σ i s)).2.1, (hNF.fibre (σ i s)).2.2.1,
        ((hNF.fibre (σ i s)).2.2.2.1.trans (hNF.fibre (σ i 0)).2.2.2.1.symm),
        (hNF.fibre (σ i s)).2.2.2.2⟩)
  choose H hH using fun x => ((h_step_52494 g (C x) (hNF.fibre x).1 (hNF.fibre x).2.2.2.2).1)
  have hwt : ∀ x, ((∑ a, aux_sym_233 (C x) a : ℕ) : ℝ) = ((∑ i ∈ G, i : ℕ) : ℝ) := by
    intro x
    rw [(aux_sym_2575 g (C x) (hNF.fibre x).1).2.2.1.1, (hNF.fibre x).2.2.2.1]
  obtain ⟨T, h, hT, h_step_6216, hbasis⟩ := h_step_6024 g B U C G hNF.pos hU
    (fun x => ⟨(hNF.fibre x).1, (hNF.fibre x).2.2.1, (hNF.fibre x).2.2.2.1,
      (hNF.fibre x).2.2.2.2⟩) hNF.aux_sym_11016
  have h_step_6366 : ∀ (l : ℕ) t, ∃ ξ, U.aux_sym_8435 ξ ∧ (∀ x ∈ U.aux_sym_124 t, ξ x = 1) ∧
      U.aux_sym_127 (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l / (1 + aux_sym_1914 (U.p x)) ^ 2)) < ⊤ :=
    fun l => h_step_48966 g l B (B × ℂ × ℂ) U T Prod.fst h H hT h_step_6216 (fun x hx => hbasis x hx (H x) (hH x))
  set b : Fin k → ℝ := fun i => (E i : ℝ) / N i with hb
  have aux_sym_8976 : ∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      c * ‖s‖ ^ (2 * (((∑ i ∈ G, i : ℕ) : ℝ) * b i - v i)) ≤ (H (σ i s)).det.re := by
    intro i
    refine ⟨c i, hc0 i, ?_⟩
    filter_upwards [h_step_8739 i] with s hs
    have := hs (H (σ i s)) (hH (σ i s))
    simpa [hwt, hb] using this
  have hP := hPos B U k β e σ r (fun x => (H x).det.re)
    (fun i => ((∑ i ∈ G, i : ℕ) : ℝ) * b i - v i) hU hE aux_sym_8976 h_step_6366
  refine ⟨b, v, ?_, fun i => ⟨aux_sym_10642 i, ?_, fun j w => ?_⟩⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hP
    linarith
  · have := h_step_26621 i
    simpa [hb, neg_div] using this
  · simpa [hb] using h_step_36023 i j w

end aux_sym_5167.aux_sym_7962.aux_sym_3661
