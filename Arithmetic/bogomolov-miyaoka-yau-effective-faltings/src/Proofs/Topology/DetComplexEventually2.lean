import Proofs.Calculus.DetComplexDeriv

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs32

open Set Filter Topology Metric
open AuxNs3968 (small ringHomDef_49)
open aux_sym_3661 (aux_sym_14 aux_sym_233 polyMatrixComplexDef_2)
open AuxNs3968 (small ringHomDef_49)
open aux_sym_3661 (aux_sym_14 aux_sym_233 polyMatrixComplexDef_2)

theorem of_complex_option_lem_13 {B : Type} [TopologicalSpace B] {U : aux_sym_2191 B 1} {k : ℕ}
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
  intro _ h_step_38690 hAB g n S₀ X _ U M ψ hg hU aux_sym_3024 aux_sym_4336 h_step_6774 k β e σ r hE
  have h_step_38998 := of_complex_option_lem_13 hE
  choose N E M' hM h_step_26621 using fun i => h_step_6774 (σ i) (h_step_38998 i)
  have h_step_26686 : ∀ x, (M x).aux_sym_7455 = S₀ := fun x => (aux_sym_4336 x).1.1.2.2.2
  choose v aux_sym_10642 h_step_1308 c hc0 h_step_8739 using fun i =>
    hAB g n (N i) (E i) (M ∘ σ i) (M' i) hg (hM i) (fun s => by
      refine ⟨?_, (aux_sym_4336 (σ i s)).2⟩
      have h := (aux_sym_4336 (σ i s)).1
      simp only [Function.comp_apply, h_step_26686]
      exact h)
  choose H hH using fun x =>
    ((h_step_38690.aux_sym_3381 g (M x).toAuxStruct209 (aux_sym_4336 x).1.1.1 (aux_sym_4336 x).2).1)
  have hwt : ∀ x, ((∑ a, aux_sym_233 (M x).toAuxStruct209 a : ℕ) : ℝ) = ((∑ i ∈ S₀, i : ℕ) : ℝ) := by
    intro x
    rw [(h_step_38690.aux_sym_6879 g (M x).toAuxStruct209 (aux_sym_4336 x).1.1.1).2.2.1.1]
    exact_mod_cast congrArg (fun G => ∑ i ∈ G, i) (h_step_26686 x)
  obtain ⟨T, h, hT, h_step_6216, hbasis⟩ := h_step_38690.aux_sym_9999 g X U (fun x => (M x).toAuxStruct209) S₀ hg hU
    (fun x => ⟨(aux_sym_4336 x).1.1.1, (aux_sym_4336 x).1.1.2.2.1, h_step_26686 x, (aux_sym_4336 x).2⟩)
    (fun j w => aux_sym_3024 (Sum.inl (j, w)))
  have h_step_6366 : ∀ (l : ℕ) t, ∃ ξ, U.aux_sym_8435 ξ ∧ (∀ x ∈ U.aux_sym_124 t, ξ x = 1) ∧
      U.aux_sym_127 (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l /
        (1 + AuxNs5459.aux_sym_1914 (U.p x)) ^ 2)) < ⊤ :=
    fun l => h_step_38690.aux_sym_1575 g l X (X × ℂ × ℂ) U T Prod.fst h H hT h_step_6216
      (fun x hx => hbasis x hx (H x) (hH x))
  set b : Fin k → ℝ := fun i => (E i : ℝ) / N i with hb
  have aux_sym_8976 : ∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      c * ‖s‖ ^ (2 * (((∑ i ∈ S₀, i : ℕ) : ℝ) * b i - v i)) ≤ (H (σ i s)).det.re := by
    intro i
    refine ⟨c i, hc0 i, ?_⟩
    filter_upwards [h_step_8739 i] with s hs
    have := hs (H (σ i s)) (hH (σ i s))
    simpa [hwt, hb] using this
  have hP := h_step_38690.positive X U k β e σ r (fun x => (H x).det.re)
    (fun i => ((∑ i ∈ S₀, i : ℕ) : ℝ) * b i - v i) hU hE aux_sym_8976 h_step_6366
  refine ⟨b, v, ?_, fun i => ⟨aux_sym_10642 i, ?_, fun p => ?_⟩⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hP
    push_cast at hP ⊢
    linarith
  · have := h_step_26621 i
    simpa [hb, neg_div] using this
  · simpa [hb] using h_step_1308 i p

end aux_sym_5167.aux_sym_7962.AuxNs3697.AuxNs32
