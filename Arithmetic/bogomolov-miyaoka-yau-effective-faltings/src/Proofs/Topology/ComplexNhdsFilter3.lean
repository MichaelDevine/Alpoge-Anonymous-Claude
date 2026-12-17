import Proofs.General.AuxLemmas812

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.AuxNs896
open _root_.aux_sym_5167.aux_sym_7962.Order

private theorem aux_lem_6076 {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] {π : Z → X} {Ω Ω' : Set X} (h : AuxNs186 G π Ω) (h_step_54887 : Ω' ⊆ Ω) : AuxNs186 G π Ω' where
  covering := h.covering.mono h_step_54887
  cont := h.cont
  inv := h.inv
  surj x hx := h.surj x (h_step_54887 hx)
  trans z z' hz h_step_45611 := h.trans z z' (h_step_54887 hz) h_step_45611

private theorem complex_nhds_ne_lem_2 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    IsOpen (complexNormDef_42 e r) ∧ complexNormDef_42 e r ∈ 𝓝[≠] (0 : ℂ) := by
  have hc : Continuous fun s : ℂ => ‖s‖ ^ e := continuous_norm.pow e
  refine ⟨isOpen_ne.inter (isOpen_lt hc continuous_const), inter_mem_nhdsWithin _ ?_⟩
  exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by simpa [zero_pow he.ne'] using hr))

private theorem of_complex_option_lem_5 (β : Option ℂ) (e : ℕ) : MeromorphicAt (complexOptionDef_17 β e) 0 := by
  cases β with
  | none => exact ((MeromorphicAt.id 0).pow e).inv
  | some b => exact (analyticAt_const.add ((analyticAt_id).pow e)).meromorphicAt

private theorem of_complex_option_lem_6 {X : Type} [TopologicalSpace X] {C C' : aux_sym_2191 X 1} (hp : C'.p = C.p)
    (h_step_54887 : C'.Ω ⊆ C.Ω) {k : ℕ} {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (h_step_13132 : C'.mvpolyComplexContinuousDef β e σ r) (i : Fin k) : C.auxDef_9398 (σ i) := by
  obtain ⟨hr, -, hi, -⟩ := h_step_13132
  obtain ⟨he, -, hcont, hmaps⟩ := hi i
  obtain ⟨hopen, hmem⟩ := complex_nhds_ne_lem_2 he hr
  refine ⟨?_, fun j => ?_⟩
  · filter_upwards [hmem] with t ht
    exact ⟨hcont.continuousAt (hopen.mem_nhds ht), h_step_54887 (hmaps t ht).1⟩
  · rw [Subsingleton.elim j 0]
    refine (of_complex_option_lem_5 (β i) (e i)).congr ?_
    filter_upwards [hmem] with t ht
    rw [← hp]
    exact ((hmaps t ht).2).symm

theorem aux_lem_18540 : auxDef_14204 := by
  intro aux_sym_8186 aux_sym_7423 shrink aux_sym_4318 X Z G T _ _ _ _ _ _ C π c s ψ L hC h_step_16802 h_step_11964 hc hψ hL hs h_step_18833 h_step_38998
  have hB : {t | ¬complexDef_156 C π s (aux_sym_283 t)}.Finite := aux_sym_7423 X Z G C π s L hC h_step_16802 hL hs h_step_18833
  obtain ⟨Δ', aux_sym_2720, -, h_step_6903⟩ := shrink X C _ hC hB
  set C' : aux_sym_2191 X 1 := ⟨{x ∈ C.Ω | C.p x 0 ∉ {t | ¬complexDef_156 C π s (aux_sym_283 t)}}, C.p, Δ'⟩
  have hsub : C'.Ω ⊆ C.Ω := fun x hx => hx.1
  obtain ⟨hL', h_step_13698⟩ := h_step_6903 L hL
  obtain ⟨hψ', h_step_8533⟩ := h_step_6903 ψ hψ
  have hcont : ∀ φ, C'.AuxNs627 φ → ContinuousOn φ C'.Ω := fun φ hφ =>
    ((aux_sym_8186.aux_sym_11016 1 X C' aux_sym_2720).2.2.2.2.2.2.2.2 φ hφ).1
  have h_step_15124 : aux_decl_860 G C' π c s L := by
    refine ⟨aux_sym_2720, aux_lem_6076 h_step_16802 hsub, h_step_11964, hc, ?_, hcont L hL', ?_⟩
    · exact ⟨fun O σ hσ => hs.1 O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨hsub (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩,
        hs.2.imp fun K hK x hx => hK x (hsub hx)⟩
    · intro ξ x hx
      have hA : complexDef_156 C π s (aux_sym_283 (C.p x 0)) := by
        by_contra h
        exact hx.1.2 h
      have aux_sym_2202 : C.p x = aux_sym_283 (C.p x 0) := funext fun i => by rw [Subsingleton.elim i 0]; rfl
      exact hA x ⟨hx.1.1, aux_sym_2202⟩
  obtain ⟨k, β, e, σ, r₀, h_step_13132⟩ := aux_sym_8186.aux_sym_1207 X C' aux_sym_2720
  have hE := aux_sym_8186.fld_1389 X C' k β e σ r₀ aux_sym_2720 h_step_13132
  choose a ha using fun i => hE.2.2.2.1 ψ i hψ'
  have h_step_28093 : ∀ i, AuxNs1947 G π (σ i) (AuxNs3684 c (-a i)) := fun i =>
    h_step_38998 (σ i) (a i) (of_complex_option_lem_6 (C := C) (C' := C') rfl hsub h_step_13132 i) (ha i)
  have h_step_45619 : C'.auxDef_8461 L (C'.aux_sym_327 L) := ((aux_sym_8186.degree X C' aux_sym_2720).2.2.2.2 L hL').1
  have hbound := aux_sym_4318 X Z G T C' π c s L (C'.aux_sym_327 L) k β e σ r₀ (fun i => -a i) h_step_15124 h_step_45619 h_step_13132 h_step_28093
  have h_step_6487 : C'.aux_sym_327 ψ = -∑ i, a i :=
    (aux_sym_8186.degree X C' aux_sym_2720).1 _ _ (hE.2.2.2.2.1 ψ a (hcont _ hψ') ha)
  rw [← h_step_8533, ← h_step_13698, h_step_6487]
  have hle := le_abs_self (∑ i, -a i)
  rw [Finset.sum_neg_distrib] at hle hbound
  linarith

end aux_sym_5167.aux_sym_7962.AuxNs896
