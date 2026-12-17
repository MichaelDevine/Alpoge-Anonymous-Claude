import Proofs.Measure.MeasurableMeasureIntegral20

set_option autoImplicit false

noncomputable section

open Filter Topology
open scoped ContDiff

namespace aux_sym_7646.aux_sym_8701

namespace AuxNs261
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : AuxNs3443 n V)

theorem eq_of_nhds_lem_3 {f g : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] g) : G.aux_sym_6275 f y = G.aux_sym_6275 g y := by
  simp only [AuxNs3443.aux_sym_6275, AuxNs3443.sumDef_89, AuxNs3443.auxDef_4781, aux_sym_874, aux_decl_11, h.fderiv_eq]

theorem aux_lem_15152 (y : E n) : G.aux_sym_6275 (fun _ => 0) y = 0 := by
  simp [AuxNs3443.aux_sym_6275, AuxNs3443.sumDef_89, AuxNs3443.auxDef_4781, aux_sym_874, aux_decl_11]

theorem aux_sym_3679 {M : Type} [TopologicalSpace M] (c : AuxStruct121 n M) {x : M} (hx : x ∈ c.source) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝 (c x), z ∈ c.target ∧ c.symm z ∈ U := by
  have h1 : ContinuousAt c.symm (c x) := c.continuousAt_symm (c.map_source hx)
  have h2 : U ∈ 𝓝 (c.symm (c x)) := by rwa [c.left_inv hx]
  exact (show ∀ᶠ z in 𝓝 (c x), z ∈ c.target from c.open_target.mem_nhds (c.map_source hx)).and (h1 h2)

end AuxNs261

open AuxNs261 in
theorem aux_lem_4763 : AuxStruct51 → auxDef_5440 → auxDef_8623 := by
  intro l hC n V _ _ _ G Z
  obtain ⟨g1, g2, -⟩ := l.G2 n V G
  obtain ⟨c1, c2, aux_sym_10146, aux_sym_10046, -⟩ := hC n Z
  have aux_sym_8244 : ∀ A B v, G.Γ B (G.Γ A v) = G.Γ (A ∘L B) v := fun A B v => by rw [g2]; rfl
  have aux_sym_10718 : ∀ v, G.Γ (ContinuousLinearMap.id ℝ (E n)) v = v := fun v => by rw [g1]; rfl
  have aux_sym_10448 : ∀ x : Z.M, detDef_3 (chartAt (E n) x) := fun x => (c1 _ (Z.aux_sym_5811 x)).1
  have b : ∀ (u : Z.M → V) x (c : AuxStruct121 n Z.M), detDef_3 c → x ∈ c.source → u x = G.Γ (auxDef_3953 c (c x)) (G.rep u c (c x)) := by
    intro u x c hc hx
    rw [AuxNs3443.rep, aux_sym_8244, (aux_sym_10146 c hc _ (c.map_source hx)).1, aux_sym_10718, c.left_inv hx]
  have t : ∀ (u : Z.M → V) x (c c' : AuxStruct121 n Z.M), detDef_3 c → x ∈ c.source → detDef_3 c' → x ∈ c'.source →
      G.rep u c (c x) = G.Γ (aux_sym_79 c c' (c x)) (G.rep u c' (c' x)) := by
    intro u x c c' hc hx hc' hx'
    rw [AuxNs3443.rep, AuxNs3443.rep, aux_sym_8244, (aux_sym_10046 c c' hc hc' x ⟨hx, hx'⟩).2.2.1, c.left_inv hx, c'.left_inv hx']
  have aux_sym_6746 : ∀ (u : Z.M → V) x (c c' : AuxStruct121 n Z.M), detDef_3 c → x ∈ c.source → detDef_3 c' → x ∈ c'.source →
      ContDiffAt ℝ ∞ (G.rep u c') (c' x) → ContDiffAt ℝ ∞ (G.rep u c) (c x) ∧
        G.aux_sym_6275 (G.rep u c) (c x) = G.Γ (aux_sym_79 c c' (c x)) (G.aux_sym_6275 (G.rep u c') (c' x)) := by
    intro u x c c' hc hx hc' hx' h
    have e0 : (c' ∘ c.symm) (c x) = c' x := congrArg c' (c.left_inv hx)
    have e : G.rep u c =ᶠ[𝓝 (c x)] fun z => G.Γ (fderiv ℝ (c' ∘ c.symm) z) (G.rep u c' ((c' ∘ c.symm) z)) := by
      filter_upwards [aux_sym_3679 c hx (c'.open_source.mem_nhds hx')] with z hz
      have := t u (c.symm z) c c' hc (c.map_target hz.1) hc' hz.2
      rw [c.right_inv hz.1] at this
      exact this
    obtain ⟨h1, h2⟩ := l.E2 n V G (G.rep u c') (c' ∘ c.symm) (c x) (aux_sym_10046 c c' hc hc' x ⟨hx, hx'⟩).1 (by rw [e0]; exact h)
    refine ⟨h1.congr_of_eventuallyEq e, ?_⟩
    rw [eq_of_nhds_lem_3 G e, h2, e0]
    rfl
  have all : ∀ u : Z.M → V, (∀ x, ∃ c, detDef_3 c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) →
      ∀ c, detDef_3 c → ∀ y ∈ c.target, ContDiffAt ℝ ∞ (G.rep u c) y := by
    intro u h c hc y hy
    obtain ⟨c', hc', hx', h'⟩ := h (c.symm y)
    have := (aux_sym_6746 u _ c c' hc (c.map_target hy) hc' hx' h').1
    rwa [c.right_inv hy] at this
  have two : ∀ u : Z.M → V, (∀ x, ∃ c, detDef_3 c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) → eventuallyNhdsNormDef (G.rep u) := by
    intro u h x
    refine ⟨chartAt (E n) x, Z.aux_sym_5811 x, mem_chart_source _ x, ?_⟩
    filter_upwards [aux_sym_3679 _ (mem_chart_source (E n) x) univ_mem] with z hz
    exact all u h _ (aux_sym_10448 x) z hz.1
  have three : ∀ u : Z.M → V, eventuallyNhdsNormDef (G.rep u) → ∀ c, detDef_3 c → ∀ y ∈ c.target,
      ContDiffAt ℝ ∞ (G.rep u c) y ∧ G.rep (G.aux_sym_1133 u) c y = G.aux_sym_6275 (G.rep u c) y := by
    intro u h c hc y hy
    have ha := all u fun x => by
      obtain ⟨c', h1, h2, h3⟩ := h x
      exact ⟨c', (c1 c' h1).1, h2, h3.self_of_nhds⟩
    refine ⟨ha c hc y hy, ?_⟩
    have := (aux_sym_6746 u (c.symm y) c _ hc (c.map_target hy) (aux_sym_10448 _) (mem_chart_source _ _)
      (ha _ (aux_sym_10448 _) _ (mem_chart_target _ _))).2
    rw [c.right_inv hy] at this
    rw [this]
    rfl
  refine ⟨fun u x => ⟨?_, fun c hc hx => ⟨b u x c hc hx, fun c' hc' hx' => t u x c c' hc hx hc' hx'⟩⟩, two,
    fun u h => ⟨two _ fun x => ⟨chartAt (E n) x, aux_sym_10448 x, mem_chart_source _ x, ?_⟩, three u h⟩, fun c K f hc hK hf => ?_⟩
  · rw [AuxNs3443.rep, (c2 x).1, aux_sym_10718, (chartAt (E n) x).left_inv (mem_chart_source _ x)]
  · obtain ⟨h1, h2, -⟩ := l.aux_sym_10280 n V G _ _ (three u h _ (aux_sym_10448 x) _ (mem_chart_target _ x)).1
    refine (h1.add h2).congr_of_eventuallyEq ?_
    filter_upwards [aux_sym_3679 _ (mem_chart_source (E n) x) univ_mem] with z hz
    exact (three u h _ (aux_sym_10448 x) z hz.1).2
  · have r : ∀ y ∈ c.target, G.rep (G.ext c f) c y = f y := by
      intro y hy
      rw [AuxNs3443.rep, AuxNs3443.ext, Set.indicator_of_mem (c.map_target hy), c.right_inv hy, aux_sym_8244, (aux_sym_10146 c hc y hy).2.1, aux_sym_10718]
    have r' : ∀ x ∈ c.source, G.rep (G.ext c f) c =ᶠ[𝓝 (c x)] f := fun x hx => by
      filter_upwards [aux_sym_3679 c hx univ_mem] with z hz
      exact r z hz.1
    have aux_sym_446 : IsClosed (c.symm '' K) := (hf.1.image_of_continuousOn (c.continuousOn_symm.mono hK)).isClosed
    have z : ∀ x ∉ c.source, G.rep (G.ext c f) (chartAt (E n) x) =ᶠ[𝓝 (chartAt (E n) x x)] fun _ => 0 := by
      intro x hx
      have hx' : (c.symm '' K)ᶜ ∈ 𝓝 x := aux_sym_446.isOpen_compl.mem_nhds <| by
        rintro ⟨y, hy, rfl⟩
        exact hx (c.map_target (hK hy))
      filter_upwards [aux_sym_3679 _ (mem_chart_source (E n) x) hx'] with w hw
      have : G.ext c f ((chartAt (E n) x).symm w) = 0 := by
        by_cases hs : (chartAt (E n) x).symm w ∈ c.source
        · rw [AuxNs3443.ext, Set.indicator_of_mem hs, hf.2.2 _ fun hk => hw.2 ⟨_, hk, c.left_inv hs⟩, map_zero]
        · rw [AuxNs3443.ext, Set.indicator_of_notMem hs]
      rw [AuxNs3443.rep, this, map_zero]
    have aux_sym_2767 : eventuallyNhdsNormDef (G.rep (G.ext c f)) := two _ fun x => by
      by_cases hx : x ∈ c.source
      · exact ⟨c, hc, hx, hf.2.1.contDiffAt.congr_of_eventuallyEq (r' x hx)⟩
      · exact ⟨_, aux_sym_10448 x, mem_chart_source _ x, contDiffAt_const.congr_of_eventuallyEq (z x hx)⟩
    refine ⟨aux_sym_2767, r, funext fun x => ?_⟩
    by_cases hx : x ∈ c.source
    · rw [b (G.aux_sym_1133 (G.ext c f)) x c hc hx, (three _ aux_sym_2767 c hc _ (c.map_source hx)).2, eq_of_nhds_lem_3 G (r' x hx), AuxNs3443.ext,
        Set.indicator_of_mem hx]
    · rw [AuxNs3443.aux_sym_1133, eq_of_nhds_lem_3 G (z x hx), aux_lem_15152, AuxNs3443.ext, Set.indicator_of_notMem hx]

end aux_sym_7646.aux_sym_8701
