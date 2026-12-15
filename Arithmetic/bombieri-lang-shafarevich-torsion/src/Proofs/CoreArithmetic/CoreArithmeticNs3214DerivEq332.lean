import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually

set_option autoImplicit false

noncomputable section

open Filter Topology
open scoped ContDiff

namespace ProjectiveVarieties.CoreArithmeticNs3214

namespace MatrixLinearNs90
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : ConvexMeasureNs1070 n V)

theorem deriv_eq_lem_332 {f g : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] g) : G.IsConvexMeasureEqPred148 f y = G.IsConvexMeasureEqPred148 g y := by
  simp only [ConvexMeasureNs1070.IsConvexMeasureEqPred148, ConvexMeasureNs1070.sumDef_238, ConvexMeasureNs1070.matrixLinearDef_544, core_arithmetic_eq_zero_lem_70, polynomialRingsDef_2, h.fderiv_eq]

theorem core_arithmetic_eventually_lem_72 (y : E n) : G.IsConvexMeasureEqPred148 (fun _ => 0) y = 0 := by
  simp [ConvexMeasureNs1070.IsConvexMeasureEqPred148, ConvexMeasureNs1070.sumDef_238, ConvexMeasureNs1070.matrixLinearDef_544, core_arithmetic_eq_zero_lem_70, polynomialRingsDef_2]

theorem sum_ne_zero_of_abs_lem {M : Type} [TopologicalSpace M] (c : ComplexAnalyticNs64 n M) {x : M} (hx : x ∈ c.source) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝 (c x), z ∈ c.target ∧ c.symm z ∈ U := by
  have h1 : ContinuousAt c.symm (c x) := c.continuousAt_symm (c.map_source hx)
  have h2 : U ∈ 𝓝 (c.symm (c x)) := by rwa [c.left_inv hx]
  exact (show ∀ᶠ z in 𝓝 (c x), z ∈ c.target from c.open_target.mem_nhds (c.map_source hx)).and (h1 h2)

end MatrixLinearNs90

open MatrixLinearNs90 in
theorem computable_eq_lem_228 : PolynomialRingsNs260 → IsPolynomialRingsEqPred600 → IsConvexMeasureExistsPred98 := by
  intro l hC n V _ _ _ G Z
  obtain ⟨g1, g2, -⟩ := l.G2 n V G
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := hC n Z
  have coreArithmeticDef_2204 : ∀ A B v, G.Γ B (G.Γ A v) = G.Γ (A ∘L B) v := fun A B v => by rw [g2]; rfl
  have artin_galois_eq_lem_10278 : ∀ v, G.Γ (ContinuousLinearMap.id ℝ (E n)) v = v := fun v => by rw [g1]; rfl
  have matrix_linear_le_lem_2338 : ∀ x : Z.M, IsDetLtPred (chartAt (E n) x) := fun x => (c1 _ (Z.artin_galois_prop_lem_1672 x)).1
  have b : ∀ (u : Z.M → V) x (c : ComplexAnalyticNs64 n Z.M), IsDetLtPred c → x ∈ c.source → u x = G.Γ (convexMeasureDef_260 c (c x)) (G.rep u c (c x)) := by
    intro u x c hc hx
    rw [ConvexMeasureNs1070.rep, coreArithmeticDef_2204, (matrix_linear_eq_lem_12938 c hc _ (c.map_source hx)).1, artin_galois_eq_lem_10278, c.left_inv hx]
  have t : ∀ (u : Z.M → V) x (c c' : ComplexAnalyticNs64 n Z.M), IsDetLtPred c → x ∈ c.source → IsDetLtPred c' → x ∈ c'.source →
      G.rep u c (c x) = G.Γ (mvpoly_poly_eq_lem_4 c c' (c x)) (G.rep u c' (c' x)) := by
    intro u x c c' hc hx hc' hx'
    rw [ConvexMeasureNs1070.rep, ConvexMeasureNs1070.rep, coreArithmeticDef_2204, (combinatoricsGraphDef_634 c c' hc hc' x ⟨hx, hx'⟩).2.2.1, c.left_inv hx, c'.left_inv hx']
  have matrix_linear_eq_zero_of_norm_lem_2 : ∀ (u : Z.M → V) x (c c' : ComplexAnalyticNs64 n Z.M), IsDetLtPred c → x ∈ c.source → IsDetLtPred c' → x ∈ c'.source →
      ContDiffAt ℝ ∞ (G.rep u c') (c' x) → ContDiffAt ℝ ∞ (G.rep u c) (c x) ∧
        G.IsConvexMeasureEqPred148 (G.rep u c) (c x) = G.Γ (mvpoly_poly_eq_lem_4 c c' (c x)) (G.IsConvexMeasureEqPred148 (G.rep u c') (c' x)) := by
    intro u x c c' hc hx hc' hx' h
    have e0 : (c' ∘ c.symm) (c x) = c' x := congrArg c' (c.left_inv hx)
    have e : G.rep u c =ᶠ[𝓝 (c x)] fun z => G.Γ (fderiv ℝ (c' ∘ c.symm) z) (G.rep u c' ((c' ∘ c.symm) z)) := by
      filter_upwards [sum_ne_zero_of_abs_lem c hx (c'.open_source.mem_nhds hx')] with z hz
      have := t u (c.symm z) c c' hc (c.map_target hz.1) hc' hz.2
      rw [c.right_inv hz.1] at this
      exact this
    obtain ⟨h1, h2⟩ := l.E2 n V G (G.rep u c') (c' ∘ c.symm) (c x) (combinatoricsGraphDef_634 c c' hc hc' x ⟨hx, hx'⟩).1 (by rw [e0]; exact h)
    refine ⟨h1.congr_of_eventuallyEq e, ?_⟩
    rw [deriv_eq_lem_332 G e, h2, e0]
    rfl
  have all : ∀ u : Z.M → V, (∀ x, ∃ c, IsDetLtPred c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) →
      ∀ c, IsDetLtPred c → ∀ y ∈ c.target, ContDiffAt ℝ ∞ (G.rep u c) y := by
    intro u h c hc y hy
    obtain ⟨c', hc', hx', h'⟩ := h (c.symm y)
    have := (matrix_linear_eq_zero_of_norm_lem_2 u _ c c' hc (c.map_target hy) hc' hx' h').1
    rwa [c.right_inv hy] at this
  have two : ∀ u : Z.M → V, (∀ x, ∃ c, IsDetLtPred c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep u c) (c x)) → IsConvexMeasureEventuallyPred26 (G.rep u) := by
    intro u h x
    refine ⟨chartAt (E n) x, Z.artin_galois_prop_lem_1672 x, mem_chart_source _ x, ?_⟩
    filter_upwards [sum_ne_zero_of_abs_lem _ (mem_chart_source (E n) x) univ_mem] with z hz
    exact all u h _ (matrix_linear_le_lem_2338 x) z hz.1
  have three : ∀ u : Z.M → V, IsConvexMeasureEventuallyPred26 (G.rep u) → ∀ c, IsDetLtPred c → ∀ y ∈ c.target,
      ContDiffAt ℝ ∞ (G.rep u c) y ∧ G.rep (G.convexMeasureDef_96 u) c y = G.IsConvexMeasureEqPred148 (G.rep u c) y := by
    intro u h c hc y hy
    have ha := all u fun x => by
      obtain ⟨c', h1, h2, h3⟩ := h x
      exact ⟨c', (c1 c' h1).1, h2, h3.self_of_nhds⟩
    refine ⟨ha c hc y hy, ?_⟩
    have := (matrix_linear_eq_zero_of_norm_lem_2 u (c.symm y) c _ hc (c.map_target hy) (matrix_linear_le_lem_2338 _) (mem_chart_source _ _)
      (ha _ (matrix_linear_le_lem_2338 _) _ (mem_chart_target _ _))).2
    rw [c.right_inv hy] at this
    rw [this]
    rfl
  refine ⟨fun u x => ⟨?_, fun c hc hx => ⟨b u x c hc hx, fun c' hc' hx' => t u x c c' hc hx hc' hx'⟩⟩, two,
    fun u h => ⟨two _ fun x => ⟨chartAt (E n) x, matrix_linear_le_lem_2338 x, mem_chart_source _ x, ?_⟩, three u h⟩, fun c K f hc hK hf => ?_⟩
  · rw [ConvexMeasureNs1070.rep, (c2 x).1, artin_galois_eq_lem_10278, (chartAt (E n) x).left_inv (mem_chart_source _ x)]
  · obtain ⟨h1, h2, -⟩ := l.CoreArithmeticNs3744 n V G _ _ (three u h _ (matrix_linear_le_lem_2338 x) _ (mem_chart_target _ x)).1
    refine (h1.add h2).congr_of_eventuallyEq ?_
    filter_upwards [sum_ne_zero_of_abs_lem _ (mem_chart_source (E n) x) univ_mem] with z hz
    exact (three u h _ (matrix_linear_le_lem_2338 x) z hz.1).2
  · have r : ∀ y ∈ c.target, G.rep (G.ext c f) c y = f y := by
      intro y hy
      rw [ConvexMeasureNs1070.rep, ConvexMeasureNs1070.ext, Set.indicator_of_mem (c.map_target hy), c.right_inv hy, coreArithmeticDef_2204, (matrix_linear_eq_lem_12938 c hc y hy).2.1, artin_galois_eq_lem_10278]
    have r' : ∀ x ∈ c.source, G.rep (G.ext c f) c =ᶠ[𝓝 (c x)] f := fun x hx => by
      filter_upwards [sum_ne_zero_of_abs_lem c hx univ_mem] with z hz
      exact r z hz.1
    have polynomial_rings_eq_lem_148 : IsClosed (c.symm '' K) := (hf.1.image_of_continuousOn (c.continuousOn_symm.mono hK)).isClosed
    have z : ∀ x ∉ c.source, G.rep (G.ext c f) (chartAt (E n) x) =ᶠ[𝓝 (chartAt (E n) x x)] fun _ => 0 := by
      intro x hx
      have hx' : (c.symm '' K)ᶜ ∈ 𝓝 x := polynomial_rings_eq_lem_148.isOpen_compl.mem_nhds <| by
        rintro ⟨y, hy, rfl⟩
        exact hx (c.map_target (hK hy))
      filter_upwards [sum_ne_zero_of_abs_lem _ (mem_chart_source (E n) x) hx'] with w hw
      have : G.ext c f ((chartAt (E n) x).symm w) = 0 := by
        by_cases hs : (chartAt (E n) x).symm w ∈ c.source
        · rw [ConvexMeasureNs1070.ext, Set.indicator_of_mem hs, hf.2.2 _ fun hk => hw.2 ⟨_, hk, c.left_inv hs⟩, map_zero]
        · rw [ConvexMeasureNs1070.ext, Set.indicator_of_notMem hs]
      rw [ConvexMeasureNs1070.rep, this, map_zero]
    have artin_galois_le_lem_820 : IsConvexMeasureEventuallyPred26 (G.rep (G.ext c f)) := two _ fun x => by
      by_cases hx : x ∈ c.source
      · exact ⟨c, hc, hx, hf.2.1.contDiffAt.congr_of_eventuallyEq (r' x hx)⟩
      · exact ⟨_, matrix_linear_le_lem_2338 x, mem_chart_source _ x, contDiffAt_const.congr_of_eventuallyEq (z x hx)⟩
    refine ⟨artin_galois_le_lem_820, r, funext fun x => ?_⟩
    by_cases hx : x ∈ c.source
    · rw [b (G.convexMeasureDef_96 (G.ext c f)) x c hc hx, (three _ artin_galois_le_lem_820 c hc _ (c.map_source hx)).2, deriv_eq_lem_332 G (r' x hx), ConvexMeasureNs1070.ext,
        Set.indicator_of_mem hx]
    · rw [ConvexMeasureNs1070.convexMeasureDef_96, deriv_eq_lem_332 G (z x hx), core_arithmetic_eventually_lem_72, ConvexMeasureNs1070.ext, Set.indicator_of_notMem hx]

end ProjectiveVarieties.CoreArithmeticNs3214
