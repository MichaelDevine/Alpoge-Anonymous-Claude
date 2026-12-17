import Proofs.Measure.MeasurableMeasureIntegral20
import Proofs.Matrix.MatrixTraceComplexEq
set_option autoImplicit false

noncomputable section
open Filter Topology

namespace aux_sym_7646.aux_sym_8701
namespace AuxNs2517
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : AuxNs3443 n V} {Z₀ Z : AuxNs6851 n} {K₀ : AuxNs400 G Z₀} {K : AuxNs400 G Z}
  {Φ : Z₀.M ≃ₜ Z.M}

theorem aux_lem_4 (d2 : auxDef_8623) (d3 : complexContinuousDef_5) {e : K.S →L[ℂ] K₀.S} {e' : K₀.S →L[ℂ] K.S} (he : auxDef_10329 K₀ K Φ e) (r : ∀ u, e (e' u) = u)
    {X : K.S →L[ℂ] K.S} {X₀ : K₀.S →L[ℂ] K₀.S} {a : Z.M → V →L[ℂ] V} {a₀ : Z₀.M → V →L[ℂ] V} (hX : K.aux_decl_536 X a) (h_step_36059 : K₀.aux_decl_536 X₀ a₀)
    (h : ∀ x, ∃ c : AuxStruct121 n Z.M, detDef_3 c ∧ detDef_3 (aux_decl_16 Φ c) ∧ Φ x ∈ c.source ∧ G.complexDef_488 a c (c (Φ x)) = G.complexDef_488 a₀ (aux_decl_16 Φ c) (c (Φ x))) :
    aux_decl_454 e e' X = X₀ := by
  have key : ∀ s, e (X s) = X₀ (e s) := fun s => K₀.inj (funext fun x => by
    obtain ⟨c, sc, aux_sym_6682, m, q⟩ := h x
    have m₀ : x ∈ (aux_decl_16 Φ c).source := ⟨trivial, m⟩
    have t : c (Φ x) ∈ c.target := c.map_source m
    have t₀ : c (Φ x) ∈ (aux_decl_16 Φ c).target := (aux_decl_16 Φ c).map_source m₀
    have e1 : G.rep (K.ι (X s)) c (c (Φ x)) = G.complexDef_488 a c (c (Φ x)) (G.rep (K.ι s) c (c (Φ x))) := by
      rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (hX s)]
      exact (((d3 n V G Z).2.1 c sc _ t).1 a).2.1 (K.ι s)
    have e2 : G.rep (K₀.ι (X₀ (e s))) (aux_decl_16 Φ c) (c (Φ x)) = G.complexDef_488 a₀ (aux_decl_16 Φ c) (c (Φ x)) (G.rep (K₀.ι (e s)) (aux_decl_16 Φ c) (c (Φ x))) := by
      rw [show K₀.ι (X₀ (e s)) = fun x => a₀ x (K₀.ι (e s) x) from funext (h_step_36059 (e s))]
      exact (((d3 n V G Z₀).2.1 _ aux_sym_6682 _ t₀).1 a₀).2.1 (K₀.ι (e s))
    have aux_sym_7858 : G.rep (K₀.ι (e (X s))) (aux_decl_16 Φ c) (c (Φ x)) = G.rep (K₀.ι (X₀ (e s))) (aux_decl_16 Φ c) (c (Φ x)) := by
      rw [he c sc (X s) _ t, e1, e2, he c sc s _ t, q]
    have aux_sym_3055 := (((d2 n V G Z₀).1 (K₀.ι (e (X s))) x).2 _ aux_sym_6682 m₀).1
    have aux_sym_2416 := (((d2 n V G Z₀).1 (K₀.ι (X₀ (e s))) x).2 _ aux_sym_6682 m₀).1
    have aux_sym_9490 := congrArg (G.Γ (auxDef_3953 (aux_decl_16 Φ c) (c (Φ x)))) aux_sym_7858
    exact aux_sym_3055.trans (aux_sym_9490.trans aux_sym_2416.symm))
  exact ContinuousLinearMap.ext fun u => (key (e' u)).trans (congrArg X₀ (r u))

end AuxNs2517

theorem aux_lem_19122 : AuxStruct228 → normDef_29 := by
  intro H n V _ _ _ G Z K Z₀ K₀ Φ aux_sym_10597 sc
  obtain ⟨aux_sym_3724, aux_sym_5811⟩ := (H.aux_sym_918 n Z₀ Z Φ).2 aux_sym_10597
  obtain ⟨df', -⟩ := (H.aux_sym_918 n Z₀ Z Φ).1 aux_sym_3724
  obtain ⟨e, he, -⟩ := H.aux_sym_3199 n V G Z K Z₀ K₀ Φ aux_sym_3724
  obtain ⟨e', aux_sym_7719, -⟩ := H.aux_sym_3199 n V G Z₀ K₀ Z K Φ.symm df'
  have iso := (H.aux_sym_7320 n V G Z K Z₀ K₀ Φ aux_sym_3724 e e' he aux_sym_7719).1
  have aux_sym_9136 := H.aux_sym_2948 n V G Z K Z₀ K₀ Φ aux_sym_3724 e e' he aux_sym_7719 sc
  obtain ⟨p, b', f'⟩ := (H.aux_sym_3143 n V G Z).2 K
  obtain ⟨p₀, h_step_31255, f₀'⟩ := (H.aux_sym_3143 n V G Z₀).2 K₀
  have aux_sym_10448 : ∀ (Z : AuxNs6851 n) (c : AuxStruct121 n Z.M), complexDerivDef_28 c → detDef_3 c := fun Z c h => ((H.D1 n Z).1 c h).1
  have aux_sym_5446 : ∀ (Z : AuxNs6851 n) (K : AuxNs400 G Z), K.aux_decl_536 K.P.N fun _ => G.N := fun Z K =>
    (H.AuxNs4719 n V G Z K).1 (fun _ => G.N) ((H.aux_sym_753 n V G Z).2.2.2.1 (fun _ => G.N) (List.Mem.head _))
  have cN : aux_decl_454 e e' K.P.N = K₀.P.N := AuxNs2517.aux_lem_4 H.D2 H.aux_sym_753 he iso.right (aux_sym_5446 Z K) (aux_sym_5446 Z₀ K₀) fun x => by
    obtain ⟨c, hc, m⟩ : ∃ c : AuxStruct121 n Z.M, complexDerivDef_28 c ∧ Φ x ∈ c.source := ⟨_, Z.aux_sym_5811 (Φ x), mem_chart_source _ _⟩
    have m₀ : x ∈ (aux_decl_16 Φ c).source := ⟨trivial, m⟩
    have t₀ : c (Φ x) ∈ (aux_decl_16 Φ c).target := (aux_decl_16 Φ c).map_source m₀
    exact ⟨c, aux_sym_10448 Z c hc, aux_sym_10448 Z₀ _ (aux_sym_5811 c hc), m, ((H.aux_sym_753 n V G Z).2.2.1 c hc _ (c.map_source m)).2.2.1.trans
      ((H.aux_sym_753 n V G Z₀).2.2.1 _ (aux_sym_5811 c hc) _ t₀).2.2.1.symm⟩
  refine ⟨(H.aux_sym_5200 K.S K.P K₀.S K₀.P e e' _ _ b' h_step_31255 p p₀ iso f' f₀').1, fun r r₀ b b₀ f f₀ μ μ₀ h => ?_⟩
  obtain ⟨-, -, inv, -⟩ := H.aux_sym_5200 K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀
  obtain ⟨-, c2, -, aux_sym_10046⟩ := H.aux_sym_5329 K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀ cN
  obtain rfl : r = r₀ := (H.aux_sym_5200 K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀).1
  have k : auxDef_9328 μ := fun z => by
    obtain ⟨c, W, a, -⟩ := h (Φ.symm z)
    rw [Φ.apply_symm_apply] at a
    exact ⟨c, W, a⟩
  have k₀ : auxDef_9328 μ₀ := fun x => by
    obtain ⟨c, W, -, a⟩ := h x
    exact ⟨_, W, a⟩
  obtain ⟨a1, -, a3, -⟩ := H.K1 n V G Z K μ k
  have aux_sym_3549 : aux_decl_454 e e' (K.aux_sym_1211 μ) = K₀.aux_sym_1211 μ₀ := AuxNs2517.aux_lem_4 H.D2 H.aux_sym_753 he iso.right a1 (H.K1 n V G Z₀ K₀ μ₀ k₀).1 fun x => by
    obtain ⟨c, W, ⟨h1, h2, h3⟩, g1, g2, aux_sym_8244⟩ := h x
    refine ⟨c, aux_sym_10448 Z c h1, aux_sym_10448 Z₀ _ g1, h2, ?_⟩
    have u0 : aux_sym_19 (auxDef_3530 μ₀ (aux_decl_16 Φ c) (c (Φ x))) = aux_sym_19 (fderiv ℝ W (c (Φ x))) := aux_sym_8244.self_of_nhds.2
    have u := h3.self_of_nhds.2.trans u0.symm
    have t₀ : c (Φ x) ∈ (aux_decl_16 Φ c).target := (aux_decl_16 Φ c).map_source g2
    rw [(((H.aux_sym_753 n V G Z).2.2.1 c h1 _ (c.map_source h2)).2.2.2.2.2.2.1 μ).1, (((H.aux_sym_753 n V G Z₀).2.2.1 _ g1 _ t₀).2.2.2.2.2.2.1 μ₀).1]
    unfold AuxNs3443.aux_sym_1211
    rw [u]
  have aux_sym_4544 := c2 _ a3
  rw [aux_sym_10046 aux_sym_9136] at inv aux_sym_4544
  have q := AuxNs2517.aux_decl_513 (auxDef_10385 b (K.aux_sym_1211 μ)) inv
  rw [aux_sym_4544, aux_sym_3549] at q
  have v1 := ((H.M0 _).2 (auxDef_10385 b (K.aux_sym_1211 μ)) (auxDef_10385 b (K.aux_sym_1211 μ))).1
  have v2 := ((H.M0 _).2 (auxDef_10385 b₀ (K₀.aux_sym_1211 μ₀)) (auxDef_10385 b₀ (K₀.aux_sym_1211 μ₀))).1
  exact AuxNs2517.norm_eq_of_complex_inner_prod_lem (v1.trans (q.symm.trans v2.symm))

end aux_sym_7646.aux_sym_8701
