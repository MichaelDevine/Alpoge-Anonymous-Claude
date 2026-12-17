import Proofs.Measure.MeasurableMeasureIntegral20
set_option autoImplicit false

noncomputable section
open Filter Topology

namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_7320
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : AuxNs3443 n V} {Z₀ Z : AuxNs6851 n}

theorem aux_eq_lem_13821 (Φ : Z₀.M ≃ₜ Z.M) (c : AuxStruct121 n Z.M) : aux_decl_16 Φ.symm (aux_decl_16 Φ c) = c :=
  OpenPartialHomeomorph.ext _ _ (fun x => congrArg c (Φ.apply_symm_apply x)) (fun y => Φ.apply_symm_apply (c.symm y))
    (Set.ext fun x => ⟨fun h => Φ.apply_symm_apply x ▸ h.2.2, fun h => ⟨trivial, trivial, by
      show Φ (Φ.symm x) ∈ c.source
      rwa [Φ.apply_symm_apply]⟩⟩)

theorem aux_decl_34 (Φ : Z₀.M ≃ₜ Z.M) {c : AuxStruct121 n Z.M} {x : Z₀.M} (h : Φ x ∈ c.source) : x ∈ (aux_decl_16 Φ c).source := ⟨trivial, h⟩
theorem aux_decl_344 (Φ : Z₀.M ≃ₜ Z.M) {c : AuxStruct121 n Z.M} {y : E n} (h : y ∈ c.target) : y ∈ (aux_decl_16 Φ c).target := ⟨h, trivial⟩

theorem aux_eq_lem_12695 (C : AuxStruct12) (K : AuxNs400 G Z) {s s' : K.S}
    (h : ∀ x, ∃ c, detDef_3 c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) : s = s' :=
  K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    rw [(((C.D2 n V G Z).1 (K.ι s) x).2 c hc hx).1, (((C.D2 n V G Z).1 (K.ι s') x).2 c hc hx).1, e])

theorem aux_eq_lem_11727 (C : AuxStruct12) (K₀ : AuxNs400 G Z₀) {Φ : Z₀.M ≃ₜ Z.M} (hΦ : auxDef_11905 Φ) {s s' : K₀.S}
    (h : ∀ c, detDef_3 c → ∀ y ∈ c.target, G.rep (K₀.ι s) (aux_decl_16 Φ c) y = G.rep (K₀.ι s') (aux_decl_16 Φ c) y) : s = s' :=
  aux_eq_lem_12695 C K₀ fun x => ⟨_, hΦ (Φ x), aux_decl_34 Φ (mem_chart_source _ _),
    h _ ((C.D1 n Z).1 _ (Z.aux_sym_5811 (Φ x))).1 _ (mem_chart_target _ _)⟩

theorem left (C : AuxStruct12) {K₀ : AuxNs400 G Z₀} {K : AuxNs400 G Z} {Φ : Z₀.M ≃ₜ Z.M} (hΦ : auxDef_11905 Φ) {e : K.S →L[ℂ] K₀.S}
    {e' : K₀.S →L[ℂ] K.S} (he : auxDef_10329 K₀ K Φ e) (aux_sym_7719 : auxDef_10329 K K₀ Φ.symm e') (u : K.S) : e' (e u) = u :=
  aux_eq_lem_12695 C K fun z => by
    have hc := ((C.D1 n Z).1 _ (Z.aux_sym_5811 z)).1
    have h := aux_sym_7719 _ (hΦ z) (e u) _ (aux_decl_344 Φ (mem_chart_target (E n) z))
    rw [aux_eq_lem_13821, he _ hc u _ (mem_chart_target (E n) z)] at h
    exact ⟨_, hc, mem_chart_source _ _, h⟩

theorem aux_sym_10310 (C : AuxStruct12) {K : AuxNs400 G Z} {X : K.S →L[ℂ] K.S} {a : Z.M → V →L[ℂ] V} (h : K.aux_decl_536 X a) {c : AuxStruct121 n Z.M}
    (hc : detDef_3 c) {y : E n} (hy : y ∈ c.target) (s : K.S) : G.rep (K.ι (X s)) c y = G.complexDef_488 a c y (G.rep (K.ι s) c y) := by
  rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
  exact (((C.aux_sym_753 n V G Z).2.1 c hc y hy).1 a).2.1 _

theorem aux_sym_377 (C : AuxStruct12) (K : AuxNs400 G Z) {c : AuxStruct121 n Z.M} (hc : detDef_3 c) {y : E n} (hy : y ∈ c.target) (s : K.S) :
    G.rep (K.ι (K.P.h s)) c y = G.h (G.rep (K.ι s) c y) := by
  have h : K.aux_decl_536 K.P.h fun _ => G.h := (C.AuxNs4719 n V G Z K).1 _
    ((C.aux_sym_753 n V G Z).2.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [aux_sym_10310 C h hc hy, ((C.aux_sym_753 n V G Z).2.1 c hc y hy).2.2.1]

theorem aux_sym_3635 (C : AuxStruct12) (K : AuxNs400 G Z) {c : AuxStruct121 n Z.M} (hc : detDef_3 c) {y : E n} (hy : y ∈ c.target) (s : K.S) :
    G.rep (K.ι (K.d s)) c y = G.aux_sym_6275 (G.rep (K.ι s) c) y := by
  rw [K.d_eq]
  exact (((C.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c hc y hy).2

omit [FiniteDimensional ℂ V] in
theorem eq_of_nhds_lem_3 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.aux_sym_6275 f y = G.aux_sym_6275 f' y := by
  have e : fderiv ℝ f y = fderiv ℝ f' y := h.fderiv_eq
  simp only [AuxNs3443.aux_sym_6275, AuxNs3443.sumDef_89, AuxNs3443.auxDef_4781, aux_sym_874, aux_decl_11, e]
end aux_sym_7320

open aux_sym_7320 in
theorem aux_lem_12103 : AuxStruct12 → auxDef_6483 → auxDef_3063 := by
  intro C aux_sym_9551 n V _ _ _ G Z K Z₀ K₀ Φ hΦ e e' he aux_sym_7719
  obtain ⟨h_step_43071, hb⟩ := (C.aux_sym_918 n Z₀ Z Φ).1 hΦ
  have aux_sym_638 : ∀ u, e (e' u) = u := left C h_step_43071 aux_sym_7719 he
  refine ⟨⟨rfl, left C hΦ he aux_sym_7719, aux_sym_638, fun u => ?_, fun u => ?_, fun u v => ?_⟩, fun X a hX c c₀ hc hc₀ x hx hx' s => ?_⟩
  · refine aux_eq_lem_11727 C K₀ hΦ fun c hc y hy => (he c hc _ y hy).trans ((aux_sym_3635 C K hc hy u).trans
      (Eq.trans ?_ (aux_sym_3635 C K₀ (hb c hc) (aux_decl_344 Φ hy) (e u)).symm))
    exact eq_of_nhds_lem_3 (eventually_of_mem (c.open_target.mem_nhds hy) fun z hz => (he c hc u z hz).symm)
  · refine aux_eq_lem_11727 C K₀ hΦ fun c hc y hy => ?_
    rw [he c hc _ y hy, aux_sym_377 C K hc hy, aux_sym_377 C K₀ (hb c hc) (aux_decl_344 Φ hy), he c hc u y hy]
  · obtain ⟨e₁, h1, h2⟩ := aux_sym_9551 n V G Z K Z₀ K₀ Φ hΦ
    have h3 : ∀ u, e u = e₁ u := fun u => aux_eq_lem_11727 C K₀ hΦ fun c hc y hy => (he c hc u y hy).trans (h1 c hc u y hy).symm
    rw [h3, h3, h2]
  · have hy := c.map_source hx'
    have h1 : G.rep (K₀.ι (e (X (e' s)))) c₀ (c₀ x) =
        G.Γ (aux_sym_79 c₀ (aux_decl_16 Φ c) (c₀ x)) (G.rep (K₀.ι (e (X (e' s)))) (aux_decl_16 Φ c) (c (Φ x))) :=
      (((C.D2 n V G Z₀).1 _ x).2 c₀ hc₀ hx).2 _ (hb c hc) (aux_decl_34 Φ hx')
    have h2 : G.rep (K₀.ι s) (aux_decl_16 Φ c) (c (Φ x)) = G.Γ (aux_sym_79 (aux_decl_16 Φ c) c₀ (c (Φ x))) (G.rep (K₀.ι s) c₀ (c₀ x)) :=
      (((C.D2 n V G Z₀).1 _ x).2 _ (hb c hc) (aux_decl_34 Φ hx')).2 c₀ hc₀ hx
    rw [he c hc _ _ hy, aux_sym_10310 C hX hc hy, ← he c hc (e' s) _ hy, aux_sym_638, h2] at h1
    exact h1

end aux_sym_7646.aux_sym_8701
