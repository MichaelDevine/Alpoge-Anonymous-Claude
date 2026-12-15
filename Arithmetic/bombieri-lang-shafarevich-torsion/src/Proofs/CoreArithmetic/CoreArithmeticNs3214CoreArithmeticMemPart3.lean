import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
set_option autoImplicit false

noncomputable section
open Filter Topology

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace MatrixLinearNs1854
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : ConvexMeasureNs1070 n V} {Z₀ Z : MatrixLinearNs2890 n}

theorem core_arithmetic_mem_lem_1120 (Φ : Z₀.M ≃ₜ Z.M) (c : ComplexAnalyticNs64 n Z.M) : abs_le_of_sum_lem Φ.symm (abs_le_of_sum_lem Φ c) = c :=
  OpenPartialHomeomorph.ext _ _ (fun x => congrArg c (Φ.apply_symm_apply x)) (fun y => Φ.apply_symm_apply (c.symm y))
    (Set.ext fun x => ⟨fun h => Φ.apply_symm_apply x ▸ h.2.2, fun h => ⟨trivial, trivial, by
      show Φ (Φ.symm x) ∈ c.source
      rwa [Φ.apply_symm_apply]⟩⟩)

theorem core_arithmetic_mem_lem_2 (Φ : Z₀.M ≃ₜ Z.M) {c : ComplexAnalyticNs64 n Z.M} {x : Z₀.M} (h : Φ x ∈ c.source) : x ∈ (abs_le_of_sum_lem Φ c).source := ⟨trivial, h⟩
theorem core_arithmetic_exists_lem_32 (Φ : Z₀.M ≃ₜ Z.M) {c : ComplexAnalyticNs64 n Z.M} {y : E n} (h : y ∈ c.target) : y ∈ (abs_le_of_sum_lem Φ c).target := ⟨h, trivial⟩

theorem core_arithmetic_eq_lem_19696 (C : PolynomialRingsNs32) (K : ArtinGaloisNs80 G Z) {s s' : K.S}
    (h : ∀ x, ∃ c, IsDetLtPred c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) : s = s' :=
  K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    rw [(((C.D2 n V G Z).1 (K.ι s) x).2 c hc hx).1, (((C.D2 n V G Z).1 (K.ι s') x).2 c hc hx).1, e])

theorem core_arithmetic_eq_lem_18150 (C : PolynomialRingsNs32) (K₀ : ArtinGaloisNs80 G Z₀) {Φ : Z₀.M ≃ₜ Z.M} (hΦ : IsConvexMeasureEqPred210 Φ) {s s' : K₀.S}
    (h : ∀ c, IsDetLtPred c → ∀ y ∈ c.target, G.rep (K₀.ι s) (abs_le_of_sum_lem Φ c) y = G.rep (K₀.ι s') (abs_le_of_sum_lem Φ c) y) : s = s' :=
  core_arithmetic_eq_lem_19696 C K₀ fun x => ⟨_, hΦ (Φ x), core_arithmetic_mem_lem_2 Φ (mem_chart_source _ _),
    h _ ((C.D1 n Z).1 _ (Z.artin_galois_prop_lem_1672 (Φ x))).1 _ (mem_chart_target _ _)⟩

theorem left (C : PolynomialRingsNs32) {K₀ : ArtinGaloisNs80 G Z₀} {K : ArtinGaloisNs80 G Z} {Φ : Z₀.M ≃ₜ Z.M} (hΦ : IsConvexMeasureEqPred210 Φ) {e : K.S →L[ℂ] K₀.S}
    {e' : K₀.S →L[ℂ] K.S} (he : IsConvexMeasureMemPred8 K₀ K Φ e) (matrix_linear_eq_zero_lem_1192 : IsConvexMeasureMemPred8 K K₀ Φ.symm e') (u : K.S) : e' (e u) = u :=
  core_arithmetic_eq_lem_19696 C K fun z => by
    have hc := ((C.D1 n Z).1 _ (Z.artin_galois_prop_lem_1672 z)).1
    have h := matrix_linear_eq_zero_lem_1192 _ (hΦ z) (e u) _ (core_arithmetic_exists_lem_32 Φ (mem_chart_target (E n) z))
    rw [core_arithmetic_mem_lem_1120, he _ hc u _ (mem_chart_target (E n) z)] at h
    exact ⟨_, hc, mem_chart_source _ _, h⟩

theorem core_arithmetic_eq_lem_24108 (C : PolynomialRingsNs32) {K : ArtinGaloisNs80 G Z} {X : K.S →L[ℂ] K.S} {a : Z.M → V →L[ℂ] V} (h : K.IsCoreArithmeticPropPred12 X a) {c : ComplexAnalyticNs64 n Z.M}
    (hc : IsDetLtPred c) {y : E n} (hy : y ∈ c.target) (s : K.S) : G.rep (K.ι (X s)) c y = G.convexMeasureDef_672 a c y (G.rep (K.ι s) c y) := by
  rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
  exact (((C.MatrixLinearNs238 n V G Z).2.1 c hc y hy).1 a).2.1 _

theorem deg_ne_lem (C : PolynomialRingsNs32) (K : ArtinGaloisNs80 G Z) {c : ComplexAnalyticNs64 n Z.M} (hc : IsDetLtPred c) {y : E n} (hy : y ∈ c.target) (s : K.S) :
    G.rep (K.ι (K.P.h s)) c y = G.h (G.rep (K.ι s) c y) := by
  have h : K.IsCoreArithmeticPropPred12 K.P.h fun _ => G.h := (C.CoreArithmeticNs2762 n V G Z K).1 _
    ((C.MatrixLinearNs238 n V G Z).2.2.2.1 _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [core_arithmetic_eq_lem_24108 C h hc hy, ((C.MatrixLinearNs238 n V G Z).2.1 c hc y hy).2.2.1]

theorem abelian_heights_lt_lem_46 (C : PolynomialRingsNs32) (K : ArtinGaloisNs80 G Z) {c : ComplexAnalyticNs64 n Z.M} (hc : IsDetLtPred c) {y : E n} (hy : y ∈ c.target) (s : K.S) :
    G.rep (K.ι (K.d s)) c y = G.IsConvexMeasureEqPred148 (G.rep (K.ι s) c) y := by
  rw [K.d_eq]
  exact (((C.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c hc y hy).2

omit [FiniteDimensional ℂ V] in
theorem deriv_eq_lem_332 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.IsConvexMeasureEqPred148 f y = G.IsConvexMeasureEqPred148 f' y := by
  have e : fderiv ℝ f y = fderiv ℝ f' y := h.fderiv_eq
  simp only [ConvexMeasureNs1070.IsConvexMeasureEqPred148, ConvexMeasureNs1070.sumDef_238, ConvexMeasureNs1070.matrixLinearDef_544, core_arithmetic_eq_zero_lem_70, polynomialRingsDef_2, e]
end MatrixLinearNs1854

open MatrixLinearNs1854 in
theorem core_arithmetic_eq_lem_9362 : PolynomialRingsNs32 → IsConvexMeasureExistsPred68 → IsConvexMeasureMemPred4 := by
  intro C combinatorics_graph_eq_lem_5482 n V _ _ _ G Z K Z₀ K₀ Φ hΦ e e' he matrix_linear_eq_zero_lem_1192
  obtain ⟨h_step_hyp_48670, hb⟩ := (C.PolynomialRingsNs244 n Z₀ Z Φ).1 hΦ
  have IsMvpolyPolyCoeffNeZeroPred : ∀ u, e (e' u) = u := left C h_step_hyp_48670 matrix_linear_eq_zero_lem_1192 he
  refine ⟨⟨rfl, left C hΦ he matrix_linear_eq_zero_lem_1192, IsMvpolyPolyCoeffNeZeroPred, fun u => ?_, fun u => ?_, fun u v => ?_⟩, fun X a hX c c₀ hc hc₀ x hx hx' s => ?_⟩
  · refine core_arithmetic_eq_lem_18150 C K₀ hΦ fun c hc y hy => (he c hc _ y hy).trans ((abelian_heights_lt_lem_46 C K hc hy u).trans
      (Eq.trans ?_ (abelian_heights_lt_lem_46 C K₀ (hb c hc) (core_arithmetic_exists_lem_32 Φ hy) (e u)).symm))
    exact deriv_eq_lem_332 (eventually_of_mem (c.open_target.mem_nhds hy) fun z hz => (he c hc u z hz).symm)
  · refine core_arithmetic_eq_lem_18150 C K₀ hΦ fun c hc y hy => ?_
    rw [he c hc _ y hy, deg_ne_lem C K hc hy, deg_ne_lem C K₀ (hb c hc) (core_arithmetic_exists_lem_32 Φ hy), he c hc u y hy]
  · obtain ⟨e₁, h1, h2⟩ := combinatorics_graph_eq_lem_5482 n V G Z K Z₀ K₀ Φ hΦ
    have h3 : ∀ u, e u = e₁ u := fun u => core_arithmetic_eq_lem_18150 C K₀ hΦ fun c hc y hy => (he c hc u y hy).trans (h1 c hc u y hy).symm
    rw [h3, h3, h2]
  · have hy := c.map_source hx'
    have h1 : G.rep (K₀.ι (e (X (e' s)))) c₀ (c₀ x) =
        G.Γ (mvpoly_poly_eq_lem_4 c₀ (abs_le_of_sum_lem Φ c) (c₀ x)) (G.rep (K₀.ι (e (X (e' s)))) (abs_le_of_sum_lem Φ c) (c (Φ x))) :=
      (((C.D2 n V G Z₀).1 _ x).2 c₀ hc₀ hx).2 _ (hb c hc) (core_arithmetic_mem_lem_2 Φ hx')
    have h2 : G.rep (K₀.ι s) (abs_le_of_sum_lem Φ c) (c (Φ x)) = G.Γ (mvpoly_poly_eq_lem_4 (abs_le_of_sum_lem Φ c) c₀ (c (Φ x))) (G.rep (K₀.ι s) c₀ (c₀ x)) :=
      (((C.D2 n V G Z₀).1 _ x).2 _ (hb c hc) (core_arithmetic_mem_lem_2 Φ hx')).2 c₀ hc₀ hx
    rw [he c hc _ _ hy, core_arithmetic_eq_lem_24108 C hX hc hy, ← he c hc (e' s) _ hy, IsMvpolyPolyCoeffNeZeroPred, h2] at h1
    exact h1

end ProjectiveVarieties.CoreArithmeticNs3214
