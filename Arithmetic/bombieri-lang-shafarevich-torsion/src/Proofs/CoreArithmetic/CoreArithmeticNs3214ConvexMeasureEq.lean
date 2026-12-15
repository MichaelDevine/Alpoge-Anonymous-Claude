import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
import Proofs.CoreArithmetic.CoreArithmeticNs1448CoreArithmeticEq
set_option autoImplicit false

noncomputable section
open Filter Topology

namespace ProjectiveVarieties.CoreArithmeticNs3214
namespace CoreArithmeticNs1448
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : ConvexMeasureNs1070 n V} {Z₀ Z : MatrixLinearNs2890 n} {K₀ : ArtinGaloisNs80 G Z₀} {K : ArtinGaloisNs80 G Z}
  {Φ : Z₀.M ≃ₜ Z.M}

theorem convex_measure_eq_lem_2 (d2 : IsConvexMeasureExistsPred98) (d3 : IsConvexMeasureExistsPred86) {e : K.S →L[ℂ] K₀.S} {e' : K₀.S →L[ℂ] K.S} (he : IsConvexMeasureMemPred8 K₀ K Φ e) (r : ∀ u, e (e' u) = u)
    {X : K.S →L[ℂ] K.S} {X₀ : K₀.S →L[ℂ] K₀.S} {a : Z.M → V →L[ℂ] V} {a₀ : Z₀.M → V →L[ℂ] V} (hX : K.IsCoreArithmeticPropPred12 X a) (h_step_hyp_40824 : K₀.IsCoreArithmeticPropPred12 X₀ a₀)
    (h : ∀ x, ∃ c : ComplexAnalyticNs64 n Z.M, IsDetLtPred c ∧ IsDetLtPred (abs_le_of_sum_lem Φ c) ∧ Φ x ∈ c.source ∧ G.convexMeasureDef_672 a c (c (Φ x)) = G.convexMeasureDef_672 a₀ (abs_le_of_sum_lem Φ c) (c (Φ x))) :
    sumDef_32 e e' X = X₀ := by
  have key : ∀ s, e (X s) = X₀ (e s) := fun s => K₀.inj (funext fun x => by
    obtain ⟨c, sc, artin_galois_le_lem_2234, m, q⟩ := h x
    have m₀ : x ∈ (abs_le_of_sum_lem Φ c).source := ⟨trivial, m⟩
    have t : c (Φ x) ∈ c.target := c.map_source m
    have t₀ : c (Φ x) ∈ (abs_le_of_sum_lem Φ c).target := (abs_le_of_sum_lem Φ c).map_source m₀
    have e1 : G.rep (K.ι (X s)) c (c (Φ x)) = G.convexMeasureDef_672 a c (c (Φ x)) (G.rep (K.ι s) c (c (Φ x))) := by
      rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (hX s)]
      exact (((d3 n V G Z).2.1 c sc _ t).1 a).2.1 (K.ι s)
    have e2 : G.rep (K₀.ι (X₀ (e s))) (abs_le_of_sum_lem Φ c) (c (Φ x)) = G.convexMeasureDef_672 a₀ (abs_le_of_sum_lem Φ c) (c (Φ x)) (G.rep (K₀.ι (e s)) (abs_le_of_sum_lem Φ c) (c (Φ x))) := by
      rw [show K₀.ι (X₀ (e s)) = fun x => a₀ x (K₀.ι (e s) x) from funext (h_step_hyp_40824 (e s))]
      exact (((d3 n V G Z₀).2.1 _ artin_galois_le_lem_2234 _ t₀).1 a₀).2.1 (K₀.ι (e s))
    have matrix_linear_eq_lem_9940 : G.rep (K₀.ι (e (X s))) (abs_le_of_sum_lem Φ c) (c (Φ x)) = G.rep (K₀.ι (X₀ (e s))) (abs_le_of_sum_lem Φ c) (c (Φ x)) := by
      rw [he c sc (X s) _ t, e1, e2, he c sc s _ t, q]
    have abelianHeightsDef_260 := (((d2 n V G Z₀).1 (K₀.ι (e (X s))) x).2 _ artin_galois_le_lem_2234 m₀).1
    have complexAnalyticDef_38 := (((d2 n V G Z₀).1 (K₀.ι (X₀ (e s))) x).2 _ artin_galois_le_lem_2234 m₀).1
    have complexAnalyticDef_128 := congrArg (G.Γ (convexMeasureDef_260 (abs_le_of_sum_lem Φ c) (c (Φ x)))) matrix_linear_eq_lem_9940
    exact abelianHeightsDef_260.trans (complexAnalyticDef_128.trans complexAnalyticDef_38.symm))
  exact ContinuousLinearMap.ext fun u => (key (e' u)).trans (congrArg X₀ (r u))

end CoreArithmeticNs1448

theorem core_arithmetic_eq_lem_14778 : CoreArithmeticNs2628 → IsNormExistsPred84 := by
  intro H n V _ _ _ G Z K Z₀ K₀ Φ discrDef_16 sc
  obtain ⟨polynomial_rings_prop_lem_664, artin_galois_prop_lem_1672⟩ := (H.PolynomialRingsNs244 n Z₀ Z Φ).2 discrDef_16
  obtain ⟨df', -⟩ := (H.PolynomialRingsNs244 n Z₀ Z Φ).1 polynomial_rings_prop_lem_664
  obtain ⟨e, he, -⟩ := H.BinaryPolynomial n V G Z K Z₀ K₀ Φ polynomial_rings_prop_lem_664
  obtain ⟨e', matrix_linear_eq_zero_lem_1192, -⟩ := H.BinaryPolynomial n V G Z₀ K₀ Z K Φ.symm df'
  have iso := (H.MatrixLinearNs1854 n V G Z K Z₀ K₀ Φ polynomial_rings_prop_lem_664 e e' he matrix_linear_eq_zero_lem_1192).1
  have matrix_linear_eq_zero_of_mvpoly_poly_lem_124 := H.CoreArithmeticNs1156 n V G Z K Z₀ K₀ Φ polynomial_rings_prop_lem_664 e e' he matrix_linear_eq_zero_lem_1192 sc
  obtain ⟨p, b', f'⟩ := (H.IsMvpolyPolyIdealExistsPred44 n V G Z).2 K
  obtain ⟨p₀, h_step_hyp_35452, f₀'⟩ := (H.IsMvpolyPolyIdealExistsPred44 n V G Z₀).2 K₀
  have matrix_linear_le_lem_2338 : ∀ (Z : MatrixLinearNs2890 n) (c : ComplexAnalyticNs64 n Z.M), IsDiffMemPred c → IsDetLtPred c := fun Z c h => ((H.D1 n Z).1 c h).1
  have coreArithmeticDef_1432 : ∀ (Z : MatrixLinearNs2890 n) (K : ArtinGaloisNs80 G Z), K.IsCoreArithmeticPropPred12 K.P.N fun _ => G.N := fun Z K =>
    (H.CoreArithmeticNs2762 n V G Z K).1 (fun _ => G.N) ((H.MatrixLinearNs238 n V G Z).2.2.2.1 (fun _ => G.N) (List.Mem.head _))
  have cN : sumDef_32 e e' K.P.N = K₀.P.N := CoreArithmeticNs1448.convex_measure_eq_lem_2 H.D2 H.MatrixLinearNs238 he iso.right (coreArithmeticDef_1432 Z K) (coreArithmeticDef_1432 Z₀ K₀) fun x => by
    obtain ⟨c, hc, m⟩ : ∃ c : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c ∧ Φ x ∈ c.source := ⟨_, Z.artin_galois_prop_lem_1672 (Φ x), mem_chart_source _ _⟩
    have m₀ : x ∈ (abs_le_of_sum_lem Φ c).source := ⟨trivial, m⟩
    have t₀ : c (Φ x) ∈ (abs_le_of_sum_lem Φ c).target := (abs_le_of_sum_lem Φ c).map_source m₀
    exact ⟨c, matrix_linear_le_lem_2338 Z c hc, matrix_linear_le_lem_2338 Z₀ _ (artin_galois_prop_lem_1672 c hc), m, ((H.MatrixLinearNs238 n V G Z).2.2.1 c hc _ (c.map_source m)).2.2.1.trans
      ((H.MatrixLinearNs238 n V G Z₀).2.2.1 _ (artin_galois_prop_lem_1672 c hc) _ t₀).2.2.1.symm⟩
  refine ⟨(H.MatrixLinearNs1352 K.S K.P K₀.S K₀.P e e' _ _ b' h_step_hyp_35452 p p₀ iso f' f₀').1, fun r r₀ b b₀ f f₀ μ μ₀ h => ?_⟩
  obtain ⟨-, -, inv, -⟩ := H.MatrixLinearNs1352 K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀
  obtain ⟨-, c2, -, combinatoricsGraphDef_634⟩ := H.MatrixLinearNs1398 K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀ cN
  obtain rfl : r = r₀ := (H.MatrixLinearNs1352 K.S K.P K₀.S K₀.P e e' r r₀ b b₀ p p₀ iso f f₀).1
  have k : IsConvexMeasureExistsPred108 μ := fun z => by
    obtain ⟨c, W, a, -⟩ := h (Φ.symm z)
    rw [Φ.apply_symm_apply] at a
    exact ⟨c, W, a⟩
  have k₀ : IsConvexMeasureExistsPred108 μ₀ := fun x => by
    obtain ⟨c, W, -, a⟩ := h x
    exact ⟨_, W, a⟩
  obtain ⟨a1, -, a3, -⟩ := H.K1 n V G Z K μ k
  have coreArithmeticDef_926 : sumDef_32 e e' (K.sumDef_80 μ) = K₀.sumDef_80 μ₀ := CoreArithmeticNs1448.convex_measure_eq_lem_2 H.D2 H.MatrixLinearNs238 he iso.right a1 (H.K1 n V G Z₀ K₀ μ₀ k₀).1 fun x => by
    obtain ⟨c, W, ⟨h1, h2, h3⟩, g1, g2, coreArithmeticDef_2204⟩ := h x
    refine ⟨c, matrix_linear_le_lem_2338 Z c h1, matrix_linear_le_lem_2338 Z₀ _ g1, h2, ?_⟩
    have u0 : norm_sum_le_lem (convexMeasureDef_224 μ₀ (abs_le_of_sum_lem Φ c) (c (Φ x))) = norm_sum_le_lem (fderiv ℝ W (c (Φ x))) := coreArithmeticDef_2204.self_of_nhds.2
    have u := h3.self_of_nhds.2.trans u0.symm
    have t₀ : c (Φ x) ∈ (abs_le_of_sum_lem Φ c).target := (abs_le_of_sum_lem Φ c).map_source g2
    rw [(((H.MatrixLinearNs238 n V G Z).2.2.1 c h1 _ (c.map_source h2)).2.2.2.2.2.2.1 μ).1, (((H.MatrixLinearNs238 n V G Z₀).2.2.1 _ g1 _ t₀).2.2.2.2.2.2.1 μ₀).1]
    unfold ConvexMeasureNs1070.sumDef_80
    rw [u]
  have combinatoricsGraphDef_290 := c2 _ a3
  rw [combinatoricsGraphDef_634 matrix_linear_eq_zero_of_mvpoly_poly_lem_124] at inv combinatoricsGraphDef_290
  have q := CoreArithmeticNs1448.core_arithmetic_eq_of_matrix_lem_106 (matrixLinearDef_1188 b (K.sumDef_80 μ)) inv
  rw [combinatoricsGraphDef_290, coreArithmeticDef_926] at q
  have v1 := ((H.M0 _).2 (matrixLinearDef_1188 b (K.sumDef_80 μ)) (matrixLinearDef_1188 b (K.sumDef_80 μ))).1
  have v2 := ((H.M0 _).2 (matrixLinearDef_1188 b₀ (K₀.sumDef_80 μ₀)) (matrixLinearDef_1188 b₀ (K₀.sumDef_80 μ₀))).1
  exact CoreArithmeticNs1448.norm_eq_lem_158 (v1.trans (q.symm.trans v2.symm))

end ProjectiveVarieties.CoreArithmeticNs3214
