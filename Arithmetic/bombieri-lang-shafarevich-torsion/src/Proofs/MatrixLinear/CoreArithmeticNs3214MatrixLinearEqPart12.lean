import Proofs.ConvexMeasure.CoreArithmeticNs3214DiffSumEventually
import Proofs.MatrixLinear.MatrixLinearNs1558DerivEq6

open Filter Topology
open scoped ContDiff

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem matrix_linear_eq_lem_4108 : PolynomialRingsNs260 → IsPolynomialRingsEqPred600 → IsConvexMeasureMemPred10 := by
  intro L cl n Z
  obtain ⟨h1, -, -, h3, -⟩ := cl n Z
  have h4 := fun (c c' : ComplexAnalyticNs64 n Z.M) (a : IsDiffMemPred c) (b : IsDiffMemPred c') => h3 c c' (h1 c a).1 (h1 c' b).1
  have G := L.MatrixLinearNs1222 n
  have matrix_linear_le_lem_2338 : ∀ c c' : ComplexAnalyticNs64 n Z.M, IsDiffMemPred c → IsDiffMemPred c' → ∀ x ∈ c.source ∩ c'.source, ContDiffAt ℂ ∞ (c' ∘ c.symm) (c x) := fun c c' a b x hx => by
    have o := c.isOpen_inter_preimage_symm c'.open_source
    refine (L.PolynomialRingsNs498 _ _ (c' ∘ c.symm) _ o fun y hy => ?_).contDiffAt (o.mem_nhds ⟨c.map_source hx.1, ?_⟩)
    · have := ((h4 c c' a b (c.symm y) ⟨c.map_target hy.1, hy.2⟩).2.2.2.2.2 a b).1
      rw [c.right_inv hy.1] at this
      exact this.differentiableWithinAt
    · rw [Set.mem_preimage, c.left_inv hx.1]
      exact hx.2
  have nb : ∀ c c' : ComplexAnalyticNs64 n Z.M, ∀ x ∈ c.source ∩ c'.source, ∀ p : E n → Prop, (∀ᶠ y in 𝓝 (c x), p y) →
      ∀ᶠ y in 𝓝 (c' x), ∃ x' ∈ c.source ∩ c'.source, y = c' x' ∧ p (c x') := fun c c' x hx p h => by
    rw [← c'.map_nhds_eq hx.2, eventually_map]
    filter_upwards [(c.open_source.inter c'.open_source).mem_nhds hx, (c.continuousAt hx.1).eventually h] with x' u v using ⟨x', u, rfl, v⟩
  intro c c' x a b hx hx'
  have one : ∀ μ W, ConvexMeasureNs16 μ c W x → ConvexMeasureNs16 μ c' (fun y => mvpoly_poly_eq_lem_4 c c' (c (c'.symm y)) (W (c (c'.symm y)))) x := fun μ W l => by
    refine ⟨b, hx', (nb c c' x ⟨hx, hx'⟩ _ l.2.2).mono ?_⟩
    rintro _ ⟨x', m, rfl, abelianHeightsDef_260, complexAnalyticDef_38⟩
    have k := h4 c c' a b x' m
    have k' := h4 c' c b a x' ⟨m.2, m.1⟩
    obtain ⟨s, T, h_le_hyp_13528, deriv_coeff_nat_deg_le_lem_2⟩ := MatrixLinearNs1558.val_mem_lem (matrix_linear_le_lem_2338 c c' a b x' m) abelianHeightsDef_260 k'.1 (congrArg c (c'.left_inv m.2))
    refine ⟨s, Eq.trans ?_ (congrArg norm_sum_le_lem deriv_coeff_nat_deg_le_lem_2).symm⟩
    have r : convexMeasureDef_224 μ c' (c' x') = (mvpoly_poly_eq_lem_4 c c' (c x') ∘L convexMeasureDef_224 μ c (c x')) ∘L mvpoly_poly_eq_lem_4 c' c (c' x') := by
      rw [convexMeasureDef_224, convexMeasureDef_224, c.left_inv m.1, c'.left_inv m.2, k.2.2.2.1, k'.2.2.1]
      rfl
    have abelianHeightsDef_64 := fun X => ((G.1 _ (k.2.2.2.2.2 a b).2).2.2.2.1 X).1
    have h_le_hyp_10052 := fun X => ((G.1 _ (k'.2.2.2.2.2 b a).2).2.2.2.1 X).2
    show _ = norm_sum_le_lem (((1 : ℂ) • T + mvpoly_poly_eq_lem_4 c c' (c x') ∘L fderiv ℝ W (c x')) ∘L mvpoly_poly_eq_lem_4 c' c (c' x'))
    rw [r, h_le_hyp_10052, h_le_hyp_10052, (G.2.2 1 T _).1, (G.1 T h_le_hyp_13528).2.2.2.2.1, smul_zero, zero_add, abelianHeightsDef_64, abelianHeightsDef_64, complexAnalyticDef_38]
  refine ⟨one, fun μ w l => ?_, fun Ω t => ?_, ?_⟩
  · have e : convexMeasureDef_910 w c' =ᶠ[𝓝 (c' x)] fun y => mvpoly_poly_eq_lem_4 c c' (c (c'.symm y)) (convexMeasureDef_910 w c (c (c'.symm y))) := by
      refine (nb c c' x ⟨hx, hx'⟩ (fun _ => True) (.of_forall fun _ => trivial)).mono ?_
      rintro _ ⟨x', m, rfl, -⟩
      show convexMeasureDef_910 w c' (c' x') = mvpoly_poly_eq_lem_4 c c' (c (c'.symm (c' x'))) (convexMeasureDef_910 w c (c (c'.symm (c' x'))))
      rw [c'.left_inv m.2, convexMeasureDef_910, convexMeasureDef_910, c'.left_inv m.2, c.left_inv m.1, (h4 c c' a b x' m).2.2.2.1]
      rfl
    exact ⟨b, hx', ((one μ _ l).2.2.and e.eventuallyEq_nhds).mono fun y h => ⟨h.1.1.congr_of_eventuallyEq h.2, h.1.2.trans (congrArg norm_sum_le_lem h.2.fderiv_eq.symm)⟩⟩
  · obtain ⟨c₁, a₁, m₁, artin_galois_prop_lem_1672⟩ := t x
    have e : detDef_4 Ω c =ᶠ[𝓝 (c x)] fun y => (matrix_linear_eq_lem_128 (mvpoly_poly_eq_lem_4 c c₁ y)).det * detDef_4 Ω c₁ (c₁ (c.symm y)) := by
      refine (nb c₁ c x ⟨m₁, hx⟩ (fun _ => True) (.of_forall fun _ => trivial)).mono ?_
      rintro _ ⟨x', m, rfl, -⟩
      show detDef_4 Ω c (c x') = (matrix_linear_eq_lem_128 (mvpoly_poly_eq_lem_4 c c₁ (c x'))).det * detDef_4 Ω c₁ (c₁ (c.symm (c x')))
      rw [c.left_inv m.2, detDef_4, detDef_4, c.left_inv m.2, c₁.left_inv m.1, (h4 c c₁ a a₁ x' ⟨m.2, m.1⟩).2.2.1,
        (G.1 _ ((h1 c₁ a₁).2 _ (c₁.map_source m.1)).1).2.2.1, Matrix.det_mul]
      ring
    refine ((nb c₁ c x ⟨m₁, hx⟩ _ artin_galois_prop_lem_1672).and e.eventuallyEq_nhds).mono ?_
    rintro _ ⟨⟨x', m, rfl, d⟩, e'⟩
    have d' : DifferentiableAt ℂ (detDef_4 Ω c₁ ∘ c₁ ∘ c.symm) (c x') :=
      DifferentiableAt.comp (c x') (by rw [Function.comp_apply, c.left_inv m.2]; exact d) ((h4 c c₁ a a₁ x' ⟨m.2, m.1⟩).2.2.2.2.2 a a₁).1
    exact ((MatrixLinearNs1558.diff_matrix_det_eq_lem (matrix_linear_le_lem_2338 c c₁ a a₁ x' ⟨m.2, m.1⟩)).mul d').congr_of_eventuallyEq e'
  · rw [convexMeasureDef_610, convexMeasureDef_610, c.left_inv hx, c'.left_inv hx', (h4 c c' a b x ⟨hx, hx'⟩).2.2.1, ((G.1 _ ((h1 c' b).2 _ (c'.map_source hx')).1).2.2.2.2.2 _).1]

end ProjectiveVarieties.CoreArithmeticNs3214
