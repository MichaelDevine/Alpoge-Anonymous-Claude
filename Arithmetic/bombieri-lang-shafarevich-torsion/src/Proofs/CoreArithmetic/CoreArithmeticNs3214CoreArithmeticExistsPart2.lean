import Proofs.TensorLiouville.CoreArithmeticNs3214Det6
import Proofs.CoreArithmetic.CoreArithmeticNs3740CoreArithmeticExists

noncomputable section
open Filter Topology
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem core_arithmetic_exists_lem_962 : PolynomialRingsNs32 → CoreArithmeticNs3562 := by
  intro _ n a Z Γ Y π Ω v
  have ex : ∀ (c : ComplexAnalyticNs64 n Z.M) y, π y ∈ c.source → ∃ c', y ∈ c'.source ∧ CoreArithmeticNs3786 π c' c := fun c y m => CoreArithmeticNs3740.PolynomialRingsStruct354 (v.artin_galois_eq_lem_7100 y) (mem_chart_source _ y) m
  have fb := fun x => CoreArithmeticNs3740.convex_measure_eq_lem_120 (π := π) (x := x) v.idealMatrixDetDef.1 (v.idealMatrixDetDef.2 x).1 (fun y e => (v.pow y).trans (congrArg Γ e)) (v.bij x)
  have ho : ∀ c' (c : ComplexAnalyticNs64 n Z.M), CoreArithmeticNs3786 π c' c → IsDiffMemPred c → IsDiffMemPred c' := fun c' c h k y₀ y m => by
    obtain ⟨p, q⟩ := k (π y₀) (π y) ⟨(h y m.1).1, (v.artin_galois_eq_lem_7100 y₀ y m.2).1⟩
    rw [← (h y m.1).2] at p
    rw [← (v.artin_galois_eq_lem_7100 y₀ y m.2).2] at q
    exact ⟨p.congr_of_eventuallyEq (CoreArithmeticNs3740.convex_measure_eq_lem_128 h (v.artin_galois_eq_lem_7100 y₀) m.1 m.2), q.congr_of_eventuallyEq (CoreArithmeticNs3740.convex_measure_eq_lem_128 (v.artin_galois_eq_lem_7100 y₀) h m.2 m.1)⟩
  have tg : ∀ c' (c : ComplexAnalyticNs64 n Z.M), CoreArithmeticNs3786 π c' c → ∀ z ∈ c'.target, z ∈ c.target ∧ π (c'.symm z) = c.symm z ∧ toP c' z = toP c z ∧ convexMeasureDef_260 c' z = convexMeasureDef_260 c z := fun c' c h z m => by
    obtain ⟨p, q⟩ := CoreArithmeticNs3740.core_arithmetic_exists_lem_32 h m
    have a1 := (CoreArithmeticNs3740.convex_measure_eq_lem_128 h (v.artin_galois_eq_lem_7100 _) (c'.map_target m) (mem_chart_source _ _)).fderiv_eq (𝕜 := ℝ)
    have a2 := (CoreArithmeticNs3740.convex_measure_eq_lem_128 (v.artin_galois_eq_lem_7100 _) h (mem_chart_source _ _) (c'.map_target m)).fderiv_eq (𝕜 := ℝ)
    rw [c'.right_inv m] at a1
    refine ⟨p, q, ?_, ?_⟩
    · rw [toP, toP, ← q]
      exact a1
    · rw [convexMeasureDef_260, convexMeasureDef_260, ← q, ← (v.artin_galois_eq_lem_7100 _ _ (mem_chart_source _ (c'.symm z))).2]
      exact a2
  have nb : ∀ (c' : ComplexAnalyticNs64 n Y.M), ∀ y ∈ c'.source, ∀ᶠ z in 𝓝 (c' y), z ∈ c'.target := fun c' y m => c'.open_target.mem_nhds (c'.map_source m)
  have li : ∀ c' (c : ComplexAnalyticNs64 n Z.M), CoreArithmeticNs3786 π c' c → ∀ μ W W', ∀ y ∈ c'.source, W' =ᶠ[𝓝 (c' y)] W → ConvexMeasureNs16 μ c W (π y) → ConvexMeasureNs16 (μ ∘ π) c' W' y := fun c' c h μ W W' y m e k => by
    refine ⟨ho c' c h k.1, m, ?_⟩
    have w := k.2.2
    rw [← (h y m).2] at w
    filter_upwards [w, nb c' y m, e.eventuallyEq_nhds] with z p q r
    obtain ⟨-, t1, t2, matrix_linear_le_lem_2088⟩ := tg c' c h z q
    refine ⟨p.1.congr_of_eventuallyEq r, ?_⟩
    rw [r.fderiv_eq, ← p.2, convexMeasureDef_224, convexMeasureDef_224, t2, matrix_linear_le_lem_2088, Function.comp_apply, t1]
  refine ⟨continuous_iff_continuousAt.2 fun y => CoreArithmeticNs3740.cont_eq_lem (v.artin_galois_eq_lem_7100 y) (mem_chart_source _ y), fun x => (fb x).elim fun f p => ⟨f ⟨0, v.idealMatrixDetDef.1⟩, p.1 (Set.mem_univ _)⟩, ex,
    fun c' c h => ⟨ho c' c h, tg c' c h, fun μ W y m => li c' c h μ W W y m EventuallyEq.rfl⟩, fun μ => ⟨fun k y => ?_, fun ⟨w, k⟩ => ⟨w ∘ π, fun y => ?_⟩, fun k y => ?_⟩,
    fun c x m => CoreArithmeticNs3740.IsMvpolyPolyAbsEventuallyPred fb (ex c) m⟩
  · obtain ⟨c, W, p⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    exact ⟨c', W, li c' c h μ W W y m EventuallyEq.rfl p⟩
  · obtain ⟨c, p⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    refine ⟨c', li c' c h μ _ _ y m ((nb c' y m).mono fun z q => ?_) p⟩
    obtain ⟨-, t1, -, matrix_linear_le_lem_2088⟩ := tg c' c h z q
    rw [convexMeasureDef_910, convexMeasureDef_910, matrix_linear_le_lem_2088, Function.comp_apply, t1]
  · obtain ⟨c, W, θ, φ, p, q, r⟩ := k (π y)
    obtain ⟨c', m, h⟩ := ex c y p.2.1
    have e : ∀ᶠ z in 𝓝 (c' y), convexMeasureDef_610 Y.g c' z = convexMeasureDef_610 Z.g c z := (nb c' y m).mono fun z u => by
      obtain ⟨-, t1, t2, -⟩ := tg c' c h z u
      rw [convexMeasureDef_610, convexMeasureDef_610, t2, v.g, t1]
    rw [← (h y m).2] at q r
    refine ⟨c', W, θ, φ, li c' c h μ W W y m EventuallyEq.rfl p, (e.and q).mono fun z u => ?_, (e.and r).mono fun z u => ?_⟩
    · rw [u.1]
      exact u.2
    · rw [u.1]
      exact u.2

end ProjectiveVarieties.CoreArithmeticNs3214
