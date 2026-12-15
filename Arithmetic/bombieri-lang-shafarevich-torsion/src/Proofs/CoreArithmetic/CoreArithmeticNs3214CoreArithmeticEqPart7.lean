import Proofs.TensorLiouville.CoreArithmeticNs3214Det6
import Proofs.CombinatoricsGraph.CoreArithmeticNs3146IntegrableIntegralEq

set_option autoImplicit false

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties.CoreArithmeticNs3214

theorem core_arithmetic_eq_lem_9200 : PolynomialRingsNs32 → CoreArithmeticNs3562 → IsTensorLiouvilleEqPred12 := by
  intro _ hL n a Z Γ Y π Ω hc μ hT
  obtain ⟨w', f', hT⟩ := hT
  obtain ⟨-, -, -, hU, -, hS⟩ := hL n a Z Γ Y π Ω hc
  refine ⟨fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, w' y, fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, f' y, fun c x artin_galois_prop_lem_1672 hx => ?_⟩
  obtain ⟨c', up, ev⟩ := hS c x hx
  have t0 : ∀ i, c x ∈ (c' i).target := ev.self_of_nhds.1
  have U := fun i => (hU (c' i) c (up i)).2.1
  have H : ∀ i, (∀ᶠ z in 𝓝 (c x), ContDiffAt ℝ ∞ (convexMeasureDef_910 w' (c' i)) z ∧
      norm_sum_le_lem (convexMeasureDef_224 (μ ∘ π) (c' i) z) = norm_sum_le_lem (fderiv ℝ (convexMeasureDef_910 w' (c' i)) z)) ∧ ContDiffAt ℝ ∞ (f' ∘ (c' i).symm) (c x) ∧
      ∀ k, polynomialRingsDef_2 k (f' ∘ (c' i).symm) (c x) = ∑ j, convexMeasureDef_910 w' (c' i) (c x) j * convexMeasureDef_610 Y.g (c' i) (c x) j k := by
    intro i
    obtain ⟨⟨-, -, h1⟩, h2⟩ := hT (c' i) ((c' i).symm (c x)) ((hU (c' i) c (up i)).1 artin_galois_prop_lem_1672) ((c' i).map_target (t0 i))
    rw [(c' i).right_inv (t0 i)] at h1 h2
    exact ⟨h1, h2⟩
  have coreArithmeticDef_2818 : convexMeasureDef_910 (fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, w' y) c =ᶠ[𝓝 (c x)]
      fun z => (a : ℝ)⁻¹ • ∑ i, convexMeasureDef_910 w' (c' i) z := by
    filter_upwards [ev] with z hz
    have e : ∀ i, convexMeasureDef_910 w' (c' i) z = convexMeasureDef_260 c z (w' ((c' i).symm z)) := fun i => by
      rw [← (U i z (hz.1 i)).2.2.2]
      rfl
    change convexMeasureDef_260 c z ((a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {c.symm z}, w' y) = _
    rw [CoreArithmeticNs3146.convex_measure_eq_lem_120 hz.2 w', map_smul, map_sum, Finset.sum_congr rfl fun i _ => e i]
  have IsArtinGaloisLtPred82 : ((fun x => (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {x}, f' y) ∘ c.symm) =ᶠ[𝓝 (c x)]
      fun z => (a : ℝ)⁻¹ • ∑ i, (f' ∘ (c' i).symm) z := by
    filter_upwards [ev] with z hz
    change (a : ℝ)⁻¹ • ∑ᶠ y ∈ π ⁻¹' {c.symm z}, f' y = _
    rw [CoreArithmeticNs3146.convex_measure_eq_lem_120 hz.2 f']
    rfl
  have mF := CoreArithmeticNs3146.integrable_integral_eq_of_tendsto_lem _ IsArtinGaloisLtPred82 fun i => (H i).2.1
  refine ⟨⟨artin_galois_prop_lem_1672, hx, ?_⟩, mF.1, fun k => ?_⟩
  · filter_upwards [ev, coreArithmeticDef_2818.eventuallyEq_nhds, eventually_all.2 fun i => (H i).1] with z hz h1 h2
    have m := CoreArithmeticNs3146.integrable_integral_eq_of_tendsto_lem _ h1 fun i => (h2 i).1
    refine ⟨m.1, ?_⟩
    rw [m.2]
    refine CoreArithmeticNs3146.sum_eq_lem_2326 hc.idealMatrixDetDef.1 (MatrixLinearNs1444 n) _ _ fun i => ?_
    obtain ⟨-, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := U i z (hz.1 i)
    have e : convexMeasureDef_224 (μ ∘ π) (c' i) z = convexMeasureDef_224 μ c z := by
      simp only [convexMeasureDef_224, Function.comp_apply, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84]
    have h3 := (h2 i).2
    rw [e] at h3
    exact h3
  · rw [polynomialRingsDef_2, mF.2, coreArithmeticDef_2818.self_of_nhds]
    refine CoreArithmeticNs3146.sum_eq_lem_1966 _ _ _ _ _ (fun j => convexMeasureDef_610 Z.g c (c x) j k) fun i => ?_
    obtain ⟨-, u1, core_arithmetic_eq_lem_20322, -⟩ := U i _ (t0 i)
    have e : convexMeasureDef_610 Y.g (c' i) (c x) = convexMeasureDef_610 Z.g c (c x) := by
      rw [convexMeasureDef_610, convexMeasureDef_610, hc.g, u1, core_arithmetic_eq_lem_20322]
    have h3 := (H i).2.2 k
    rw [e] at h3
    exact h3

end ProjectiveVarieties.CoreArithmeticNs3214
