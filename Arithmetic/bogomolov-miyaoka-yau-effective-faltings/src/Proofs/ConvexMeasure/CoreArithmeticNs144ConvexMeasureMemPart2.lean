import Proofs.CoreArithmetic.CoreArithmeticNs144ArtinGaloisNs206

noncomputable section

namespace Arithmetic2.MilnorWood.CoreArithmeticNs144

open Hyperbolic (IsMatrixExistsPred148 ConvexMeasureNs814 IsNormSumIntegralEqZeroPred IsDiffOnDiffIntegrableExistsPred2)


namespace ConvexMeasureNs646

open MeasureTheory Set Filter Topology
open Hyperbolic (Space2 derivDef_32 convexMeasureDef_898 IsSuppSubsetPred4)
open scoped ContDiff

theorem convex_measure_mem_lem_414 (hk : ArtinGaloisNs206) (hw : IsDiffOnDiffIntegrableExistsPred2) {n : ℕ} {B : Set (Space2 n)} {w g : Space2 n → ℂ}
    {v : Space2 n → Space2 n} (hB : IsOpen B) (hwk : IsIntegrableIntegralEqPred B w v) (hg : ContDiffOn ℝ ∞ g B)
    (h_step_hyp_15664 : ∀ ξ ∈ B, deriv_sum_eq_lem_42 g ξ = v ξ) :
    ∃ f : Space2 n → ℂ, ContDiffOn ℝ ∞ f B ∧ (∀ ξ ∈ B, deriv_sum_eq_lem_42 f ξ = v ξ) ∧
      w =ᵐ[volume.restrict B] f := by
  have h_abs_le_hyp_60 : MeasurableSet B := hB.measurableSet
  have hgl : LocallyIntegrableOn g B volume := hg.continuousOn.locallyIntegrableOn h_abs_le_hyp_60
  have witt_subspace_eq_zero_lem_174 : ∀ θ, IsSuppSubsetPred4 B θ → ∀ j,
      ∫ y in B, (fun y => w y - g y) y * derivDef_32 θ y (convexMeasureDef_898 j) = 0 := by
    intro θ hθ j
    obtain ⟨-, -, -, hdt, -, h_step_hyp_276⟩ := hk.second.parts n B g θ (convexMeasureDef_898 j) hB hg hθ
    have hpg : ∫ y in B, g y * derivDef_32 θ y (convexMeasureDef_898 j) = -∫ y in B, derivDef_32 g y (convexMeasureDef_898 j) * θ y := h_step_hyp_276
    have hw1 : ∫ y in B, w y * derivDef_32 θ y (convexMeasureDef_898 j) = -∫ y in B, v y j * θ y := hwk.2 θ hθ j
    have hK : IsCompact (tsupport fun z => derivDef_32 θ z (convexMeasureDef_898 j)) := hdt.2.1.isCompact
    have h_step_hyp_46810 := hdt.2.2
    have hc : ContinuousOn (fun z => derivDef_32 θ z (convexMeasureDef_898 j)) (tsupport fun z => derivDef_32 θ z (convexMeasureDef_898 j)) :=
      hdt.1.continuous.continuousOn
    have core_arithmetic_le_lem_4728 : IntegrableOn (fun y => w y * derivDef_32 θ y (convexMeasureDef_898 j)) B := by
      refine IntegrableOn.of_forall_sdiff_eq_zero
        (s := tsupport fun z => derivDef_32 θ z (convexMeasureDef_898 j)) ?_ h_abs_le_hyp_60 ?_
      · exact ((hwk.1.mono_set h_step_hyp_46810).integrableOn_isCompact hK).mul_continuousOn hc hK
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy.2]
    have core_arithmetic_le_lem_2850 : IntegrableOn (fun y => g y * derivDef_32 θ y (convexMeasureDef_898 j)) B := by
      refine IntegrableOn.of_forall_sdiff_eq_zero
        (s := tsupport fun z => derivDef_32 θ z (convexMeasureDef_898 j)) ?_ h_abs_le_hyp_60 ?_
      · exact ((hgl.mono_set h_step_hyp_46810).integrableOn_isCompact hK).mul_continuousOn hc hK
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy.2]
    have e1 : ∫ y in B, (fun y => w y - g y) y * derivDef_32 θ y (convexMeasureDef_898 j) =
        (∫ y in B, w y * derivDef_32 θ y (convexMeasureDef_898 j)) - ∫ y in B, g y * derivDef_32 θ y (convexMeasureDef_898 j) := by
      have := integral_sub core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
      simp only [sub_mul] at this ⊢
      exact this
    have e2 : ∫ y in B, derivDef_32 g y (convexMeasureDef_898 j) * θ y = ∫ y in B, v y j * θ y :=
      setIntegral_congr_fun h_abs_le_hyp_60 fun ξ hξ => by
        show deriv_sum_eq_lem_42 g ξ j * θ ξ = v ξ j * θ ξ
        rw [h_step_hyp_15664 ξ hξ]
    rw [e1, hw1, hpg, e2]
    ring
  obtain ⟨h, hh, hae⟩ := hw n B (fun y => w y - g y) hB (hwk.1.sub hgl) witt_subspace_eq_zero_lem_174
  have han := ((hk.artin_galois_prop_lem_1672 n B hB).1 h hh).1
  have h_step_hyp_17194 : ContDiffOn ℝ ∞ h B := (han.contDiffOn hB.uniqueDiffOn).restrict_scalars ℝ
  refine ⟨fun y => g y + h y, hg.add h_step_hyp_17194, fun ξ hξ => ?_, ?_⟩
  · have dg : DifferentiableAt ℝ g ξ := (hg.contDiffAt (hB.mem_nhds hξ)).differentiableAt (by simp)
    have polynomialRingsDef_188 : DifferentiableAt ℝ h ξ :=
      (h_step_hyp_17194.contDiffAt (hB.mem_nhds hξ)).differentiableAt (by simp)
    have h0 : deriv_sum_eq_lem_42 h ξ = 0 := (hk.first.artin_galois_prop_lem_1672 n h ξ polynomialRingsDef_188).1 (han ξ hξ).differentiableAt
    funext j
    have := (hk.first.ring n g h ξ (convexMeasureDef_898 j) dg polynomialRingsDef_188).2.1
    show derivDef_32 (fun z => g z + h z) ξ (convexMeasureDef_898 j) = v ξ j
    rw [this, ← h_step_hyp_15664 ξ hξ]
    show deriv_sum_eq_lem_42 g ξ j + deriv_sum_eq_lem_42 h ξ j = deriv_sum_eq_lem_42 g ξ j
    rw [h0]
    simp
  · filter_upwards [hae] with y hy
    show w y = g y + h y
    rw [← hy]
    ring

theorem schemes_curves_eq_lem_3196 (hk : CoreArithmeticStruct212) (hw : IsDiffOnDiffIntegrableExistsPred2) {n : ℕ} {Y : Type} [MeasurableSpace Y]
    [TopologicalSpace Y] (C : CoreArithmeticNs1474 Y n) (hC : C.CoreArithmeticNs3170) (u : Y → ℂ) (v : Y → Space2 n)
    (core_arithmetic_eq_lem_15176 : C.PolynomialRingsNs34 v) (hu : ∀ O σ, C.IsDiffOnDiffMemPred O σ → IsIntegrableIntegralEqPred O (u ∘ σ) (v ∘ σ)) (x : Y)
    (hx : x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2) :
    ∃ (B : Set (Space2 n)) (f : Space2 n → ℂ), C.IsDiffOnDiffMemPred B (C.sec x) ∧ C.p x ∈ B ∧
      ContDiffOn ℝ ∞ f B ∧ (∀ ξ ∈ B, deriv_sum_eq_lem_42 f ξ = v (C.sec x ξ)) ∧
      (u ∘ C.sec x) =ᵐ[volume.restrict B] f := by
  obtain ⟨⟨O, hO, h_eq_hyp_5250⟩, -⟩ := hC.sec x hx
  obtain ⟨g, hg⟩ := core_arithmetic_eq_lem_15176 x hx
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hg
  have hB : C.IsDiffOnDiffMemPred (O ∩ U) (C.sec x) :=
    ⟨hO.1.inter hUo, inter_subset_left.trans hO.2.1, hO.2.2.1.mono inter_subset_left,
      fun ξ hξ => hO.2.2.2 ξ hξ.1⟩
  obtain ⟨f, hf1, hf2, h_step_hyp_44570⟩ := convex_measure_mem_lem_414 hk.toArtinGaloisNs206 hw hB.1 (hu _ _ hB)
    (fun ξ hξ => (hU ξ hξ.2).1.contDiffWithinAt) (fun ξ hξ => (hU ξ hξ.2).2)
  exact ⟨O ∩ U, f, hB, ⟨h_eq_hyp_5250, hxU⟩, hf1, hf2, h_step_hyp_44570⟩

theorem ideal_exists_of_prime_lem : IsMatrixLinearEqPred570 := by
  intro hk hw n Y _ _ C u v hC core_arithmetic_eq_lem_15176 hu
  have := hC.t2
  have := hC.second
  have := hC.borel
  have hG : C.ConvexMeasureStruct48 := hk.germ n Y C hC
  have hM : C.ContCompactStruct := hk.mass n Y C hC
  choose! B f hB using schemes_curves_eq_lem_3196 hk hw C hC u v core_arithmetic_eq_lem_15176 hu
  set u' : Y → ℂ := fun y => f y (C.p y) with hu'
  have key : ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, ∀ ξ ∈ B x, u' (C.sec x ξ) = f x ξ := by
    intro x hx ξ hξ
    obtain ⟨hS, -, hfc, -, hae⟩ := hB x hx
    have hpy : C.p (C.sec x ξ) = ξ := hS.2.2.2 ξ hξ
    have hy : C.sec x ξ ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2 := by
      show C.p (C.sec x ξ) ∈ C.base
      rw [hpy]
      exact hS.2.1 hξ
    obtain ⟨hS', h_mem_hyp_1420, h_cont_hyp_54, -, h_step_hyp_3024⟩ := hB _ hy
    rw [hpy] at h_mem_hyp_1420
    obtain ⟨T, hT, h_coeff_sum_eq_hyp, h_mem_hyp_2226⟩ := eventually_nhds_iff.1 ((hG.deriv_sum_eq_of_analytic_lem _ _ hS).2 ξ hξ)
    have h_eq_hyp_8942 : IsOpen (T ∩ B x ∩ B (C.sec x ξ)) := (h_coeff_sum_eq_hyp.inter hS.1).inter hS'.1
    have hWx : T ∩ B x ∩ B (C.sec x ξ) ⊆ B x := inter_subset_left.trans inter_subset_right
    have h1 : f (C.sec x ξ) =ᵐ[volume.restrict (T ∩ B x ∩ B (C.sec x ξ))] f x := by
      have a1 := ae_restrict_of_ae_restrict_of_subset
        (s := T ∩ B x ∩ B (C.sec x ξ)) inter_subset_right h_step_hyp_3024
      have a2 := ae_restrict_of_ae_restrict_of_subset hWx hae
      filter_upwards [a1, a2, ae_restrict_mem h_eq_hyp_8942.measurableSet] with z h1 h2 hz
      rw [← h1, ← h2]
      simp only [Function.comp_apply]
      rw [hT z hz.1.1]
    have := Measure.eqOn_open_of_ae_eq h1 h_eq_hyp_8942 (h_cont_hyp_54.continuousOn.mono inter_subset_right)
      (hfc.continuousOn.mono hWx)
    show f (C.sec x ξ) (C.p (C.sec x ξ)) = f x ξ
    rw [hpy]
    exact this ⟨⟨h_mem_hyp_2226, hξ⟩, h_mem_hyp_1420⟩
  have hloc : ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, u' ∘ C.sec x =ᶠ[𝓝 (C.p x)] f x := by
    intro x hx
    obtain ⟨hS, hxB, -⟩ := hB x hx
    filter_upwards [hS.1.mem_nhds hxB] with ξ hξ using key x hx ξ hξ
  refine ⟨u', ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨hS, hxB, hfc, -⟩ := hB x hx
    exact (hfc.contDiffAt (hS.1.mem_nhds hxB)).congr_of_eventuallyEq (hloc x hx)
  · obtain ⟨hS, hxB, -, hgr, -⟩ := hB x hx
    show deriv_sum_eq_lem_42 (u' ∘ C.sec x) (C.p x) = v x
    have e : deriv_sum_eq_lem_42 (u' ∘ C.sec x) (C.p x) = deriv_sum_eq_lem_42 (f x) (C.p x) := by
      funext j
      simp only [deriv_sum_eq_lem_42, Hyperbolic.derivDef_32, (hloc x hx).fderiv_eq (𝕜 := ℝ)]
    rw [e, hgr _ hxB, hG.prop_fld_1800 x hx]
  · have hSo : ∀ x ∈ C.matrix_linear_prop_of_mvpoly_poly_lem_2, IsOpen (C.sec x '' B x) := fun x hx => (hG.deriv_sum_eq_of_analytic_lem _ _ (hB x hx).1).1
    obtain ⟨T, h_step_hyp_26526, h_mem_hyp_1064, hTU⟩ :=
      TopologicalSpace.isOpen_biUnion_countable C.matrix_linear_prop_of_mvpoly_poly_lem_2 (fun x => C.sec x '' B x) hSo
    have hcov : C.matrix_linear_prop_of_mvpoly_poly_lem_2 ⊆ ⋃ x ∈ T, C.sec x '' B x := by
      rw [hTU]
      intro x hx
      exact mem_biUnion hx ⟨C.p x, (hB x hx).2.1, hG.prop_fld_1800 x hx⟩
    have hmeas : MeasurableSet (⋃ x ∈ T, C.sec x '' B x) :=
      (isOpen_biUnion fun x hx => hSo x (h_step_hyp_26526 hx)).measurableSet
    have h1 : ∀ᵐ y ∂C.μ.restrict (⋃ x ∈ T, C.sec x '' B x), u' y = u y := by
      rw [ae_restrict_biUnion_iff (fun x => C.sec x '' B x) h_mem_hyp_1064]
      intro x h_step_hyp_16180
      have hx := h_step_hyp_26526 h_step_hyp_16180
      obtain ⟨hS, -, -, -, hae⟩ := hB x hx
      rw [(hM.integral_eq_lem_290 _ _ hS).1 (fun y => u' y = u y)]
      filter_upwards [hae, ae_restrict_mem hS.1.measurableSet] with ξ h1 h2
      rw [key x hx ξ h2]
      exact h1.symm
    filter_upwards [hM.prop_fld_1678, (ae_restrict_iff' hmeas).1 h1] with y hy h
    exact h (hcov hy)

end ConvexMeasureNs646

theorem ConvexMeasureNs646 : IsMatrixLinearEqPred570 := by
  exact ConvexMeasureNs646.ideal_exists_of_prime_lem

end Arithmetic2.MilnorWood.CoreArithmeticNs144
