import Proofs.General.AuxDefs27

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs289

open AuxNs5459 (matrixComplexAnalyticDef_2 AuxNs2591 integralComplexNormDef measureIntegralComplexDef_2)


namespace AuxNs2113

open MeasureTheory Set Filter Topology
open AuxNs5459 (AuxStruct22 aux_sym_1609 aux_decl_1015 auxDef_8083)
open scoped ContDiff

theorem measure_complex_eq_lem_4 (hk : AuxStruct41) (hw : measureIntegralComplexDef_2) {n : ℕ} {B : Set (AuxStruct22 n)} {w g : AuxStruct22 n → ℂ}
    {v : AuxStruct22 n → AuxStruct22 n} (hB : IsOpen B) (hwk : integralComplexDef_6 B w v) (hg : ContDiffOn ℝ ∞ g B)
    (h_step_13826 : ∀ ξ ∈ B, aux_sym_5438 g ξ = v ξ) :
    ∃ f : AuxStruct22 n → ℂ, ContDiffOn ℝ ∞ f B ∧ (∀ ξ ∈ B, aux_sym_5438 f ξ = v ξ) ∧
      w =ᵐ[volume.restrict B] f := by
  have h_step_9677 : MeasurableSet B := hB.measurableSet
  have hgl : LocallyIntegrableOn g B volume := hg.continuousOn.locallyIntegrableOn h_step_9677
  have aux_sym_6647 : ∀ θ, auxDef_8083 B θ → ∀ j,
      ∫ y in B, (fun y => w y - g y) y * aux_sym_1609 θ y (aux_decl_1015 j) = 0 := by
    intro θ hθ j
    obtain ⟨-, -, -, hdt, -, h_step_218⟩ := hk.second.parts n B g θ (aux_decl_1015 j) hB hg hθ
    have hpg : ∫ y in B, g y * aux_sym_1609 θ y (aux_decl_1015 j) = -∫ y in B, aux_sym_1609 g y (aux_decl_1015 j) * θ y := h_step_218
    have hw1 : ∫ y in B, w y * aux_sym_1609 θ y (aux_decl_1015 j) = -∫ y in B, v y j * θ y := hwk.2 θ hθ j
    have hK : IsCompact (tsupport fun z => aux_sym_1609 θ z (aux_decl_1015 j)) := hdt.2.1.isCompact
    have h_step_41356 := hdt.2.2
    have hc : ContinuousOn (fun z => aux_sym_1609 θ z (aux_decl_1015 j)) (tsupport fun z => aux_sym_1609 θ z (aux_decl_1015 j)) :=
      hdt.1.continuous.continuousOn
    have aux_sym_7635 : IntegrableOn (fun y => w y * aux_sym_1609 θ y (aux_decl_1015 j)) B := by
      refine IntegrableOn.of_forall_sdiff_eq_zero
        (s := tsupport fun z => aux_sym_1609 θ z (aux_decl_1015 j)) ?_ h_step_9677 ?_
      · exact ((hwk.1.mono_set h_step_41356).integrableOn_isCompact hK).mul_continuousOn hc hK
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy.2]
    have aux_sym_4725 : IntegrableOn (fun y => g y * aux_sym_1609 θ y (aux_decl_1015 j)) B := by
      refine IntegrableOn.of_forall_sdiff_eq_zero
        (s := tsupport fun z => aux_sym_1609 θ z (aux_decl_1015 j)) ?_ h_step_9677 ?_
      · exact ((hgl.mono_set h_step_41356).integrableOn_isCompact hK).mul_continuousOn hc hK
      · intro y hy
        simp [image_eq_zero_of_notMem_tsupport hy.2]
    have e1 : ∫ y in B, (fun y => w y - g y) y * aux_sym_1609 θ y (aux_decl_1015 j) =
        (∫ y in B, w y * aux_sym_1609 θ y (aux_decl_1015 j)) - ∫ y in B, g y * aux_sym_1609 θ y (aux_decl_1015 j) := by
      have := integral_sub aux_sym_7635 aux_sym_4725
      simp only [sub_mul] at this ⊢
      exact this
    have e2 : ∫ y in B, aux_sym_1609 g y (aux_decl_1015 j) * θ y = ∫ y in B, v y j * θ y :=
      setIntegral_congr_fun h_step_9677 fun ξ hξ => by
        show aux_sym_5438 g ξ j * θ ξ = v ξ j * θ ξ
        rw [h_step_13826 ξ hξ]
    rw [e1, hw1, hpg, e2]
    ring
  obtain ⟨h, hh, hae⟩ := hw n B (fun y => w y - g y) hB (hwk.1.sub hgl) aux_sym_6647
  have han := ((hk.aux_sym_5811 n B hB).1 h hh).1
  have h_step_15177 : ContDiffOn ℝ ∞ h B := (han.contDiffOn hB.uniqueDiffOn).restrict_scalars ℝ
  refine ⟨fun y => g y + h y, hg.add h_step_15177, fun ξ hξ => ?_, ?_⟩
  · have dg : DifferentiableAt ℝ g ξ := (hg.contDiffAt (hB.mem_nhds hξ)).differentiableAt (by simp)
    have aux_sym_1602 : DifferentiableAt ℝ h ξ :=
      (h_step_15177.contDiffAt (hB.mem_nhds hξ)).differentiableAt (by simp)
    have h0 : aux_sym_5438 h ξ = 0 := (hk.first.aux_sym_5811 n h ξ aux_sym_1602).1 (han ξ hξ).differentiableAt
    funext j
    have := (hk.first.ring n g h ξ (aux_decl_1015 j) dg aux_sym_1602).2.1
    show aux_sym_1609 (fun z => g z + h z) ξ (aux_decl_1015 j) = v ξ j
    rw [this, ← h_step_13826 ξ hξ]
    show aux_sym_5438 g ξ j + aux_sym_5438 h ξ j = aux_sym_5438 g ξ j
    rw [h0]
    simp
  · filter_upwards [hae] with y hy
    show w y = g y + h y
    rw [← hy]
    ring

theorem aux_eq_lem_12997 (hk : AuxStruct154) (hw : measureIntegralComplexDef_2) {n : ℕ} {Y : Type} [MeasurableSpace Y]
    [TopologicalSpace Y] (C : AuxNs2555 Y n) (hC : C.aux_sym_8606) (u : Y → ℂ) (v : Y → AuxStruct22 n)
    (aux_sym_6589 : C.AuxNs124 v) (hu : ∀ O σ, C.auxDef_2664 O σ → integralComplexDef_6 O (u ∘ σ) (v ∘ σ)) (x : Y)
    (hx : x ∈ C.aux_sym_94) :
    ∃ (B : Set (AuxStruct22 n)) (f : AuxStruct22 n → ℂ), C.auxDef_2664 B (C.sec x) ∧ C.p x ∈ B ∧
      ContDiffOn ℝ ∞ f B ∧ (∀ ξ ∈ B, aux_sym_5438 f ξ = v (C.sec x ξ)) ∧
      (u ∘ C.sec x) =ᵐ[volume.restrict B] f := by
  obtain ⟨⟨O, hO, h_step_30374⟩, -⟩ := hC.sec x hx
  obtain ⟨g, hg⟩ := aux_sym_6589 x hx
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hg
  have hB : C.auxDef_2664 (O ∩ U) (C.sec x) :=
    ⟨hO.1.inter hUo, inter_subset_left.trans hO.2.1, hO.2.2.1.mono inter_subset_left,
      fun ξ hξ => hO.2.2.2 ξ hξ.1⟩
  obtain ⟨f, hf1, hf2, h_step_39363⟩ := measure_complex_eq_lem_4 hk.toAuxStruct41 hw hB.1 (hu _ _ hB)
    (fun ξ hξ => (hU ξ hξ.2).1.contDiffWithinAt) (fun ξ hξ => (hU ξ hξ.2).2)
  exact ⟨O ∩ U, f, hB, ⟨h_step_30374, hxU⟩, hf1, hf2, h_step_39363⟩

theorem aux_decl_21 : auxDef_4578 := by
  intro hk hw n Y _ _ C u v hC aux_sym_6589 hu
  have := hC.t2
  have := hC.second
  have := hC.borel
  have hG : C.aux_decl_610 := hk.germ n Y C hC
  have hM : C.MeasurableMeasureIntegralStruct := hk.mass n Y C hC
  choose! B f hB using aux_eq_lem_12997 hk hw C hC u v aux_sym_6589 hu
  set u' : Y → ℂ := fun y => f y (C.p y) with hu'
  have key : ∀ x ∈ C.aux_sym_94, ∀ ξ ∈ B x, u' (C.sec x ξ) = f x ξ := by
    intro x hx ξ hξ
    obtain ⟨hS, -, hfc, -, hae⟩ := hB x hx
    have hpy : C.p (C.sec x ξ) = ξ := hS.2.2.2 ξ hξ
    have hy : C.sec x ξ ∈ C.aux_sym_94 := by
      show C.p (C.sec x ξ) ∈ C.base
      rw [hpy]
      exact hS.2.1 hξ
    obtain ⟨hS', h_step_17361, h_step_9615, -, h_step_2620⟩ := hB _ hy
    rw [hpy] at h_step_17361
    obtain ⟨T, hT, h_step_7433, h_step_28997⟩ := eventually_nhds_iff.1 ((hG.aux_sym_8886 _ _ hS).2 ξ hξ)
    have h_step_51250 : IsOpen (T ∩ B x ∩ B (C.sec x ξ)) := (h_step_7433.inter hS.1).inter hS'.1
    have hWx : T ∩ B x ∩ B (C.sec x ξ) ⊆ B x := inter_subset_left.trans inter_subset_right
    have h1 : f (C.sec x ξ) =ᵐ[volume.restrict (T ∩ B x ∩ B (C.sec x ξ))] f x := by
      have a1 := ae_restrict_of_ae_restrict_of_subset
        (s := T ∩ B x ∩ B (C.sec x ξ)) inter_subset_right h_step_2620
      have a2 := ae_restrict_of_ae_restrict_of_subset hWx hae
      filter_upwards [a1, a2, ae_restrict_mem h_step_51250.measurableSet] with z h1 h2 hz
      rw [← h1, ← h2]
      simp only [Function.comp_apply]
      rw [hT z hz.1.1]
    have := Measure.eqOn_open_of_ae_eq h1 h_step_51250 (h_step_9615.continuousOn.mono inter_subset_right)
      (hfc.continuousOn.mono hWx)
    show f (C.sec x ξ) (C.p (C.sec x ξ)) = f x ξ
    rw [hpy]
    exact this ⟨⟨h_step_28997, hξ⟩, h_step_17361⟩
  have hloc : ∀ x ∈ C.aux_sym_94, u' ∘ C.sec x =ᶠ[𝓝 (C.p x)] f x := by
    intro x hx
    obtain ⟨hS, hxB, -⟩ := hB x hx
    filter_upwards [hS.1.mem_nhds hxB] with ξ hξ using key x hx ξ hξ
  refine ⟨u', ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · obtain ⟨hS, hxB, hfc, -⟩ := hB x hx
    exact (hfc.contDiffAt (hS.1.mem_nhds hxB)).congr_of_eventuallyEq (hloc x hx)
  · obtain ⟨hS, hxB, -, hgr, -⟩ := hB x hx
    show aux_sym_5438 (u' ∘ C.sec x) (C.p x) = v x
    have e : aux_sym_5438 (u' ∘ C.sec x) (C.p x) = aux_sym_5438 (f x) (C.p x) := by
      funext j
      simp only [aux_sym_5438, AuxNs5459.aux_sym_1609, (hloc x hx).fderiv_eq (𝕜 := ℝ)]
    rw [e, hgr _ hxB, hG.fld_2276 x hx]
  · have hSo : ∀ x ∈ C.aux_sym_94, IsOpen (C.sec x '' B x) := fun x hx => (hG.aux_sym_8886 _ _ (hB x hx).1).1
    obtain ⟨T, h_step_23456, h_step_13241, hTU⟩ :=
      TopologicalSpace.isOpen_biUnion_countable C.aux_sym_94 (fun x => C.sec x '' B x) hSo
    have hcov : C.aux_sym_94 ⊆ ⋃ x ∈ T, C.sec x '' B x := by
      rw [hTU]
      intro x hx
      exact mem_biUnion hx ⟨C.p x, (hB x hx).2.1, hG.fld_2276 x hx⟩
    have hmeas : MeasurableSet (⋃ x ∈ T, C.sec x '' B x) :=
      (isOpen_biUnion fun x hx => hSo x (h_step_23456 hx)).measurableSet
    have h1 : ∀ᵐ y ∂C.μ.restrict (⋃ x ∈ T, C.sec x '' B x), u' y = u y := by
      rw [ae_restrict_biUnion_iff (fun x => C.sec x '' B x) h_step_13241]
      intro x h_step_14262
      have hx := h_step_23456 h_step_14262
      obtain ⟨hS, -, -, -, hae⟩ := hB x hx
      rw [(hM.aux_sym_6908 _ _ hS).1 (fun y => u' y = u y)]
      filter_upwards [hae, ae_restrict_mem hS.1.measurableSet] with ξ h1 h2
      rw [key x hx ξ h2]
      exact h1.symm
    filter_upwards [hM.fld_2129, (ae_restrict_iff' hmeas).1 h1] with y hy h
    exact h (hcov hy)

end AuxNs2113

theorem AuxNs2113 : auxDef_4578 := by
  exact AuxNs2113.aux_decl_21

end aux_sym_5167.aux_sym_7962.AuxNs289
