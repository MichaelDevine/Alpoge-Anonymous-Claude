import Proofs.Measure.MeasureComplexDeriv7
import Proofs.Measure.MeasureMvpolyEventuallyDefs
import Proofs.Measure.MeasurableMeasureIntegralEq26

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6309
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {n d : ℕ}

structure AuxNs489 (Y Z : aux_sym_2191 X n) (J : X → ℂ) : Prop where
  left : Y.mvpolyEvalDef_9
  right : Z.mvpolyEvalDef_9
  fld_1171 : ∃ h, Y.aux_sym_8435 h ∧ Z.Ω = {x ∈ Y.Ω | h x ≠ 0}
  dense : Y.Ω ⊆ closure Z.Ω
  null : volume (Y.p '' (Y.Ω \ Z.Ω)) = 0
  aux_sym_8271 : ∀ f, (aux_sym_23 Y Z).aux_sym_8435 f ↔ Z.aux_sym_8435 f
  fld_1617 : Z.aux_sym_8435 J
  aux_sym_2085 : ∀ x ∈ Z.Ω, J x ≠ 0
  aux_sym_10508 : ∀ g : X → ℝ≥0∞, ContinuousOn g Z.Ω → Z.aux_sym_127 g = Y.aux_sym_127 fun x => ‖J x‖ₑ ^ 2 * g x

theorem continuous_sum_of_ennreal_lem {π : X' → X} {A : Set X} (hπ : IsCoveringMapOn π A)
    (hf : ∀ x ∈ A, (π ⁻¹' {x}).Finite) {g : X' → ℝ≥0∞} (hg : ContinuousOn g (π ⁻¹' A)) :
    ContinuousOn (fun x => ∑' z : π ⁻¹' {x}, g z) A := by
  intro b hb
  obtain ⟨O, σ, hbO, hσ, -⟩ := aux_eq_lem_4354 hπ hb
  have : Fintype (π ⁻¹' {b}) := (hf b hb).fintype
  have hc : ContinuousOn (fun y => ∑ i, g (σ i y)) (A ∩ O) := continuousOn_finsetSum _ fun i _ =>
    hg.comp ((hσ.continuousOn i).mono inter_subset_right) fun y hy => by
      rw [mem_preimage, hσ.aux_eq_lem_23 i hy.2]
      exact hy.1
  rw [← continuousWithinAt_inter (hσ.isOpen.mem_nhds hbO)]
  exact hc.congr (fun y hy => sum_eq_of_ennreal_nnreal_lem_8 (hσ.bijOn y hy.2) g) b ⟨hb, hbO⟩

theorem of_complex_lem_763 (sh : mvpolyComplexDerivDef_4) (co : AuxNs6112) (ch : complexDef_39) (cm : complexContinuousNormDef_4) {U V : aux_sym_2191 X n}
    {J : X → ℂ} {π : X' → X} (hU : U.auxDef_10289) (h : U.auxDef_8378 V J) (hπ : U.AuxNs151 π d) :
    AuxNs489 (U.pull π) (V.pull π) (J ∘ π) := by
  obtain ⟨hV, -, hc⟩ := ch n X U V J hU h
  obtain ⟨hπ', hd, hh, -⟩ := hc X' π d hπ
  obtain ⟨hU₁, -, hU₃, -, -, -, -, h_step_1708, -⟩ := co n X X' U π d hU.1 hπ
  obtain ⟨hV₁, -, hV₃, -, -, -, -, h_step_5442, -⟩ := co n X X' V π d hV.1 hπ'
  refine ⟨hU₁, hV₁, ?_, hd, ?_, hh, hV₃ J h.2.2.2.2.1.1, fun z hz => h.2.2.2.2.2.1 _ hz, fun g hg => ?_⟩
  · obtain ⟨u, hu, h_step_54887, -⟩ := h.2.2.1
    exact ⟨u ∘ π, hU₃ u hu.1, congrArg (preimage π) h_step_54887⟩
  · refine measure_mono_null ?_ (measure_eq_zero_lem sh hU h)
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨π z, hz, rfl⟩
  · rw [h_step_5442, h_step_1708, cm n X U V J hU h _
      (continuous_sum_of_ennreal_lem hπ'.1 (fun x hx => finite_of_encard_eq_coe (hπ'.2 x hx)) hg)]
    congr 1
    funext x
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [Function.comp_apply, show π z = x from z.2]

namespace AuxNs489
variable {Y Z : aux_sym_2191 X n} {J f g : X → ℂ}

theorem aux_lem_270 (h : AuxNs489 Y Z J) : Z.Ω ⊆ Y.Ω := by
  obtain ⟨u, -, hu⟩ := h.fld_1171
  exact hu ▸ sep_subset _ _

theorem aux_sym_5811 (h : AuxNs489 Y Z J) (hf : Y.aux_sym_8435 f) : Z.aux_sym_8435 f := (h.aux_sym_8271 f).1 (aux_lem_27718 h.aux_lem_270 hf)

theorem aux_eq_zero_lem_13 (sh : mvpolyComplexDerivDef_4) (h : AuxNs489 Y Z J) (hf : Y.aux_sym_8435 f) (h₀ : ∀ x ∉ Y.Ω, f x = 0)
    (hz : ∀ x ∈ Z.Ω, f x = 0) : f = 0 := by
  funext x
  by_cases hx : x ∈ Y.Ω
  · have hc : ContinuousWithinAt f Z.Ω x := ((sh n X Y h.left).2.2.2.2.2.1 f hf x hx).mono h.aux_lem_270
    have hm := hc.mem_closure (h.dense hx) (t := {0}) hz
    simpa using hm
  · exact h₀ x hx

end AuxNs489

theorem eq_of_submodule_complex_lem_4 {X : Type} {A B : Set (X → ℂ)} (u : X → ℂ) (hA : (Submodule.span ℂ A : Set (X → ℂ)) = A)
    (hB : (fun g => g * u) '' A = B) (hi : ∀ g ∈ A, g * u = 0 → g = 0) : dim B = dim A := by
  have hm : Submodule.span ℂ B = LinearMap.range ((LinearMap.mulRight ℂ u).domRestrict (Submodule.span ℂ A)) := by
    rw [LinearMap.range_domRestrict, Submodule.map_span, ← hB]
    rfl
  rw [dim, hm]
  refine LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun g hg => Subtype.ext (hi g.1 ?_ hg))
  exact hA.subset g.2

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6309
