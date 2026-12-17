import Proofs.Measure.MeasureComplexDeriv7

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs4829
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U V : aux_sym_2191 X n} {J : X → ℂ}

theorem aux_lem_19667 (sh : mvpolyComplexDerivDef_4) (aux_sym_9440 : AuxNs1467) (hU : U.mvpolyEvalDef_9) (h : U.auxDef_8378 V J) :
    ∃ N : ℕ → Set X, (∀ k, IsOpen (N k)) ∧ V.Ω ⊆ ⋃ k, N k ∧ ∀ k, ∃ O σ, U.auxDef_2664 O σ ∧ MapsTo σ O V.Ω ∧
      InjOn (V.p ∘ σ) O ∧ N k ∩ U.Ω ⊆ σ '' O := by
  have hs := aux_subset_lem_88 h
  have key : ∀ x ∈ V.Ω, ∃ N : Set X, IsOpen N ∧ x ∈ N ∧ ∃ O σ, U.auxDef_2664 O σ ∧ MapsTo σ O V.Ω ∧
      InjOn (V.p ∘ σ) O ∧ N ∩ U.Ω ⊆ σ '' O := by
    intro x hx
    obtain ⟨O', τ, -, -, hτ⟩ := aux_lem_8630 sh h.1 x hx
    have hV := nhds_mem_lem sh hU h hx
    have hA : {y ∈ V.Ω | τ (V.p y) = y} ∈ 𝓝[U.Ω] x := by
      refine inter_mem hV ?_
      rw [nhdsWithin_restrict'' _ hV, inter_eq_right.2 hs]
      exact hτ
    obtain ⟨r, hr, σ, hσ, e⟩ := dist_eq_lem_52 sh hU (hs hx)
    have hm : σ ⁻¹' {y ∈ V.Ω | τ (V.p y) = y} ∈ 𝓝 (U.p x) := by
      rw [← mem_map, nhds_eq_lem_4 sh hU hσ (mem_ball_self hr), e]
      exact hA
    obtain ⟨O, hO, hOo, h_step_30374⟩ := _root_.mem_nhds_iff.1 (inter_mem hm (ball_mem_nhds _ hr))
    have h_step_11270 := aux_lem_15370 hσ hOo fun ξ hξ => (hO hξ).2
    have aux_sym_6739 : σ '' O ∈ 𝓝[U.Ω] x := by
      rw [← e, ← nhds_eq_lem_4 sh hU h_step_11270 h_step_30374]
      exact image_mem_map (hOo.mem_nhds h_step_30374)
    obtain ⟨N, hN, h_step_14239, hsub⟩ := mem_nhdsWithin.1 aux_sym_6739
    refine ⟨N, hN, h_step_14239, O, σ, h_step_11270, fun ξ hξ => (hO hξ).1.1, fun ξ hξ ζ hζ hp => ?_, hsub⟩
    have : σ ξ = σ ζ := by rw [← (hO hξ).1.2, ← (hO hζ).1.2]; exact congrArg τ hp
    rw [← (h_step_11270.2.2 ξ hξ).2, ← (h_step_11270.2.2 ζ hζ).2, this]
  choose N hN h_step_14239 hO using key
  have := (aux_sym_9440 n X V h.1).1.2.1
  obtain ⟨s, aux_sym_9897, hcov⟩ := TopologicalSpace.countable_cover_nhds (f := fun x : V.Ω => Subtype.val ⁻¹' N x x.2)
    fun x => ((hN x x.2).preimage continuous_subtype_val).mem_nhds (h_step_14239 x x.2)
  have hmem : ∀ x : V.Ω, ∃ y ∈ s, x.1 ∈ N y y.2 := fun x => by simpa using hcov.ge (mem_univ x)
  obtain ⟨x₀, hx₀⟩ := h.2.1
  obtain ⟨c, hc⟩ := aux_sym_9897.exists_eq_range ((hmem ⟨x₀, hx₀⟩).imp fun y hy => hy.1)
  refine ⟨fun k => N (c k) (c k).2, fun k => hN _ _, fun x hx => ?_, fun k => hO _ _⟩
  obtain ⟨y, hy, hxy⟩ := hmem ⟨x, hx⟩
  obtain ⟨k, rfl⟩ := hc.subset hy
  exact mem_iUnion.2 ⟨k, hxy⟩

theorem sum_eq_of_measurable_ennreal_lem (aux_sym_9440 : AuxNs1467) [MeasurableSpace X] [BorelSpace X] (hU : U.mvpolyEvalDef_9) {g : ℕ → X → ℝ≥0∞}
    (hg : ∀ k, Measurable (U.Ω.domRestrict (g k))) : U.aux_sym_127 (fun x => ∑' k, g k x) = ∑' k, U.aux_sym_127 (g k) := by
  obtain ⟨μ, -, -, hμ⟩ := (aux_sym_9440 n X U hU).1.2.2.2
  rw [(hμ (fun x => ∑' k, g k x) (Measurable.tsum hg)).2]
  simp only [fun k => (hμ _ (hg k)).2]
  exact lintegral_tsum fun k => (hg k).aemeasurable

theorem measurable_indicator_of_continuous_lem [MeasurableSpace X] [BorelSpace X] {A S : Set X} {F : X → ℝ≥0∞}
    (hS : MeasurableSet S) (hF : ContinuousOn F (S ∩ A)) : Measurable (A.domRestrict (S.indicator F)) := by
  classical
  have hc : ContinuousOn (fun x : A => F x) (Subtype.val ⁻¹' S) :=
    hF.comp continuous_subtype_val.continuousOn fun x hx => ⟨hx, x.2⟩
  have := hc.measurable_piecewise (g := fun _ => 0) continuousOn_const (measurable_subtype_coe hS)
  convert this using 1
  ext x
  simp [indicator, piecewise]

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs4829
