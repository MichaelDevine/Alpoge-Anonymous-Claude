import Proofs.Measure.MeasurableMeasureIntegralEq16
import Proofs.Measure.MeasurableMeasureComplexSubset

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs4829

private theorem indicator_sum_eq_of_ennreal_lem {X : Type} {N : ℕ → Set X} (F : X → ℝ≥0∞) {x : X} (hx : x ∈ ⋃ k, N k) :
    ∑' k, (disjointed N k).indicator F x = F x := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (iUnion_disjointed (f := N) ▸ hx)
  rw [tsum_eq_single k fun j hj => indicator_of_notMem
    (fun h => Set.disjoint_left.1 (disjoint_disjointed N hj) h hk) F, indicator_of_mem hk]

end AuxNs4829

open AuxNs4829 in
theorem aux_lem_22805 : auxDef_10517 := by
  intro sh aux_sym_9440 _ n X _ U V J hU h g hg
  borelize X
  obtain ⟨N, h_step_10895, h_step_16341, hN⟩ := aux_lem_19667 sh aux_sym_9440 hU.1 h
  have hA : ∀ k, MeasurableSet (disjointed N k) := MeasurableSet.disjointed fun k => (h_step_10895 k).measurableSet
  have hVU : V.Ω ⊆ U.Ω := aux_subset_lem_88 h
  have h_step_1720 : ∀ k, disjointed N k ∩ U.Ω ⊆ V.Ω := fun k => by
    obtain ⟨O, σ, -, hV, -, hs⟩ := hN k
    exact ((inter_subset_inter_left _ (disjointed_subset N k)).trans hs).trans hV.image_subset
  have aux_sym_5952 : ContinuousOn J V.Ω := (sh n X V h.1).2.2.2.2.2.1 J h.2.2.2.2.1.1
  have hF : ContinuousOn (fun x => ‖J x‖ₑ ^ 2 * g x) V.Ω :=
    ((ENNReal.continuous_pow 2).comp_continuousOn aux_sym_5952.enorm).ennreal_mul hg
      (fun x hx => Or.inl (pow_ne_zero 2 (enorm_ne_zero.2 (h.2.2.2.2.2.1 x hx))))
      fun x _ => Or.inr (ENNReal.pow_ne_top enorm_ne_top)
  have aux_sym_2433 : ∀ k, V.aux_sym_127 ((disjointed N k).indicator g) =
      U.aux_sym_127 ((disjointed N k).indicator fun x => ‖J x‖ₑ ^ 2 * g x) := fun k => by
    obtain ⟨O, σ, hσ, hV, hi, hs⟩ := hN k
    have key := norm_eq_of_complex_ennreal_lem h hσ hV hi (G := (disjointed N k ∩ U.Ω).indicator g) fun x hx =>
      indicator_of_notMem (fun hx' => hx (hs ⟨disjointed_subset N k hx'.1, hx'.2⟩)) g
    refine (aux_sym_10235 fun x hx => ?_).trans (key.trans (aux_sym_10235 fun x hx => ?_))
    · by_cases hk : x ∈ disjointed N k <;> simp [hk, hVU hx]
    · by_cases hk : x ∈ disjointed N k <;> simp [hk, hx]
  calc V.aux_sym_127 g = V.aux_sym_127 fun x => ∑' k, (disjointed N k).indicator g x :=
        aux_sym_10235 fun x hx => (indicator_sum_eq_of_ennreal_lem g (h_step_16341 hx)).symm
    _ = ∑' k, V.aux_sym_127 ((disjointed N k).indicator g) :=
        sum_eq_of_measurable_ennreal_lem aux_sym_9440 h.1 fun k => measurable_indicator_of_continuous_lem (hA k) (hg.mono inter_subset_right)
    _ = U.aux_sym_127 fun x => ∑' k, (disjointed N k).indicator (fun x => ‖J x‖ₑ ^ 2 * g x) x := by
        rw [tsum_congr aux_sym_2433,
          sum_eq_of_measurable_ennreal_lem aux_sym_9440 hU.1 fun k => measurable_indicator_of_continuous_lem (hA k) (hF.mono (h_step_1720 k))]
    _ = _ := eq_of_measure_lem_14 (measure_eq_zero_lem sh hU h) fun x hx =>
        indicator_sum_eq_of_ennreal_lem _ (h_step_16341 (by_contra fun hV => hx.2 ⟨hx.1, hV⟩))

end aux_sym_5167.aux_sym_7962.AuxNs362
