import Proofs.ConvexMeasure.ConvexMeasureNs1552MatrixDetEq
import Proofs.ConvexMeasure.ConvexMeasureNs1552CoreArithmetic2340

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

namespace ConvexMeasureNs1552

private theorem sum_eq_lem_1094 {X : Type} {N : ℕ → Set X} (F : X → ℝ≥0∞) {x : X} (hx : x ∈ ⋃ k, N k) :
    ∑' k, (disjointed N k).indicator F x = F x := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 (iUnion_disjointed (f := N) ▸ hx)
  rw [tsum_eq_single k fun j hj => indicator_of_notMem
    (fun h => Set.disjoint_left.1 (disjoint_disjointed N hj) h hk) F, indicator_of_mem hk]

end ConvexMeasureNs1552

open ConvexMeasureNs1552 in
theorem convex_measure_eq_lem_5138 : IsPolynomialRingsEqPred1234 := by
  intro sh matrix_eq_lem_2602 _ n X _ U V J hU h g hg
  borelize X
  obtain ⟨N, h_step_hyp_12358, h_le_hyp_4490, hN⟩ := core_arithmetic_prop_lem_2340 sh matrix_eq_lem_2602 hU.1 h
  have hA : ∀ k, MeasurableSet (disjointed N k) := MeasurableSet.disjointed fun k => (h_step_hyp_12358 k).measurableSet
  have hVU : V.Ω ⊆ U.Ω := convex_measure_subset_lem_22 h
  have h_step_hyp_1986 : ∀ k, disjointed N k ∩ U.Ω ⊆ V.Ω := fun k => by
    obtain ⟨O, σ, -, hV, -, hs⟩ := hN k
    exact ((inter_subset_inter_left _ (disjointed_subset N k)).trans hs).trans hV.image_subset
  have matrix_eq_zero_lem_168 : ContinuousOn J V.Ω := (sh n X V h.1).2.2.2.2.2.1 J h.2.2.2.2.1.1
  have hF : ContinuousOn (fun x => ‖J x‖ₑ ^ 2 * g x) V.Ω :=
    ((ENNReal.continuous_pow 2).comp_continuousOn matrix_eq_zero_lem_168.enorm).ennreal_mul hg
      (fun x hx => Or.inl (pow_ne_zero 2 (enorm_ne_zero.2 (h.2.2.2.2.2.1 x hx))))
      fun x _ => Or.inr (ENNReal.pow_ne_top enorm_ne_top)
  have abs_exists_lem_108 : ∀ k, V.mass_2 ((disjointed N k).indicator g) =
      U.mass_2 ((disjointed N k).indicator fun x => ‖J x‖ₑ ^ 2 * g x) := fun k => by
    obtain ⟨O, σ, hσ, hV, hi, hs⟩ := hN k
    have key := norm_eq_lem_358 h hσ hV hi (G := (disjointed N k ∩ U.Ω).indicator g) fun x hx =>
      indicator_of_notMem (fun hx' => hx (hs ⟨disjointed_subset N k hx'.1, hx'.2⟩)) g
    refine (core_arithmetic_eq_lem_23912 fun x hx => ?_).trans (key.trans (core_arithmetic_eq_lem_23912 fun x hx => ?_))
    · by_cases hk : x ∈ disjointed N k <;> simp [hk, hVU hx]
    · by_cases hk : x ∈ disjointed N k <;> simp [hk, hx]
  calc V.mass_2 g = V.mass_2 fun x => ∑' k, (disjointed N k).indicator g x :=
        core_arithmetic_eq_lem_23912 fun x hx => (sum_eq_lem_1094 g (h_le_hyp_4490 hx)).symm
    _ = ∑' k, V.mass_2 ((disjointed N k).indicator g) :=
        sum_eq_of_measurable_lem matrix_eq_lem_2602 h.1 fun k => measurable_prop_of_cont_lem_2 (hA k) (hg.mono inter_subset_right)
    _ = U.mass_2 fun x => ∑' k, (disjointed N k).indicator (fun x => ‖J x‖ₑ ^ 2 * g x) x := by
        rw [tsum_congr abs_exists_lem_108,
          sum_eq_of_measurable_lem matrix_eq_lem_2602 hU.1 fun k => measurable_prop_of_cont_lem_2 (hA k) (hF.mono (h_step_hyp_1986 k))]
    _ = _ := convex_measure_eq_lem_6958 (convex_measure_eq_zero_lem_674 sh hU h) fun x hx =>
        sum_eq_lem_1094 _ (h_le_hyp_4490 (by_contra fun hV => hx.2 ⟨hx.1, hV⟩))

end Arithmetic2.MilnorWood.MatrixLinearNs116
