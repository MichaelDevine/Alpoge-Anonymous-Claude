module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Star

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem artin_galois_eq_zero_lem_18 (l : List h.W.M.F) (hl : ∀ x ∈ l, x.integrable_integral_eq_of_tendsto_lem = 0) :
    (l.foldr (· ⊞₂ ·) 0).integrable_integral_eq_of_tendsto_lem = 0 := by
  induction l with
  | nil => exact FilteredRingGrading.convex_measure_eq_zero_lem_854
  | cons a l ih =>
    rw [List.foldr_cons, FilteredRingGrading.convex_measure_eq_lem_1062, hl a List.mem_cons_self,
      ih (fun x hx => hl x (List.mem_cons_of_mem a hx)), add_zero]

theorem artin_galois_eq_lem_1336 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : h.W.M.F) (c : ℝ) :
    g • y.convex_measure_eq_lem_126 c = (g • y).convex_measure_eq_lem_126 c := by
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_1200, ← ConvexMeasureNs210.convex_measure_eq_lem_14]

theorem artin_galois_eq_zero_lem_912 (p : h.W.M.F) (hp : ConvexMeasureConeNs18 p) (hm : p.integrable_integral_eq_of_tendsto_lem = 0) :
    ∃ p' : h.W.M.F, ConvexMeasureConeNs18 p' ∧ p ⊞₂ p' = 0 ∧ ∀ y : h.W.M.F, tensorLiouvilleDef_126 y p + tensorLiouvilleDef_126 y p' = 0 := by
  classical
  have hσ : ∀ σ : L ≃ₐ[ℚ] L, ConvexMeasureConeNs18 (h.artin_galois_prop_lem_2248 σ p) := fun σ g => by rw [← h.artin_galois_eq_lem_9668, hp g]
  set s : Finset (L ≃ₐ[ℚ] L) := Finset.univ.erase 1 with hs
  set p' : h.W.M.F := core_arithmetic_prop_lem_1546 s (fun σ => h.artin_galois_prop_lem_2248 σ p) with hp'
  have hinv : ConvexMeasureConeNs18 p' := (closed_abs_eq_lem (X := h.W.M.F)).1.core_arithmetic_prop_lem_1546 (fun σ _ => hσ σ)
  have hsum : ∀ y : h.W.M.F, ∑ σ, tensorLiouvilleDef_126 y (h.artin_galois_prop_lem_2248 σ p) = 0 := by
    intro y
    have e := h.card_eq_of_sum_lem_2 p hp y
    rw [finsum_eq_sum_of_fintype, hm, mul_zero] at e
    exact e
  have h1 : ∀ y : h.W.M.F, 0 ≤ tensorLiouvilleDef_126 y p + tensorLiouvilleDef_126 y p' := by
    intro y
    have e := hsum y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : L ≃ₐ[ℚ] L)), (h.artin_galois_eq_lem_8520 1 1 p).2] at e
    have e2 := abs_sum_le_lem_160 y s (fun σ => h.artin_galois_prop_lem_2248 σ p)
    linarith
  set q : h.W.M.F := p ⊞₂ p' with hq
  have h_le_hyp_11970 : ∀ y : h.W.M.F, 0 ≤ tensorLiouvilleDef_126 y q := fun y => (h1 y).trans (convex_measure_le_lem_3684 y p p')
  have h_lt_hyp_1826 : ConvexMeasureConeNs18 q := (closed_abs_eq_lem (X := h.W.M.F)).1.box p hp p' hinv
  have matrix_linear_iff_lem_194 : q.integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [hq, FilteredRingGrading.convex_measure_eq_lem_1062, hm, zero_add, hp']
    apply h.artin_galois_eq_zero_lem_18
    intro x hx
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hx
    rw [(h.artin_galois_eq_zero_lem_478 σ p).1, hm]
  have hsq : ∑ σ, tensorLiouvilleDef_126 q (h.artin_galois_prop_lem_2248 σ q) = 0 := by
    have e := h.card_eq_of_sum_lem_2 q h_lt_hyp_1826 q
    simp only [finsum_eq_sum_of_fintype, matrix_linear_iff_lem_194, mul_zero] at e
    exact e
  have hnn : ∀ σ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 0 ≤ tensorLiouvilleDef_126 q (h.artin_galois_prop_lem_2248 σ q) := fun σ _ => by
    rw [convex_measure_eq_lem_500]; exact h_le_hyp_11970 _
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsq 1 (Finset.mem_univ _)
  rw [(h.artin_galois_eq_lem_8520 1 1 q).2, convex_measure_eq_zero_lem_266] at h0
  have polynomial_rings_eq_lem_1442 : q = 0 := convex_measure_iff_lem_82.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  exact ⟨p', hinv, polynomial_rings_eq_lem_1442, fun y => le_antisymm (convex_measure_le_lem_3018 polynomial_rings_eq_lem_1442 y) (h1 y)⟩

theorem linear_recurrence_eq_zero_of_matrix_det_lem (p : h.W.M.F) (hp : ConvexMeasureConeNs18 p) :
    ∃ p' : h.W.M.F, ConvexMeasureConeNs18 p' ∧ FilteredRingGrading.ConvexMeasureShiftNs p p' ∧ ∀ y : h.W.M.F, tensorLiouvilleDef_126 y p + tensorLiouvilleDef_126 y p' = 0 := by
  have h_sum_hyp_258 : PlacedTensorLiouville.mass_2 (h.W.M.Sub Unit) = 1 := by rw [ConvexMeasureNs826.sum_mem_lem_2074]; exact h.W.mass
  set m : ℝ := p.integrable_integral_eq_of_tendsto_lem with h_step_hyp_22828
  set c : h.W.M.F := p.matrix_linear_eq_lem_3254 with h_step_hyp_53444
  have hp_eq : p = c.convex_measure_eq_lem_126 m := by
    rw [h_step_hyp_53444, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_lem_364, neg_add_cancel, FilteredRingGrading.convex_measure_eq_lem_2798]
  have hc : ConvexMeasureConeNs18 c := fun g => by
    rw [h_step_hyp_53444, FilteredRingGrading.matrix_linear_eq_lem_3254, h.artin_galois_eq_lem_1336, hp g]
  obtain ⟨q', h_step_hyp_19996, h_eq_hyp_3362, hip⟩ := h.artin_galois_eq_zero_lem_912 c hc (by rw [h_step_hyp_53444, FilteredRingGrading.matrix_linear_eq_lem_3254, FilteredRingGrading.convex_measure_eq_zero_lem_802, h_sum_hyp_258]; ring)
  refine ⟨q'.convex_measure_eq_lem_126 (-m), fun g => by rw [h.artin_galois_eq_lem_1336, h_step_hyp_19996 g], ?_, fun y => ?_⟩
  · show p ⊞₂ q'.convex_measure_eq_lem_126 (-m) = 0
    rw [hp_eq, FilteredRingGrading.convex_measure_eq_lem_6664, convex_measure_eq_lem_5090 c, FilteredRingGrading.convex_measure_eq_lem_6664, FilteredRingGrading.convex_measure_eq_lem_364, convex_measure_eq_lem_5090 q', h_eq_hyp_3362,
      neg_add_cancel, FilteredRingGrading.convex_measure_eq_lem_2798]
  · have e1 := FilteredRingGrading.convex_measure_eq_lem_5708 y c m
    rw [← hp_eq] at e1
    have e2 := FilteredRingGrading.convex_measure_eq_lem_5708 y q' (-m)
    linarith [hip y]

theorem artin_galois_eq_lem_1158 (p : h.W.M.F) (hp : ConvexMeasureConeNs18 p) (x y : h.W.M.F) :
    tensorLiouvilleDef_126 (x ⊞₂ y) p = tensorLiouvilleDef_126 x p + tensorLiouvilleDef_126 y p ∧ (x ⊞₂ p) ⊞₂ y = (x ⊞₂ y) ⊞₂ p ∧ dist (x ⊞₂ p) (y ⊞₂ p) = dist x y := by
  obtain ⟨p', -, h_eq_hyp_3362, hip⟩ := h.linear_recurrence_eq_zero_of_matrix_det_lem p hp
  have h_step_hyp_928 : p ⊞₂ p' = 0 := h_eq_hyp_3362
  have hx : ConvexMeasureNs1122 p p' x := hip x
  have hy : ConvexMeasureNs1122 p p' y := hip y
  refine ⟨?_, ?_, ConvexMeasureNs1122.convex_measure_eq_lem_7224 h_step_hyp_928 hx hy⟩
  · rw [convex_measure_eq_lem_500, ConvexMeasureNs1122.convex_measure_eq_lem_5946 h_step_hyp_928 hx hy, convex_measure_eq_lem_500 p x, convex_measure_eq_lem_500 p y]
  · rw [convex_measure_eq_lem_5090 (x ⊞₂ p) y, ← ConvexMeasureNs1122.convex_measure_eq_lem_18 h_step_hyp_928 hy hx, convex_measure_eq_lem_5090 y x]

end Ext

end AnalyticZeroFree.Field
