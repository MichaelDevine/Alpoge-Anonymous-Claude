module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618SumEq804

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

theorem artin_galois_eq_lem_9614 (σ : L ≃ₐ[ℚ] L) : h.galois_mem_lem_4 σ Unit ⊤ = ⊤ := by
  refine le_antisymm le_top ?_
  calc (⊤ : h.W.M.Sub Unit) = h.galois_mem_lem_4 (σ * σ⁻¹) Unit ⊤ := by rw [mul_inv_cancel, h.artin_galois_eq_lem_372]
    _ = h.galois_mem_lem_4 σ Unit (h.galois_mem_lem_4 σ⁻¹ Unit ⊤) := h.artin_galois_eq_lem_4198 _ _ _
    _ ≤ h.galois_mem_lem_4 σ Unit ⊤ := h.artin_galois_le_lem_1892 σ le_top

def artin_galois_prop_lem_2248 (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) : h.W.M.F :=
  FilteredRingGrading.convex_measure_prop_lem_10 ⟨h.galois_mem_lem_4 σ Unit, fun _ _ hS => h.artin_galois_le_lem_1892 σ hS⟩ (fun S => h.card_ne_zero_lem_50 σ S) (h.artin_galois_eq_lem_9614 σ) y

theorem artin_galois_eq_lem_10264 (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) (a : ℝ) : (h.artin_galois_prop_lem_2248 σ y).step a = h.galois_mem_lem_4 σ Unit (y.step a) :=
  FilteredRingGrading.convex_measure_eq_lem_466 _ _ _ y a

theorem artin_galois_eq_lem_5150 (σ : L ≃ₐ[ℚ] L) (y z : h.W.M.F) : dist (h.artin_galois_prop_lem_2248 σ y) (h.artin_galois_prop_lem_2248 σ z) = dist y z :=
  (FilteredRingGrading.convex_measure_eq_lem_2924 (L := h.W.M.Sub Unit) ⟨h.galois_mem_lem_4 σ Unit, fun _ _ hS => h.artin_galois_le_lem_1892 σ hS⟩
    (fun S => h.card_ne_zero_lem_50 σ S) (h.artin_galois_eq_lem_9614 σ) (fun a b => h.artin_galois_le_lem_864 σ a b)).dist_eq y z

theorem artin_galois_eq_zero_lem_478 (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) : (h.artin_galois_prop_lem_2248 σ y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem ∧ h.artin_galois_prop_lem_2248 σ 0 = 0 := by
  refine ⟨?_, FilteredRingGrading.convex_measure_eq_zero_lem_252 _ _ _⟩
  have hip := FilteredRingGrading.convex_measure_eq_lem_206 (L := h.W.M.Sub Unit) ⟨h.galois_mem_lem_4 σ Unit, fun _ _ hS => h.artin_galois_le_lem_1892 σ hS⟩
    (fun S => h.card_ne_zero_lem_50 σ S) (h.artin_galois_eq_lem_9614 σ) (fun a b => h.artin_galois_le_lem_864 σ a b) (FilteredRingGrading.propIndicator ⊤) y
  rw [FilteredRingGrading.convex_measure_eq_lem_568] at hip
  have ht : ((⟨h.galois_mem_lem_4 σ Unit, fun _ _ hS => h.artin_galois_le_lem_1892 σ hS⟩ : h.W.M.Sub Unit →o h.W.M.Sub Unit) ⊤) = ⊤ :=
    h.artin_galois_eq_lem_9614 σ
  rw [ht] at hip
  rw [← FilteredRingGrading.convex_measure_eq_lem_2104, ← FilteredRingGrading.convex_measure_eq_lem_2104]
  exact hip

theorem artin_galois_eq_lem_8520 (σ τ : L ≃ₐ[ℚ] L) (y : h.W.M.F) :
    h.artin_galois_prop_lem_2248 (σ * τ) y = h.artin_galois_prop_lem_2248 σ (h.artin_galois_prop_lem_2248 τ y) ∧ h.artin_galois_prop_lem_2248 1 y = y := by
  refine ⟨FilteredRingGrading.ext ?_, FilteredRingGrading.ext ?_⟩ <;> funext a
  · rw [h.artin_galois_eq_lem_10264, h.artin_galois_eq_lem_10264, h.artin_galois_eq_lem_10264, h.artin_galois_eq_lem_4198]
  · rw [h.artin_galois_eq_lem_10264, h.artin_galois_eq_lem_372]

theorem artin_galois_eq_lem_9668 (σ : L ≃ₐ[ℚ] L) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (y : h.W.M.F) : h.artin_galois_prop_lem_2248 σ (g • y) = g • h.artin_galois_prop_lem_2248 σ y := by
  refine FilteredRingGrading.ext ?_
  funext a
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_14, h.artin_galois_eq_lem_10264, ConvexMeasureNs210.convex_measure_eq_lem_2926, ConvexMeasureNs210.convex_measure_eq_lem_2926,
    h.artin_galois_eq_lem_10264, h.artin_galois_eq_lem_2744]

end Ext

end AnalyticZeroFree.Field
