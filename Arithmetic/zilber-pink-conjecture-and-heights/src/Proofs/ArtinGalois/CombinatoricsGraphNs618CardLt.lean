module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370

namespace Ext.ArtinGaloisNs1344
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem card_lt_lem : 0 < Fintype.card h.D := by
  rw [← Module.finrank_eq_card_basis h.b]
  exact Module.finrank_pos

theorem combinatorics_graph_eq_of_finrank_lem_6 (U : h.A.M.Sub Unit) : ConvexMeasureNs826.matrixLinearDef_900 (h.ext Unit U) = ConvexMeasureNs826.matrixLinearDef_900 U := by
  have h1 := h.card_eq_fld (h.ext Unit U)
  rw [h.matrix_linear_eq_lem_2918, ConvexMeasureNs826.card_sum_eq_lem_26] at h1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast card_lt_lem h
  exact (mul_left_cancel₀ hd.ne' h1).symm

theorem artin_galois_eq_lem_128 : h.ext Unit ⊤ = ⊤ := by
  apply h.e_inj Unit
  rw [h.matrix_linear_eq_lem_2918, map_top]
  simp

theorem artin_galois_eq_of_inf_place_lem (U V : h.A.M.Sub Unit) : h.ext Unit (U ⊓ V) = h.ext Unit U ⊓ h.ext Unit V := by
  apply h.e_inj Unit
  rw [map_inf (h.e Unit), h.matrix_linear_eq_lem_2918, h.matrix_linear_eq_lem_2918, h.matrix_linear_eq_lem_2918]
  exact (CoreArithmeticNs170.Sub.submodule_eq_lem_58 _ _)

def prodDef_38 (y : h.A.M.F) : h.W.M.F :=
  FilteredRingGrading.convex_measure_prop_lem_10 (h.ext Unit) (fun U => combinatorics_graph_eq_of_finrank_lem_6 h U) (artin_galois_eq_lem_128 h) y

theorem convex_measure_eq_lem_5782 (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.CombinatoricsGraphNs34) : h.W.F x = prodDef_38 h (h.A.F x) :=
  FilteredRingGrading.ext (funext fun a => by simp [prodDef_38, FilteredRingGrading.convex_measure_eq_lem_466, h.prop_fld_1536 x a hx])

theorem artin_galois_eq_lem_5806 (y : h.A.M.F) {δ θ : ℝ} (hδ : 0 < δ) :
    prodDef_38 h (y.convex_measure_prop_lem δ θ hδ) = (prodDef_38 h y).convex_measure_prop_lem δ θ hδ :=
  FilteredRingGrading.ext (funext fun a => by simp [prodDef_38, FilteredRingGrading.convex_measure_eq_lem_466, FilteredRingGrading.convex_measure_eq_lem_5548])

theorem artin_galois_eq_lem_10536 (y : h.A.M.F) (a : ℝ≥0) : prodDef_38 h (y.convex_measure_le_lem_8 a) = (prodDef_38 h y).convex_measure_le_lem_8 a :=
  FilteredRingGrading.convex_measure_eq_lem_3446 _ _ _ a y

theorem convex_measure_eq_lem_1406 {y : h.A.M.F} (hy : h.A.ConvexMeasureReductionNs2 y) : h.ConvexMeasureReductionNs2 (prodDef_38 h y) := by
  refine ⟨?_, fun a => ?_⟩
  · have : Set.range (prodDef_38 h y).step = (h.ext Unit) '' Set.range y.step := by
      ext U; simp [prodDef_38, FilteredRingGrading.convex_measure_eq_lem_466]
    rw [this]; exact hy.1.image _
  · simp only [prodDef_38, FilteredRingGrading.convex_measure_eq_lem_466]
    exact h.combinatorics_graph_prop_lem_1656 _ (hy.2 a)

theorem artin_galois_eq_lem_2938 {y : h.A.M.F} (hy : h.A.ConvexMeasureReductionNs2 y) : h.height_2 (prodDef_38 h y) = h.deg.D y := by
  simp only [Ext.height_2, ConvexMeasureNs62.D, prodDef_38, FilteredRingGrading.convex_measure_eq_lem_466]
  congr 1
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => h.artin_galois_eq_lem_2636 _ (hy.2 a))

theorem artin_galois_eq_zero_lem_350 (y : h.A.M.F) : norm_integral_eq_of_measurable_lem (prodDef_38 h y) = norm_integral_eq_of_measurable_lem y := by
  have h0 : prodDef_38 h 0 = 0 := FilteredRingGrading.convex_measure_eq_zero_lem_252 _ _ _
  unfold norm_integral_eq_of_measurable_lem
  rw [← h0]
  exact (FilteredRingGrading.convex_measure_eq_lem_2924 _ _ _ (artin_galois_eq_of_inf_place_lem h)).dist_eq y 0

end Ext.ArtinGaloisNs1344

namespace ConvexMeasureReductionNs
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

open Ext.ArtinGaloisNs1344 in
theorem artin_galois_iff_lem_134 (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.CombinatoricsGraphNs34) {δ θ : ℝ} (hδ : 0 < δ) (a : ℝ≥0) :
    (h.ConvexMeasureReductionNs2 (((h.W.F x).convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 a) ↔ h.A.ConvexMeasureReductionNs2 (((h.A.F x).convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 a)) ∧
      h.height_2 (((h.W.F x).convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 a) = h.deg.D (((h.A.F x).convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 a) := by
  have hA := (h.witt_subspace_eq_of_mvpoly_poly_lem_350.coreArithmeticDef_2316 x δ θ hδ a hx).1
  have hE : ((h.W.F x).convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 a = prodDef_38 h.toExt (((h.A.F x).convex_measure_prop_lem δ θ hδ).convex_measure_le_lem_8 a) := by
    rw [convex_measure_eq_lem_5782 h.toExt x hx, artin_galois_eq_lem_10536, artin_galois_eq_lem_5806]
  rw [hE]
  exact ⟨⟨fun _ => hA, fun _ => convex_measure_eq_lem_1406 h.toExt hA⟩, artin_galois_eq_lem_2938 h.toExt hA⟩

open Ext.ArtinGaloisNs1344 in
theorem matrix_linear_eq_lem_3124 (x : ConvexMeasureNs406 CombinatoricsGraphNs16) (hx : x.CombinatoricsGraphNs34) : norm_integral_eq_of_measurable_lem (h.W.F x) = norm_integral_eq_of_measurable_lem (h.A.F x) := by
  rw [convex_measure_eq_lem_5782 h.toExt x hx, artin_galois_eq_zero_lem_350]

theorem artin_galois_eq_lem_2054 : ∃ c : ℝ, ∀ artinGaloisDef_1328 ≥ c, h.IsArtinGaloisLePred106 artinGaloisDef_1328 := by
  refine ⟨2000, fun artinGaloisDef_1328 hc x δ θ hδ a hx => ?_⟩
  obtain ⟨hiff, h_eq_hyp_7622⟩ := h.artin_galois_iff_lem_134 x hx hδ a
  obtain ⟨hA, hD⟩ := h.witt_subspace_eq_of_mvpoly_poly_lem_350.coreArithmeticDef_2316 x δ θ hδ a hx
  refine ⟨hiff.2 hA, ?_⟩
  rw [h_eq_hyp_7622, h.matrix_linear_eq_lem_3124 x hx]
  have hn : 0 ≤ norm_integral_eq_of_measurable_lem (h.A.F x) + δ := add_nonneg (convex_measure_eq_zero_lem_728 _) hδ.le
  exact hD.trans (mul_le_mul_of_nonneg_right hc hn)

end ConvexMeasureReductionNs

end AnalyticZeroFree.Field
