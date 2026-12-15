module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart10
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart26
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L}

theorem artin_galois_le_lem_1018 (hI : IsArtinGaloisEqPred1330 h) (p : CoreArithmeticNs226 L) {Γ Δ : Type} [Fintype Γ] {E : towerBound → Γ} (hE : MatrixLinearNs1134 E)
    {Z : towerBound → Δ} (hi : Indep E Z) {q y : h.W.M.F} (hq : ConvexMeasureConeNs2 Z q) (polynomial_rings_eq_lem_1442 : ConvexMeasureConeNs14 q) (hy : ConvexMeasureConeNs2 Z y)
    (hy0 : ConvexMeasureConeNs14 y) (t : ℝ≥0) :
    (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2 (q ⊞₂ t • IsMvpolyPolyIdealEqZeroPred12 h.W E)) ≤ (h.norm_iff_lem p).b y ((h.norm_iff_lem p).nu_2 q) := by
  classical
  haveI : h.W.IsDense := Ext.artin_galois_eq_lem_1964 h.toExt
  obtain ⟨B, h_step_hyp_35208, h_step_hyp_11636⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 hE hi
  have hFE : IsMvpolyPolyIdealEqZeroPred12 h.W E = B.top h.W := by
    unfold IsMvpolyPolyIdealEqZeroPred12 WittSubspaceNs122.top
    rw [h_step_hyp_35208]
  rw [hFE]
  have hcone := Ext.convex_measure_prop_lem_88 h.toExt
  have h_le_hyp_5716 : ConvexMeasureConeNs14 (B.top h.W) := (B.coreArithmeticDef_824 (W := h.W)).1
  have h_step_hyp_57394 : ConvexMeasureConeNs14 (B.mvpoly_poly_eq_lem_14 h.W) := (B.coreArithmeticDef_824 (W := h.W)).2
  have val_fld_4070 : ConvexMeasureConeNs14 (0 : h.W.M.F) := by
    have h0 := hcone.2.2 0 _ h_le_hyp_5716
    rwa [CoreArithmeticNs3666.zero_smul'] at h0
  set 𝒦 : Set h.W.M.F := {x | ConvexMeasureConeNs14 x ∧ B.ArtinGaloisNs2186 x}
  have h_step_hyp_13302 : ConvexMeasureConeNs22 𝒦 := by
    refine ⟨⟨val_fld_4070, (closed_abs_eq_lem_8 (X := h.W.M.F) B).1.zero⟩, ?_, ?_⟩
    · intro c x hx
      exact ⟨hcone.2.2 c x hx.1, (closed_abs_eq_lem_8 (X := h.W.M.F) B).1.smul c x hx.2⟩
    · intro x hx x' hx'
      exact ⟨hcone.2.1 x x' hx.1 hx'.1, (closed_abs_eq_lem_8 (X := h.W.M.F) B).1.box x hx.2 x' hx'.2⟩
  have h_mem_hyp_802 : ∀ x ∈ 𝒦, ConvexMeasureConeNs14 x ∧ B.ArtinGaloisNs2186 x := fun x hx => hx
  have h_step_hyp_592 : (B.top h.W).integrable_integral_eq_of_tendsto_lem = 0 := h_le_hyp_5716.integrable_integral_eq_of_tendsto_lem
  have h_eq_zero_hyp_42 : (B.mvpoly_poly_eq_lem_14 h.W).integrable_integral_eq_of_tendsto_lem = 0 := h_step_hyp_57394.integrable_integral_eq_of_tendsto_lem
  have h_mem_hyp_2986 : t • B.top h.W ∈ 𝒦 := h_step_hyp_13302.smul t _ ⟨h_le_hyp_5716, (WittSubspaceNs122.matrix_linear_eq_lem_3086 (W := h.W) B).1⟩
  have h_mem_hyp_3812 : t • B.mvpoly_poly_eq_lem_14 h.W ∈ 𝒦 := h_step_hyp_13302.smul t _ ⟨h_step_hyp_57394, (WittSubspaceNs122.matrix_linear_eq_lem_3086 (W := h.W) B).2⟩
  have h_step_hyp_19256 : B.MatrixLinearNs2764 h.W q := ConvexMeasureConeNs2.IsTensorLiouvilleLtPred hq h_step_hyp_11636
  have h_step_hyp_57472 : B.MatrixLinearNs2764 h.W (0 : h.W.M.F) := ConvexMeasureConeNs2.IsTensorLiouvilleLtPred ((closed_abs_eq_lem_2 Z).1.zero) h_step_hyp_11636
  have h_step_hyp_6114 : B.MatrixLinearNs2764 h.W y := ConvexMeasureConeNs2.IsTensorLiouvilleLtPred hy h_step_hyp_11636
  have mvpoly_poly_tot_deg_le_lem_206 := convex_measure_eq_lem_2246 h_step_hyp_13302 h_mem_hyp_802 h_mem_hyp_2986 h_mem_hyp_3812 h_step_hyp_19256 h_step_hyp_57472
  have h_step_hyp_43992 := convex_measure_eq_lem_2246 h_step_hyp_13302 h_mem_hyp_802 h_mem_hyp_2986 h_mem_hyp_2986 h_step_hyp_19256 h_step_hyp_57472
  have hnt : B.mvpoly_poly_eq_lem_14 h.W ⊞₂ B.top h.W = 0 := ConvexMeasureNs878.convex_measure_eq_zero_lem_12 (W := h.W) B
  have hsq : norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 h.W) ^ 2 + norm_integral_eq_of_measurable_lem (B.top h.W) ^ 2 + 2 * tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 h.W) (B.top h.W) = 0 := by
    rw [← convex_measure_le_lem_3988, hnt, convex_measure_iff_lem_362]; ring
  have h_abs_hyp_74 : |tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 h.W) (B.top h.W)| ≤ norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 h.W) * norm_integral_eq_of_measurable_lem (B.top h.W) := abs_le_lem_606 _ _
  have hnn : norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 h.W) = norm_integral_eq_of_measurable_lem (B.top h.W) := by
    have IsSumExistsPred28 : -(norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 h.W) * norm_integral_eq_of_measurable_lem (B.top h.W)) ≤ tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 h.W) (B.top h.W) := by
      linarith [neg_abs_le (tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 h.W) (B.top h.W))]
    have matrix_linear_eq_lem_5150 : (norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 h.W) - norm_integral_eq_of_measurable_lem (B.top h.W)) ^ 2 =
        norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 h.W) ^ 2 + norm_integral_eq_of_measurable_lem (B.top h.W) ^ 2 - 2 * (norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 h.W) * norm_integral_eq_of_measurable_lem (B.top h.W)) := by ring
    have h1 : (norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 h.W) - norm_integral_eq_of_measurable_lem (B.top h.W)) ^ 2 ≤ 0 := by
      rw [matrix_linear_eq_lem_5150]; linarith [hsq, IsSumExistsPred28]
    have h2 : norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 h.W) - norm_integral_eq_of_measurable_lem (B.top h.W) = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
    linarith
  have h_step_hyp_20384 : tensorLiouvilleDef_126 (B.top h.W) (B.mvpoly_poly_eq_lem_14 h.W) = -norm_integral_eq_of_measurable_lem (B.top h.W) ^ 2 := by
    have h3 := hsq
    rw [hnn] at h3
    rw [convex_measure_eq_lem_500]; linarith
  have hsum : t • B.mvpoly_poly_eq_lem_14 h.W ⊞₂ t • B.top h.W = 0 := by rw [← convex_measure_eq_lem_5054, hnt, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]
  have hx0 : (q ⊞₂ t • B.top h.W).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [FilteredRingGrading.convex_measure_eq_lem_1062, polynomial_rings_eq_lem_1442.integrable_integral_eq_of_tendsto_lem, FilteredRingGrading.integral_le_lem_12, h_step_hyp_592]; ring
  have hu0 : (t • B.mvpoly_poly_eq_lem_14 h.W).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, h_eq_zero_hyp_42, mul_zero]
  have h_ne_zero_hyp_660 : (t • B.top h.W).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, h_step_hyp_592, mul_zero]
  have hiso : ∀ c : ℝ≥0, dist ((h.norm_iff_lem p).nu_2 (c • t • B.mvpoly_poly_eq_lem_14 h.W)) ((h.norm_iff_lem p).nu_2 (c • t • B.top h.W)) =
      c * dist (t • B.mvpoly_poly_eq_lem_14 h.W) (t • B.top h.W) := by
    intro c
    have hR : (c : ℝ) * dist (t • B.mvpoly_poly_eq_lem_14 h.W) (t • B.top h.W) =
        dist ((c * t) • B.mvpoly_poly_eq_lem_14 h.W) ((c * t) • B.top h.W) := by
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_mul, mul_assoc]
    rw [smul_smul, smul_smul, hR]
    by_cases ha : c * t = 0
    · rw [ha, CoreArithmeticNs3666.zero_smul', CoreArithmeticNs3666.zero_smul', dist_self, dist_self]
    · have h_card_lt_hyp_24 : (0 : ℝ) < ((c * t : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha)
      have hxt : (ConvexMeasureNs406.F (Setoid.ker E)).CombinatoricsGraphNs34 := convex_measure_eq_lem_3392 hE.1
      have hxn : ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I).move B.g.1).CombinatoricsGraphNs34 := (convex_measure_eq_lem_3806 B.I).move B.g.2
      have h_step_hyp_25894 : B.top h.W = h.W.F (ConvexMeasureNs406.F (Setoid.ker E)) := by
        unfold WittSubspaceNs122.top; rw [h_step_hyp_35208]
      have h_step_hyp_33538 : B.mvpoly_poly_eq_lem_14 h.W = h.W.F ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I).move B.g.1) := by
        unfold WittSubspaceNs122.mvpoly_poly_eq_lem_14 convexMeasureDef_424
        rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_zero_lem_816 _ _ (convex_measure_eq_lem_3806 B.I)]
      obtain ⟨ArtinGaloisNs846, hIn⟩ := hxn
      obtain ⟨MatrixLinearNs2282, h_le_hyp_15188⟩ := hxt
      have hpn : (((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I).move B.g.1).tensorLiouvilleDef_6 ((c * t : ℝ≥0) : ℝ)).CombinatoricsGraphNs34 := ⟨ArtinGaloisNs846, hIn.tensorLiouvilleDef_6 h_card_lt_hyp_24⟩
      have matrix_linear_exists_lem_288 : ((ConvexMeasureNs406.F (Setoid.ker E)).tensorLiouvilleDef_6 ((c * t : ℝ≥0) : ℝ)).CombinatoricsGraphNs34 := ⟨MatrixLinearNs2282, h_le_hyp_15188.tensorLiouvilleDef_6 h_card_lt_hyp_24⟩
      have hsn : (c * t) • B.mvpoly_poly_eq_lem_14 h.W = h.W.F (((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I).move B.g.1).tensorLiouvilleDef_6 ((c * t : ℝ≥0) : ℝ)) := by
        rw [h_step_hyp_33538, h.W.scale (c * t) _ ha ⟨ArtinGaloisNs846, hIn⟩]
      have hst : (c * t) • B.top h.W = h.W.F ((ConvexMeasureNs406.F (Setoid.ker E)).tensorLiouvilleDef_6 ((c * t : ℝ≥0) : ℝ)) := by
        rw [h_step_hyp_25894, h.W.scale (c * t) _ ha ⟨MatrixLinearNs2282, h_le_hyp_15188⟩]
      have hm1 : ((c * t) • B.mvpoly_poly_eq_lem_14 h.W).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, h_eq_zero_hyp_42, mul_zero]
      have matrix_linear_eq_zero_lem_508 : ((c * t) • B.top h.W).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, h_step_hyp_592, mul_zero]
      have key := hI p _ _ hpn matrix_linear_exists_lem_288
      rw [← hsn, ← hst, core_arithmetic_eq_zero_lem_808 hm1, core_arithmetic_eq_zero_lem_808 matrix_linear_eq_zero_lem_508] at key
      exact key
  have hip : tensorLiouvilleDef_126 (q ⊞₂ t • B.top h.W) (t • B.mvpoly_poly_eq_lem_14 h.W) + tensorLiouvilleDef_126 (q ⊞₂ t • B.top h.W) (t • B.top h.W) = 0 := by
    have e1 : tensorLiouvilleDef_126 (q ⊞₂ t • B.top h.W) (t • B.mvpoly_poly_eq_lem_14 h.W) = tensorLiouvilleDef_126 (t • B.top h.W) (t • B.mvpoly_poly_eq_lem_14 h.W) + tensorLiouvilleDef_126 q 0 := by
      rw [convex_measure_eq_lem_5090 q, ← mvpoly_poly_tot_deg_le_lem_206.2.1, convex_measure_eq_lem_2852]
    have e2 : tensorLiouvilleDef_126 (q ⊞₂ t • B.top h.W) (t • B.top h.W) = tensorLiouvilleDef_126 (t • B.top h.W) (t • B.top h.W) + tensorLiouvilleDef_126 q 0 := by
      rw [convex_measure_eq_lem_5090 q, ← h_step_hyp_43992.2.1, convex_measure_eq_lem_2852]
    have e0 : tensorLiouvilleDef_126 q (0 : h.W.M.F) = 0 := by
      have := convex_measure_le_lem_1476 (1 : ℝ≥0) (0 : ℝ≥0) q q
      rw [one_smul, CoreArithmeticNs3666.zero_smul'] at this
      rw [this]; simp
    rw [e1, e2, e0, convex_measure_le_lem_1476, convex_measure_le_lem_1476, h_step_hyp_20384, convex_measure_eq_zero_lem_266]; ring
  have h_step_hyp_306 : tensorLiouvilleDef_126 y (t • B.mvpoly_poly_eq_lem_14 h.W) = 0 := by
    rw [convex_measure_eq_lem_500]; exact disjoint_eq_zero_lem_6 h_mem_hyp_3812.1 h_mem_hyp_3812.2 h_step_hyp_6114
  have h_step_hyp_16948 : (q ⊞₂ t • B.top h.W) ⊞₂ t • B.mvpoly_poly_eq_lem_14 h.W = q := by
    have := mvpoly_poly_tot_deg_le_lem_206.2.2
    rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2852] at this
    rw [convex_measure_eq_lem_5090 q, this, convex_measure_eq_lem_5090 (t • B.top h.W), hsum, convex_measure_eq_lem_2438]
  have key := core_arithmetic_le_lem_2494 (h.norm_iff_lem p) hx0 hu0 h_ne_zero_hyp_660 hy0.integrable_integral_eq_of_tendsto_lem hsum hiso hip
  rw [h_step_hyp_306, add_zero, h_step_hyp_16948] at key
  exact key

end AnalyticZeroFree.Field.Quantitative
