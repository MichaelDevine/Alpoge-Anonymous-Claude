module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart10
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticNs3832
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370

variable {A : MatrixLinearNs110}

theorem artin_galois_le_lem_1018 (hI : IsArtinGaloisEqPred1330 A) (ℓ : Nat.Primes) {Γ Δ : Type} [Fintype Γ] {E : towerBound → Γ} (hE : MatrixLinearNs1134 E)
    {Z : towerBound → Δ} (hi : Indep E Z) {q y : A.M.F} (hq : ConvexMeasureConeNs2 Z q) (polynomial_rings_eq_lem_1442 : q.integrable_integral_eq_of_tendsto_lem = 0) (hy : ConvexMeasureConeNs2 Z y)
    (hy0 : y.integrable_integral_eq_of_tendsto_lem = 0) (t : ℝ≥0) :
    (A.pl ℓ).b y ((A.pl ℓ).nu_2 (q ⊞₂ t • IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 E)) ≤ (A.pl ℓ).b y ((A.pl ℓ).nu_2 q) := by
  classical
  obtain ⟨B, h_step_hyp_35208, h_step_hyp_11636⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 hE hi
  have hFE : IsMvpolyPolyIdealEqZeroPred12 A.toConvexMeasureNs210 E = B.top A.toConvexMeasureNs210 := by
    unfold IsMvpolyPolyIdealEqZeroPred12 WittSubspaceNs122.top
    rw [h_step_hyp_35208]
  rw [hFE]
  set 𝒦 : Set A.M.F := {x | x.integrable_integral_eq_of_tendsto_lem = 0 ∧ B.ArtinGaloisNs2186 x} with h_step_hyp_28638
  have h_step_hyp_13302 : ConvexMeasureConeNs22 𝒦 := by
    refine ⟨⟨FilteredRingGrading.convex_measure_eq_zero_lem_854, (closed_abs_eq_lem_8 (X := A.M.F) B).1.zero⟩, ?_, ?_⟩
    · intro c x hx
      exact ⟨by rw [FilteredRingGrading.integral_le_lem_12, hx.1, mul_zero], (closed_abs_eq_lem_8 (X := A.M.F) B).1.smul c x hx.2⟩
    · intro x hx x' hx'
      exact ⟨by rw [FilteredRingGrading.convex_measure_eq_lem_1062, hx.1, hx'.1, add_zero], (closed_abs_eq_lem_8 (X := A.M.F) B).1.box x hx.2 x' hx'.2⟩
  have h_mem_hyp_802 : ∀ x ∈ 𝒦, ConvexMeasureConeNs14 x ∧ B.ArtinGaloisNs2186 x := fun x hx => ⟨convex_measure_eq_lem_3976 hx.1, hx.2⟩
  have h_step_hyp_592 : (B.top A.toConvexMeasureNs210).integrable_integral_eq_of_tendsto_lem = 0 := (B.coreArithmeticDef_824 (W := A.toConvexMeasureNs210)).1.integrable_integral_eq_of_tendsto_lem
  have h_eq_zero_hyp_42 : (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210).integrable_integral_eq_of_tendsto_lem = 0 := (B.coreArithmeticDef_824 (W := A.toConvexMeasureNs210)).2.integrable_integral_eq_of_tendsto_lem
  have h_mem_hyp_2986 : t • B.top A.toConvexMeasureNs210 ∈ 𝒦 := h_step_hyp_13302.smul t _ ⟨h_step_hyp_592, (WittSubspaceNs122.matrix_linear_eq_lem_3086 (W := A.toConvexMeasureNs210) B).1⟩
  have h_mem_hyp_3812 : t • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210 ∈ 𝒦 := h_step_hyp_13302.smul t _ ⟨h_eq_zero_hyp_42, (WittSubspaceNs122.matrix_linear_eq_lem_3086 (W := A.toConvexMeasureNs210) B).2⟩
  have h_step_hyp_19256 : B.MatrixLinearNs2764 A.toConvexMeasureNs210 q := ConvexMeasureConeNs2.IsTensorLiouvilleLtPred hq h_step_hyp_11636
  have h_step_hyp_6114 : B.MatrixLinearNs2764 A.toConvexMeasureNs210 y := ConvexMeasureConeNs2.IsTensorLiouvilleLtPred hy h_step_hyp_11636
  have h_step_hyp_57472 : B.MatrixLinearNs2764 A.toConvexMeasureNs210 (0 : A.M.F) := ConvexMeasureConeNs2.IsTensorLiouvilleLtPred ((closed_abs_eq_lem_2 Z).1.zero) h_step_hyp_11636
  have mvpoly_poly_tot_deg_le_lem_206 := convex_measure_eq_lem_2246 h_step_hyp_13302 h_mem_hyp_802 h_mem_hyp_2986 h_mem_hyp_3812 h_step_hyp_19256 h_step_hyp_57472
  have h_step_hyp_43992 := convex_measure_eq_lem_2246 h_step_hyp_13302 h_mem_hyp_802 h_mem_hyp_2986 h_mem_hyp_2986 h_step_hyp_19256 h_step_hyp_57472
  have hnt : B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210 ⊞₂ B.top A.toConvexMeasureNs210 = 0 := ConvexMeasureNs878.convex_measure_eq_zero_lem_12 (W := A.toConvexMeasureNs210) B
  have hsq : norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) ^ 2 + norm_integral_eq_of_measurable_lem (B.top A.toConvexMeasureNs210) ^ 2 + 2 * tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) (B.top A.toConvexMeasureNs210) = 0 := by
    rw [← convex_measure_le_lem_3988, hnt, convex_measure_iff_lem_362]; ring
  have h_abs_hyp_74 : |tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) (B.top A.toConvexMeasureNs210)| ≤ norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) * norm_integral_eq_of_measurable_lem (B.top A.toConvexMeasureNs210) := abs_le_lem_606 _ _
  have hnn : norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) = norm_integral_eq_of_measurable_lem (B.top A.toConvexMeasureNs210) := by
    have IsSumExistsPred28 : -(norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) * norm_integral_eq_of_measurable_lem (B.top A.toConvexMeasureNs210)) ≤
        tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) (B.top A.toConvexMeasureNs210) := by
      linarith [neg_abs_le (tensorLiouvilleDef_126 (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) (B.top A.toConvexMeasureNs210))]
    have matrix_linear_eq_lem_5150 : (norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) - norm_integral_eq_of_measurable_lem (B.top A.toConvexMeasureNs210)) ^ 2 =
        norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) ^ 2 + norm_integral_eq_of_measurable_lem (B.top A.toConvexMeasureNs210) ^ 2 -
          2 * (norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) * norm_integral_eq_of_measurable_lem (B.top A.toConvexMeasureNs210)) := by ring
    have h1 : (norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) - norm_integral_eq_of_measurable_lem (B.top A.toConvexMeasureNs210)) ^ 2 ≤ 0 := by
      rw [matrix_linear_eq_lem_5150]; linarith [hsq, IsSumExistsPred28]
    have h2 : norm_integral_eq_of_measurable_lem (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) - norm_integral_eq_of_measurable_lem (B.top A.toConvexMeasureNs210) = 0 :=
      pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
    linarith
  have h_step_hyp_20384 : tensorLiouvilleDef_126 (B.top A.toConvexMeasureNs210) (B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) = -norm_integral_eq_of_measurable_lem (B.top A.toConvexMeasureNs210) ^ 2 := by
    have h3 := hsq
    rw [hnn] at h3
    rw [convex_measure_eq_lem_500]; linarith
  have hsum : t • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210 ⊞₂ t • B.top A.toConvexMeasureNs210 = 0 := by rw [← convex_measure_eq_lem_5054, hnt, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]
  have hx0 : (q ⊞₂ t • B.top A.toConvexMeasureNs210).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, polynomial_rings_eq_lem_1442, FilteredRingGrading.integral_le_lem_12, h_step_hyp_592]; ring
  have hu0 : (t • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, h_eq_zero_hyp_42, mul_zero]
  have h_ne_zero_hyp_660 : (t • B.top A.toConvexMeasureNs210).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, h_step_hyp_592, mul_zero]
  have hiso : ∀ c : ℝ≥0, dist ((A.pl ℓ).nu_2 (c • t • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210)) ((A.pl ℓ).nu_2 (c • t • B.top A.toConvexMeasureNs210)) =
      c * dist (t • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) (t • B.top A.toConvexMeasureNs210) := by
    intro c
    have hR : (c : ℝ) * dist (t • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) (t • B.top A.toConvexMeasureNs210) =
        dist ((c * t) • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) ((c * t) • B.top A.toConvexMeasureNs210) := by
      rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem, CoreArithmeticNs3666.convex_measure_eq_zero_lem, NNReal.coe_mul, mul_assoc]
    rw [smul_smul, smul_smul, hR]
    by_cases ha : c * t = 0
    · rw [ha, CoreArithmeticNs3666.zero_smul', CoreArithmeticNs3666.zero_smul', dist_self, dist_self]
    · have h_card_lt_hyp_24 : (0 : ℝ) < ((c * t : ℝ≥0) : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha)
      have hxt : (ConvexMeasureNs406.F (Setoid.ker E)).CombinatoricsGraphNs34 := convex_measure_eq_lem_3392 hE.1
      have hxn : ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I).move B.g.1).CombinatoricsGraphNs34 := (convex_measure_eq_lem_3806 B.I).move B.g.2
      have h_step_hyp_25894 : B.top A.toConvexMeasureNs210 = A.F (ConvexMeasureNs406.F (Setoid.ker E)) := by
        unfold WittSubspaceNs122.top; rw [h_step_hyp_35208]
      have h_step_hyp_33538 : B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210 = A.F ((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I).move B.g.1) := by
        unfold WittSubspaceNs122.mvpoly_poly_eq_lem_14 convexMeasureDef_424
        rw [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_zero_lem_816 _ _ (convex_measure_eq_lem_3806 B.I)]
      obtain ⟨ArtinGaloisNs846, hIn⟩ := hxn
      obtain ⟨MatrixLinearNs2282, h_le_hyp_15188⟩ := hxt
      have hpn : (((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I).move B.g.1).tensorLiouvilleDef_6 ((c * t : ℝ≥0) : ℝ)).CombinatoricsGraphNs34 := ⟨ArtinGaloisNs846, hIn.tensorLiouvilleDef_6 h_card_lt_hyp_24⟩
      have matrix_linear_exists_lem_288 : ((ConvexMeasureNs406.F (Setoid.ker E)).tensorLiouvilleDef_6 ((c * t : ℝ≥0) : ℝ)).CombinatoricsGraphNs34 := ⟨MatrixLinearNs2282, h_le_hyp_15188.tensorLiouvilleDef_6 h_card_lt_hyp_24⟩
      have hsn : (c * t) • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210 = A.F (((ConvexMeasureNs406.ArtinGaloisNs2422 ⊤ B.I).move B.g.1).tensorLiouvilleDef_6 ((c * t : ℝ≥0) : ℝ)) := by
        rw [h_step_hyp_33538, A.toConvexMeasureNs210.scale (c * t) _ ha ⟨ArtinGaloisNs846, hIn⟩]
      have hst : (c * t) • B.top A.toConvexMeasureNs210 = A.F ((ConvexMeasureNs406.F (Setoid.ker E)).tensorLiouvilleDef_6 ((c * t : ℝ≥0) : ℝ)) := by
        rw [h_step_hyp_25894, A.toConvexMeasureNs210.scale (c * t) _ ha ⟨MatrixLinearNs2282, h_le_hyp_15188⟩]
      have hm1 : ((c * t) • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, h_eq_zero_hyp_42, mul_zero]
      have matrix_linear_eq_zero_lem_508 : ((c * t) • B.top A.toConvexMeasureNs210).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.integral_le_lem_12, h_step_hyp_592, mul_zero]
      have key := hI ℓ _ _ hpn matrix_linear_exists_lem_288
      rw [← hsn, ← hst, core_arithmetic_eq_zero_lem_808 hm1, core_arithmetic_eq_zero_lem_808 matrix_linear_eq_zero_lem_508] at key
      exact key
  have hip : tensorLiouvilleDef_126 (q ⊞₂ t • B.top A.toConvexMeasureNs210) (t • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) + tensorLiouvilleDef_126 (q ⊞₂ t • B.top A.toConvexMeasureNs210) (t • B.top A.toConvexMeasureNs210) = 0 := by
    have e1 : tensorLiouvilleDef_126 (q ⊞₂ t • B.top A.toConvexMeasureNs210) (t • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) = tensorLiouvilleDef_126 (t • B.top A.toConvexMeasureNs210) (t • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) + tensorLiouvilleDef_126 q 0 := by
      rw [convex_measure_eq_lem_5090 q, ← mvpoly_poly_tot_deg_le_lem_206.2.1, convex_measure_eq_lem_2852]
    have e2 : tensorLiouvilleDef_126 (q ⊞₂ t • B.top A.toConvexMeasureNs210) (t • B.top A.toConvexMeasureNs210) = tensorLiouvilleDef_126 (t • B.top A.toConvexMeasureNs210) (t • B.top A.toConvexMeasureNs210) + tensorLiouvilleDef_126 q 0 := by
      rw [convex_measure_eq_lem_5090 q, ← h_step_hyp_43992.2.1, convex_measure_eq_lem_2852]
    have e0 : tensorLiouvilleDef_126 q (0 : A.M.F) = 0 := by
      have := convex_measure_le_lem_1476 (1 : ℝ≥0) (0 : ℝ≥0) q q
      rw [one_smul, CoreArithmeticNs3666.zero_smul'] at this
      rw [this]; simp
    rw [e1, e2, e0, convex_measure_le_lem_1476, convex_measure_le_lem_1476, h_step_hyp_20384, convex_measure_eq_zero_lem_266]; ring
  have h_step_hyp_306 : tensorLiouvilleDef_126 y (t • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210) = 0 := by
    rw [convex_measure_eq_lem_500]; exact disjoint_eq_zero_lem_6 (convex_measure_eq_lem_3976 hu0) (h_step_hyp_13302.smul t _ ⟨h_eq_zero_hyp_42, (WittSubspaceNs122.matrix_linear_eq_lem_3086 (W := A.toConvexMeasureNs210) B).2⟩).2 h_step_hyp_6114
  have h_step_hyp_16948 : (q ⊞₂ t • B.top A.toConvexMeasureNs210) ⊞₂ t • B.mvpoly_poly_eq_lem_14 A.toConvexMeasureNs210 = q := by
    have := mvpoly_poly_tot_deg_le_lem_206.2.2
    rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2852] at this
    rw [convex_measure_eq_lem_5090 q, this, convex_measure_eq_lem_5090 (t • B.top A.toConvexMeasureNs210), hsum, convex_measure_eq_lem_2438]
  have key := core_arithmetic_le_lem_2494 (A.pl ℓ) hx0 hu0 h_ne_zero_hyp_660 hy0 hsum hiso hip
  rw [h_step_hyp_306, add_zero, h_step_hyp_16948] at key
  exact key

end AnalyticZeroFree
