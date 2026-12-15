module

public import Proofs.ConvexMeasure.MatrixLinearNs370FlatSum32

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K}

theorem ConvexMeasureNs2074.tendsto_eq_lem_138 {V V' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {e : ConvexMeasureNs2026.ConvexMeasureNs20 M} (he : ConvexMeasureNs2074 V V' κ θ R e)
    (hκ : κ ≠ 0) (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (hd : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 V) (d.convexMeasureDef_370 V')) :
    ∃ e' : ConvexMeasureNs2026.ConvexMeasureNs20 N, ConvexMeasureNs2074 (d.convexMeasureDef_370 V) (d.convexMeasureDef_370 V') κ θ R e' ∧ e'.z = d.convexMeasureDef_370 e.z ∧ e'.z' = d.convexMeasureDef_370 e.z' := by
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := convex_measure_exists_lem_440 hd hκ θ R
  have hz : e'.z = d.convexMeasureDef_370 e.z := by
    rw [matrix_linear_eq_zero_lem_1192.z, he.z]
    exact (convex_measure_eq_lem_1796 _ _ _ R κ θ V).symm
  obtain ⟨polynomial_rings_prop_lem_2038, prod, -⟩ := convex_measure_eq_lem_402 d hd he.abs_le_lem_984.2
  refine ⟨e', matrix_linear_eq_zero_lem_1192, hz, matrix_linear_eq_zero_lem_1192.convex_measure_exists_lem_134 (convex_measure_eq_zero_lem_138 ?_ ?_) polynomial_rings_prop_lem_2038⟩
  · rw [hz, convex_measure_eq_lem_2442, convex_measure_eq_lem_2442, (convex_measure_eq_lem_916 e.matrix_linear_eq_lem_3368).1]
  · rw [hz, convex_measure_eq_lem_2442, ← (convex_measure_eq_lem_916 e.matrix_linear_eq_lem_3368).2.1]
    exact (FilteredRingGrading.convex_measure_eq_lem_2352 _ _ _ (by rw [convex_measure_eq_lem_500, convex_measure_eq_lem_500 V]; exact prod.le) (he.abs_exists_lem_358 hκ)).le

theorem convex_measure_eq_lem_5610 {e : ConvexMeasureNs2026.ConvexMeasureNs20 M} {e' : ConvexMeasureNs2026.ConvexMeasureNs20 N} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (hR : e'.R = e.R) (hz : e'.z = d.convexMeasureDef_370 e.z)
    (hz' : e'.z' = d.convexMeasureDef_370 e.z') {S : M.Sub Unit} (hS : FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S)
    (hS' : FilteredRingGrading.ConvexMeasureShiftNs2 e'.z e'.z' (d.matrixLinearDef_1292 Unit S)) {m : ℤ} (hm : m ∈ IsMatrixLinearLePred72 e') :
    d.matrixLinearDef_1292 Unit S ⊓ abs_exists_lem_108 e' m = d.matrixLinearDef_1292 Unit (S ⊓ abs_exists_lem_108 e m) := by
  have le : ∀ m, d.matrixLinearDef_1292 Unit (S ⊓ abs_exists_lem_108 e m) ≤ d.matrixLinearDef_1292 Unit S ⊓ abs_exists_lem_108 e' m := fun m => by
    rw [abs_exists_lem_108, abs_exists_lem_108, hz, hz']
    exact ((d.matrixLinearDef_1292 Unit).monotone.map_inf_le _ _).trans (inf_le_inf_left _ ((d.matrixLinearDef_1292 Unit).monotone.map_inf_le _ _))
  have sum : ∑ m ∈ IsMatrixLinearLePred72 e', val (d.matrixLinearDef_1292 Unit (S ⊓ abs_exists_lem_108 e m)) = ∑ m ∈ IsMatrixLinearLePred72 e', val (d.matrixLinearDef_1292 Unit S ⊓ abs_exists_lem_108 e' m) := by
    rw [← sum_mem_lem_1604 hS', IsMatrixLinearLePred72, hR]
    simp only [ConvexMeasureNs826.convex_measure_eq_lem_1920, d.matrix_linear_eq_lem_8036]
    exact (sum_mem_lem_1604 hS).symm
  exact (ConvexMeasureNs2062.convex_measure_le_lem_460 (le m)
    ((Finset.sum_eq_sum_iff_of_le fun m _ => ConvexMeasureNs2062.convex_measure_le_lem_2072 (le m)).1 sum m hm).ge).symm

theorem sum_eq_of_bij_lem {ι : Type} [Fintype ι] {e : ConvexMeasureNs2026.ConvexMeasureNs20 M} {x y : ι → M.F} {z : M.F}
    (hx : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (x i)) (hy : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (y i)) (hz : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' z)
    {σ : ℤ → ι → ι} (hσ : ∀ m, Function.Bijective (σ m))
    (h : ∀ i, ∀ m ∈ IsMatrixLinearLePred72 e, ∀ t, (x i).step t ⊓ abs_exists_lem_108 e m = (y (σ m i)).step t ⊓ abs_exists_lem_108 e m) :
    ∑ i, tensorLiouvilleDef_126 (x i) z = ∑ i, tensorLiouvilleDef_126 (y i) z := by
  rw [Finset.sum_congr rfl fun i _ => FilteredRingGrading.integrable_integral_le_lem_6 (x i) z,
    Finset.sum_congr rfl fun i _ => FilteredRingGrading.integrable_integral_le_lem_6 (y i) z,
    ← integral_finsetSum _ fun i _ => FilteredRingGrading.integrable_le_lem_10 _ z,
    ← integral_finsetSum _ fun i _ => FilteredRingGrading.integrable_le_lem_10 _ z]
  congr 1
  ext t
  simp only [Finset.sum_sub_distrib, sum_mem_lem_316 (hx _ t) hz, sum_mem_lem_316 (hy _ t) hz]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [h _ m hm]
  exact (hσ m).sum_comp fun i => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((y i).step t ⊓ abs_exists_lem_108 e m)) z

private theorem matrix_linear_eventually_lem_138 {J : ℕ} (matrix_eq_zero_lem_168 : 0 < J) (m : ℤ) : ∃ σ : Fin J → Fin J, Function.Bijective σ ∧
    ∀ i : Fin J, Int.fract ((((i : ℕ) : ℝ) - m) / J) = ((σ i : ℕ) : ℝ) / J := by
  have hJ' : (0 : ℤ) < J := Nat.cast_pos.2 matrix_eq_zero_lem_168
  have nonneg : ∀ k : ℤ, 0 ≤ k % J := fun k => Int.emod_nonneg k hJ'.ne'
  refine ⟨fun i => ⟨(((i : ℕ) - m) % J).toNat, (Int.toNat_lt (nonneg _)).2 (Int.emod_lt_of_pos _ hJ')⟩,
    Finite.injective_iff_bijective.1 fun i i' h => Fin.ext ?_, fun i => ?_⟩
  · have e : (((i : ℕ) : ℤ) - m) % J = ((i' : ℕ) - m) % J := by
      have := congrArg (fun k : Fin J => ((k : ℕ) : ℤ)) h
      simpa only [Int.toNat_of_nonneg (nonneg _)] using this
    have e' := Int.ModEq.add_right m e
    rw [sub_add_cancel, sub_add_cancel] at e'
    exact Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 e') i.2 i'.2
  · rw [← Int.cast_natCast (R := ℝ) (Int.toNat _), Int.toNat_of_nonneg (nonneg _),
      ← Int.fract_div_intCast_eq_div_intCast_mod]
    push_cast
    rfl

variable [Infinite K] {p : ℕ} [Fact p.Prime] {Λ : ConvexMeasureNs412 K} {α α' β β' : M.F}
theorem convex_measure_exists_lem_388 (hM : M.mass_2 = 1) (H : ConvexMeasureFlatNs4 α α' β β') (hβ : FilteredRingGrading.ConvexMeasureShiftNs β' β) (ξ : ConvexMeasureNs1422 Λ M)
    (hξ : ∀ t, FilteredRingGrading.WittSubspacePointsNs4 (α ⊞₂ β) (α' ⊞₂ β') (ξ.convex_measure_eq_lem_120 t)) (s : OnePoint K) (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N)
    (hd : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 (α ⊞₂ β)) (d.convexMeasureDef_370 (α' ⊞₂ β'))) (z : N.F)
    (hz : FilteredRingGrading.WittSubspacePointsNs4 (d.convexMeasureDef_370 (α ⊞₂ β)) (d.convexMeasureDef_370 (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ h_step_hyp_9558 : ℕ, ∀ ϱ ≥ h_step_hyp_9558, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      tensorLiouvilleDef_126 (d.convexMeasureDef_370 (ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p hβ j θ ϱ))) z - ε ≤ tensorLiouvilleDef_126 (d.convexMeasureDef_370 (ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p H.prop_fld_1302 j θ ϱ))) z := by
  have hn := convex_measure_eq_zero_lem_728 z
  obtain ⟨h_step_hyp_9558, J, matrix_eq_zero_lem_168, main⟩ := sum_exists_lem_186 (p := p) hM H hβ ξ hξ s (show 0 < ε / (norm_integral_eq_of_measurable_lem z + 1) by positivity)
  refine ⟨h_step_hyp_9558, fun ϱ h_lt_hyp_82 j => ?_⟩
  obtain ⟨e, c, κ, R, hκ, he, hc, sum_ne_zero_of_abs_lem⟩ := main ϱ h_lt_hyp_82 j
  obtain ⟨e', matrix_linear_eq_zero_lem_1192, complexAnalyticDef_58, h_eq_hyp_2044⟩ := he.tendsto_eq_lem_138 hκ d hd
  have h_step_hyp_30254 : ∀ t, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (ξ.convex_measure_eq_lem_120 t) := fun t => he.polynomial_rings_prop_lem_2038 (hξ t)
  have IsNormNormLePred := fun i => ξ.convex_measure_prop_lem_1604 j s (c i) e.matrix_linear_eq_lem_3368 h_step_hyp_30254 (hc i).polynomial_rings_prop_lem_2038.1 (hc i).polynomial_rings_prop_lem_2038.2
  have matrixLinearDef_800 := fun θ => ξ.convex_measure_prop_lem_1604 j s (convexMeasureDef_230 p H.prop_fld_1302 j θ ϱ) e.matrix_linear_eq_lem_3368 h_step_hyp_30254 (H.convex_measure_eq_lem_5530 he j θ ϱ).1
    (H.convex_measure_eq_lem_5530 he j θ ϱ).2
  have down : ∀ {x : M.F}, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' x → FilteredRingGrading.WittSubspacePointsNs4 e'.z e'.z' (d.convexMeasureDef_370 x) := fun hx => by
    have matrix_linear_eq_lem_3368 := e'.matrix_linear_eq_lem_3368
    rw [complexAnalyticDef_58, h_eq_hyp_2044] at matrix_linear_eq_lem_3368 ⊢
    exact (convex_measure_eq_lem_402 d matrix_linear_eq_lem_3368 hx).1
  choose σ hσ fract using matrix_linear_eventually_lem_138 matrix_eq_zero_lem_168
  have perm : ∑ i, tensorLiouvilleDef_126 (d.convexMeasureDef_370 (ξ.convexMeasureDef_436 j s (c i))) z =
      ∑ i : Fin J, tensorLiouvilleDef_126 (d.convexMeasureDef_370 (ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p H.prop_fld_1302 j ((i : ℕ) / J) ϱ))) z := by
    refine sum_eq_of_bij_lem (fun i => down (IsNormNormLePred i)) (fun i => down (matrixLinearDef_800 _)) (matrix_linear_eq_zero_lem_1192.polynomial_rings_prop_lem_2038 hz) hσ fun i m hm t => ?_
    have hR := matrix_linear_eq_zero_lem_1192.range.trans he.range.symm
    refine (convex_measure_eq_lem_5610 d hR complexAnalyticDef_58 h_eq_hyp_2044 (IsNormNormLePred i t) (down (IsNormNormLePred i) t) hm).trans
      (Eq.trans ?_ (convex_measure_eq_lem_5610 d hR complexAnalyticDef_58 h_eq_hyp_2044 (matrixLinearDef_800 _ t) (down (matrixLinearDef_800 _) t) hm).symm)
    rw [matrix_linear_eq_lem_7860 j s ξ h_step_hyp_30254 (hc i).polynomial_rings_prop_lem_2038 (H.convex_measure_eq_lem_5530 he j _ ϱ) ((hc i).eq m), fract]
  have term : ∀ i : Fin J, tensorLiouvilleDef_126 (d.convexMeasureDef_370 (ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p hβ j ((i : ℕ) / J) ϱ))) z - tensorLiouvilleDef_126 (d.convexMeasureDef_370 (ξ.convexMeasureDef_436 j s (c i))) z ≤
      norm_integral_eq_of_measurable_lem z * dist (ξ.convexMeasureDef_436 j s (c i)) (ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p hβ j ((i : ℕ) / J) ϱ)) := fun i => by
    rw [convex_measure_eq_lem_500 _ z, convex_measure_eq_lem_500 _ z, dist_comm]
    refine (convex_measure_le_lem_66 _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hn)
    simpa using (convex_measure_eq_lem_5392 d).dist_le_mul _ _
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => term i
  rw [Finset.sum_sub_distrib, perm, ← Finset.mul_sum] at sum
  have small : norm_integral_eq_of_measurable_lem z * (J * (ε / (norm_integral_eq_of_measurable_lem z + 1))) ≤ J * ε := by
    rw [mul_left_comm, ← mul_div_assoc]
    gcongr
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (s := Finset.univ) ⟨⟨0, matrix_eq_zero_lem_168⟩, Finset.mem_univ _⟩
    (f := fun i : Fin J => tensorLiouvilleDef_126 (d.convexMeasureDef_370 (ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p hβ j ((i : ℕ) / J) ϱ))) z - ε)
    (g := fun i : Fin J => tensorLiouvilleDef_126 (d.convexMeasureDef_370 (ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p H.prop_fld_1302 j ((i : ℕ) / J) ϱ))) z) (by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left sum_ne_zero_of_abs_lem hn])
  exact ⟨_, ⟨by positivity, (div_lt_one (Nat.cast_pos.2 matrix_eq_zero_lem_168)).2 (Nat.cast_lt.2 i.2)⟩, hi⟩

end PlacedTensorLiouville.MatrixLinearNs370
