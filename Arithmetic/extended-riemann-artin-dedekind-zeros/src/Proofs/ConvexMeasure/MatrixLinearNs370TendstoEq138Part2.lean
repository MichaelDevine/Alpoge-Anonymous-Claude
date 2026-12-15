module

public import Proofs.ConvexMeasure.MatrixLinearNs370FlatSum32Part2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
variable {K : Type} [Field K] {M N : ConvexMeasureNs826.{0} K}
theorem ConvexMeasureNs2074.tendsto_eq_lem_138 {V V' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {e : ConvexMeasureNs2026.ConvexMeasureNs20 M}
    (he : ConvexMeasureNs2074 V V' κ θ R e) (hκ : κ ≠ 0) (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N)
    (hd : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 V) (d.convexMeasureDef_370 V')) : ∃ e' : ConvexMeasureNs2026.ConvexMeasureNs20 N, ConvexMeasureNs2074 (d.convexMeasureDef_370 V) (d.convexMeasureDef_370 V') κ θ R e' ∧
      e'.z = d.convexMeasureDef_370 e.z ∧ e'.z' = d.convexMeasureDef_370 e.z' := by
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := convex_measure_exists_lem_440 hd hκ θ R
  have hz : e'.z = d.convexMeasureDef_370 e.z := by rw [matrix_linear_eq_zero_lem_1192.z, he.z]; exact (convex_measure_eq_lem_1796 _ _ _ R κ θ V).symm
  have matrix_le_lem_204 := convex_measure_eq_lem_402 d hd he.abs_le_lem_984.2
  have hip : tensorLiouvilleDef_126 (d.convexMeasureDef_370 e.z) (d.convexMeasureDef_370 e.z') = tensorLiouvilleDef_126 e.z e.z' :=
    FilteredRingGrading.convex_measure_eq_lem_2352 _ _ _ (by rw [convex_measure_eq_lem_500]; exact (matrix_le_lem_204.2.1.trans (convex_measure_eq_lem_500 _ _)).le)
      (he.abs_exists_lem_358 hκ)
  have matrix_linear_eq_lem_3368 : FilteredRingGrading.ConvexMeasureShiftNs e'.z (d.convexMeasureDef_370 e.z') := by
    rw [hz]; exact (d.core_arithmetic_eq_lem_24402 hip).symm.trans ((congrArg d.convexMeasureDef_370 e.matrix_linear_eq_lem_3368).trans d.convex_measure_eq_zero_lem_500)
  exact ⟨e', matrix_linear_eq_zero_lem_1192, hz, matrix_linear_eq_zero_lem_1192.convex_measure_exists_lem_134 matrix_linear_eq_lem_3368 matrix_le_lem_204.1⟩
theorem convex_measure_eq_lem_5610 {e : ConvexMeasureNs2026.ConvexMeasureNs20 M} {e' : ConvexMeasureNs2026.ConvexMeasureNs20 N} (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (hR : e'.R = e.R)
    (hz : e'.z = d.convexMeasureDef_370 e.z) (hz' : e'.z' = d.convexMeasureDef_370 e.z') {S : M.Sub Unit}
    (hS : FilteredRingGrading.ConvexMeasureShiftNs2 e.z e.z' S)
    (hS' : FilteredRingGrading.ConvexMeasureShiftNs2 e'.z e'.z' (d.matrixLinearDef_1292 Unit S)) {m : ℤ} (hm : m ∈ IsMatrixLinearLePred72 e') :
    d.matrixLinearDef_1292 Unit S ⊓ abs_exists_lem_108 e' m = d.matrixLinearDef_1292 Unit (S ⊓ abs_exists_lem_108 e m) := by
  have g := (d.matrixLinearDef_1292 Unit).mono
  have le : ∀ m, d.matrixLinearDef_1292 Unit (S ⊓ abs_exists_lem_108 e m) ≤ d.matrixLinearDef_1292 Unit S ⊓ abs_exists_lem_108 e' m := fun m => by
    unfold abs_exists_lem_108; rw [hz, hz']
    exact le_inf (g inf_le_left)
      (le_inf (g (inf_le_right.trans inf_le_left)) (g (inf_le_right.trans inf_le_right)))
  have hr : IsMatrixLinearLePred72 e' = IsMatrixLinearLePred72 e := by rw [IsMatrixLinearLePred72, IsMatrixLinearLePred72, hR]
  have sum : ∑ m ∈ IsMatrixLinearLePred72 e, val (d.matrixLinearDef_1292 Unit (S ⊓ abs_exists_lem_108 e m)) =
      ∑ m ∈ IsMatrixLinearLePred72 e, val (d.matrixLinearDef_1292 Unit S ⊓ abs_exists_lem_108 e' m) := by
    rw [← hr, ← sum_mem_lem_1604 hS', hr, show val (d.matrixLinearDef_1292 Unit S) = val S from d.matrix_linear_eq_lem_8036 Unit S,
      sum_mem_lem_1604 hS]
    exact Finset.sum_congr rfl fun m _ => d.matrix_linear_eq_lem_8036 Unit _
  exact (ConvexMeasureNs2062.convex_measure_le_lem_460 (le m)
    ((Finset.sum_eq_sum_iff_of_le fun m _ => ConvexMeasureNs2062.convex_measure_le_lem_2072 (le m)).1 sum m (hr ▸ hm)).ge).symm
theorem sum_eq_of_bij_lem {ι : Type} [Fintype ι] {e : ConvexMeasureNs2026.ConvexMeasureNs20 M} {x y : ι → M.F} {z : M.F}
    (hx : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (x i)) (hy : ∀ i, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (y i))
    (hz : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' z) {σ : ℤ → ι → ι} (hσ : ∀ m, Function.Bijective (σ m))
    (h : ∀ i, ∀ m ∈ IsMatrixLinearLePred72 e, ∀ t, (x i).step t ⊓ abs_exists_lem_108 e m = (y (σ m i)).step t ⊓ abs_exists_lem_108 e m) :
    ∑ i, tensorLiouvilleDef_126 (x i) z = ∑ i, tensorLiouvilleDef_126 (y i) z := by
  have step : ∀ a, ∑ i, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((x i).step a)) z = ∑ i, tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((y i).step a)) z :=
    fun a => by
    simp only [sum_mem_lem_316 (hx _ a) hz, sum_mem_lem_316 (hy _ a) hz]
    refine Finset.sum_comm.trans ((Finset.sum_congr rfl fun m hm => ?_).trans Finset.sum_comm)
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      ((Equiv.ofBijective _ (hσ m)).sum_comp fun i => tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator ((y i).step a ⊓ abs_exists_lem_108 e m)) z)
    rw [h i m hm a, Equiv.ofBijective_apply]
  simp only [FilteredRingGrading.integrable_integral_le_lem_6 (x _), FilteredRingGrading.integrable_integral_le_lem_6 (y _)]
  rw [← integral_finsetSum _ fun i _ => FilteredRingGrading.integrable_le_lem_10 _ _,
    ← integral_finsetSum _ fun i _ => FilteredRingGrading.integrable_le_lem_10 _ _]
  congr 1
  ext a
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, step]
private theorem matrix_linear_eventually_lem_138 {J : ℕ} (matrix_eq_zero_lem_168 : 0 < J) (m : ℤ) :
    ∃ σ : Fin J → Fin J, Function.Bijective σ ∧
    ∀ i : Fin J, Int.fract ((((i : ℕ) : ℝ) - m) / J) = ((σ i : ℕ) : ℝ) / J := by
  have hJ' : (0 : ℤ) < J := by exact_mod_cast matrix_eq_zero_lem_168
  have r : ∀ i : Fin J, 0 ≤ (((i : ℕ) : ℤ) - m) % J ∧ (((i : ℕ) : ℤ) - m) % J < J :=
    fun i => ⟨Int.emod_nonneg _ hJ'.ne', Int.emod_lt_of_pos _ hJ'⟩
  refine ⟨fun i => ⟨((((i : ℕ) : ℤ) - m) % J).toNat, by have := r i; omega⟩,
    Finite.injective_iff_bijective.1 fun i i' e => Fin.ext ?_, fun i => ?_⟩
  · have e' : Int.ModEq J (((i : ℕ) : ℤ) - m) (((i' : ℕ) : ℤ) - m) := by
      simp only [Fin.ext_iff] at e
      rw [Int.ModEq, ← Int.toNat_of_nonneg (r i).1, ← Int.toNat_of_nonneg (r i').1, e]
    have := e'.add_right m
    rw [sub_add_cancel, sub_add_cancel, Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at this
    exact_mod_cast this
  · rw [show ((i : ℕ) : ℝ) - m = ((((i : ℕ) : ℤ) - m : ℤ) : ℝ) by push_cast; ring,
      Int.fract_div_intCast_eq_div_intCast_mod]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg (r i).1).symm
variable [Infinite K] {p : ℕ} [Fact p.Prime] {Λ : ConvexMeasureNs412 K} {α α' β β' : M.F}
theorem convex_measure_exists_lem_388 (hM : M.mass_2 = 1) (H : ConvexMeasureFlatNs4 α α' β β') (hβ : FilteredRingGrading.ConvexMeasureShiftNs β' β)
    (ξ : ConvexMeasureNs1422 Λ M) (hξ : ∀ t, FilteredRingGrading.WittSubspacePointsNs4 (α ⊞₂ β) (α' ⊞₂ β') (ξ.convex_measure_eq_lem_120 t)) (s : OnePoint K)
    (d : ConvexMeasureNs826.ConvexMeasureNs2184 M N) (hd : FilteredRingGrading.ConvexMeasureShiftNs (d.convexMeasureDef_370 (α ⊞₂ β)) (d.convexMeasureDef_370 (α' ⊞₂ β'))) (z : N.F)
    (hz : FilteredRingGrading.WittSubspacePointsNs4 (d.convexMeasureDef_370 (α ⊞₂ β)) (d.convexMeasureDef_370 (α' ⊞₂ β')) z) {ε : ℝ} (hε : 0 < ε) :
    ∃ h_step_hyp_9558 : ℕ, ∀ ϱ ≥ h_step_hyp_9558, ∀ j, ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      tensorLiouvilleDef_126 (d.convexMeasureDef_370 (ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p hβ j θ ϱ))) z - ε ≤
        tensorLiouvilleDef_126 (d.convexMeasureDef_370 (ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p H.prop_fld_1302 j θ ϱ))) z := by
  have n0 := convex_measure_eq_zero_lem_728 z
  obtain ⟨h_step_hyp_9558, J, matrix_eq_zero_lem_168, sum_ne_zero_of_abs_lem⟩ := sum_exists_lem_186 (p := p) hM H hβ ξ hξ s (ε := ε / (norm_integral_eq_of_measurable_lem z + 1))
    (div_pos hε (by linarith))
  refine ⟨h_step_hyp_9558, fun ϱ h_lt_hyp_82 j => ?_⟩
  obtain ⟨e, c, κ, R, hκ, he, coreArithmeticDef_1216, hsum⟩ := sum_ne_zero_of_abs_lem ϱ h_lt_hyp_82 j
  obtain ⟨e', matrix_linear_eq_zero_lem_1192, hz₁, hz₂⟩ := he.tendsto_eq_lem_138 hκ d hd
  have ke : ∀ {X}, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' X → FilteredRingGrading.WittSubspacePointsNs4 e'.z e'.z' (d.convexMeasureDef_370 X) := fun hX => by
    rw [hz₁, hz₂]; exact (convex_measure_eq_lem_402 d (hz₁ ▸ hz₂ ▸ e'.matrix_linear_eq_lem_3368) hX).1
  have h_step_hyp_57360 : ∀ t, FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' (ξ.convex_measure_eq_lem_120 t) := fun t => he.polynomial_rings_prop_lem_2038 (hξ t)
  have h_eq_hyp_7096 := fun τ => H.convex_measure_eq_lem_5530 (p := p) he j τ ϱ
  have convex_measure_eq_lem_6468 := fun {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} (hc : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' c.z ∧ FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' c.z') =>
    ξ.convex_measure_prop_lem_1604 j s c e.matrix_linear_eq_lem_3368 h_step_hyp_57360 hc.1 hc.2
  choose σ hσ hfr using matrix_linear_eventually_lem_138 matrix_eq_zero_lem_168
  have perm := sum_eq_of_bij_lem (x := fun i => d.convexMeasureDef_370 (ξ.convexMeasureDef_436 j s (c i)))
    (y := fun k : Fin J => d.convexMeasureDef_370 (ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p H.prop_fld_1302 j ((k : ℕ) / J) ϱ)))
    (fun i => ke (convex_measure_eq_lem_6468 (coreArithmeticDef_1216 i).polynomial_rings_prop_lem_2038)) (fun k => ke (convex_measure_eq_lem_6468 (h_eq_hyp_7096 _))) (matrix_linear_eq_zero_lem_1192.polynomial_rings_prop_lem_2038 hz) hσ fun i m hm t => by
      have gp := fun {c : ConvexMeasureNs2026.ConvexMeasureNs20 M} hc => convex_measure_eq_lem_5610 d (matrix_linear_eq_zero_lem_1192.range.trans he.range.symm) hz₁ hz₂
        (convex_measure_eq_lem_6468 (c := c) hc t) (ke (convex_measure_eq_lem_6468 hc) t) hm
      rw [ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_1106, ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_lem_1106, gp (coreArithmeticDef_1216 i).polynomial_rings_prop_lem_2038, gp (h_eq_hyp_7096 _),
        matrix_linear_eq_lem_7860 j s ξ h_step_hyp_57360 (coreArithmeticDef_1216 i).polynomial_rings_prop_lem_2038 (h_eq_hyp_7096 _)
          (fun t => by simpa only [hfr m i] using (coreArithmeticDef_1216 i).eq m t) t]
  have bound : ∀ x y, tensorLiouvilleDef_126 (d.convexMeasureDef_370 x) z ≤ tensorLiouvilleDef_126 (d.convexMeasureDef_370 y) z + norm_integral_eq_of_measurable_lem z * dist y x := fun x y => by
    have := d.convex_measure_le_lem_844.dist_le_mul x y
    rw [NNReal.coe_one, one_mul] at this
    rw [convex_measure_eq_lem_500, convex_measure_eq_lem_500 (d.convexMeasureDef_370 y)]
    nlinarith [convex_measure_le_lem_66 z (d.convexMeasureDef_370 x) (d.convexMeasureDef_370 y), dist_comm x y]
  have q : norm_integral_eq_of_measurable_lem z * (J * (ε / (norm_integral_eq_of_measurable_lem z + 1))) ≤ J * ε := by
    rw [mul_left_comm, ← mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by linarith)).2 (by nlinarith)) (by positivity)
  by_contra! hn
  have lt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, matrix_eq_zero_lem_168⟩, Finset.mem_univ _⟩ fun (i : Fin J) _ =>
    hn ((i : ℕ) / J) ⟨by positivity, (div_lt_one (by exact_mod_cast matrix_eq_zero_lem_168)).2 (by exact_mod_cast i.2)⟩
  have hs := Finset.sum_le_sum fun (i : Fin J) (_ : i ∈ Finset.univ) =>
    bound (ξ.convexMeasureDef_436 j s (convexMeasureDef_230 p hβ j ((i : ℕ) / J) ϱ)) (ξ.convexMeasureDef_436 j s (c i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, perm] at hs
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at lt
  linarith [mul_le_mul_of_nonneg_left hsum n0]
end PlacedTensorLiouville.MatrixLinearNs370
