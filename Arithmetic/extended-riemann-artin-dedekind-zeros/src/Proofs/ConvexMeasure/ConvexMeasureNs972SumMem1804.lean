module

public import Proofs.CoreArithmetic.CoreArithmeticNs182CoreArithmeticLt
public import Proofs.CoreArithmetic.ConvexMeasureNs222CoreArithmeticLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart57
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart83
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCompConvexMeasureLePart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmeticMemPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSubPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart59
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart4
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleRingConvexMeasure370Part2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.ConvexMeasureNs972

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs1810.ConvexMeasureNs222 ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem sum_mem_lem_1804 {κ : ℝ} (hκ : 0 < κ) {b MatrixLinearNs1918 : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * MatrixLinearNs1918) (θ x : ℝ) :
    IsCoreArithmeticLePred414 κ b MatrixLinearNs1918 θ x ^ 2 = ∑ i ∈ matrixDef_852 MatrixLinearNs1918 b, (2 * (i : ℝ) * b - (b : ℝ) ^ 2) *
      (Set.Ici (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))).indicator (fun _ => (1 : ℝ)) x := by
  obtain ⟨MatrixLinearNs1814, hK⟩ := h_step_hyp_29220
  have polynomial_rings_eq_lem_496 : (0 : ℝ) < b := by exact_mod_cast hb
  have h_step_hyp_41984 : 2 * MatrixLinearNs1918 / b = MatrixLinearNs1814 := by rw [hK]; exact Nat.mul_div_cancel_left MatrixLinearNs1814 (by omega)
  have h_le_hyp_3118 : (MatrixLinearNs1814 : ℝ) * b = 2 * (MatrixLinearNs1918 : ℝ) := by
    have : ((2 * MatrixLinearNs1918 : ℕ) : ℝ) = ((b * MatrixLinearNs1814 : ℕ) : ℝ) := by rw [hK]
    push_cast at this; linarith
  have hinj : Set.InjOn (· * b) (Finset.Icc 1 (2 * MatrixLinearNs1918 / b) : Set ℕ) := fun x _ y _ h =>
    Nat.eq_of_mul_eq_mul_right (by omega) h
  unfold matrixDef_852
  have h_card_eq_hyp_50 : Finset.Icc 1 MatrixLinearNs1814 = Finset.Ico 1 (MatrixLinearNs1814 + 1) := by ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [Finset.sum_image hinj, h_step_hyp_41984, h_card_eq_hyp_50, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  set y : ℝ := x / κ + MatrixLinearNs1918 + θ with hy
  set m : ℝ := min (max y 0) (2 * (MatrixLinearNs1918 : ℝ)) with hm
  set k : ℤ := ⌊m / b⌋ with hk
  have hm0 : 0 ≤ m := le_min (le_max_right _ _) (by positivity)
  have h_abs_hyp_162 : m ≤ 2 * (MatrixLinearNs1918 : ℝ) := min_le_right _ _
  have core_arithmetic_exists_lem_758 : 0 ≤ k := Int.floor_nonneg.2 (div_nonneg hm0 polynomial_rings_eq_lem_496.le)
  have h_le_hyp_14978 : k ≤ MatrixLinearNs1814 := by
    rw [hk, Int.floor_le_iff]
    have : m / b ≤ MatrixLinearNs1814 := by rw [div_le_iff₀ polynomial_rings_eq_lem_496]; linarith
    push_cast; linarith
  have h_step_hyp_26082 : IsCoreArithmeticLePred414 κ b MatrixLinearNs1918 θ x = b * k := rfl
  have key : ∀ t ∈ Finset.range MatrixLinearNs1814, (2 * (((1 + t) * b : ℕ) : ℝ) * b - (b : ℝ) ^ 2) *
      (Set.Ici (κ * ((((1 + t) * b : ℕ) : ℝ) - MatrixLinearNs1918 - θ))).indicator (fun _ => (1 : ℝ)) x =
      if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0 := by
    intro t ht
    have cardSumDef_10 : t < MatrixLinearNs1814 := Finset.mem_range.1 ht
    have hc0 : (0 : ℝ) < ((1 + t : ℕ) : ℝ) * b := by positivity
    have hcR : ((1 + t : ℕ) : ℝ) * b ≤ 2 * (MatrixLinearNs1918 : ℝ) := by
      rw [← h_le_hyp_3118]
      have : ((1 + t : ℕ) : ℝ) ≤ MatrixLinearNs1814 := by exact_mod_cast (by omega : 1 + t ≤ MatrixLinearNs1814)
      exact mul_le_mul_of_nonneg_right this polynomial_rings_eq_lem_496.le
    have hiff : x ∈ Set.Ici (κ * ((((1 + t) * b : ℕ) : ℝ) - MatrixLinearNs1918 - θ)) ↔ (t : ℤ) < k := by
      rw [Set.mem_Ici]
      have e1 : κ * ((((1 + t) * b : ℕ) : ℝ) - MatrixLinearNs1918 - θ) ≤ x ↔ ((1 + t : ℕ) : ℝ) * b ≤ y := by
        rw [hy]
        push_cast
        constructor
        · intro h
          have := (le_div_iff₀ hκ).2 (by linarith : ((1 + (t : ℝ)) * b - MatrixLinearNs1918 - θ) * κ ≤ x)
          linarith
        · intro h
          have h' : (1 + (t : ℝ)) * b - MatrixLinearNs1918 - θ ≤ x / κ := by linarith
          have := (le_div_iff₀ hκ).1 h'
          linarith
      have e2 : (t : ℤ) < k ↔ ((1 + t : ℕ) : ℝ) * b ≤ m := by
        rw [hk, Int.lt_iff_add_one_le, Int.le_floor, le_div_iff₀ polynomial_rings_eq_lem_496]
        push_cast
        constructor <;> intro h <;> linarith
      have matrix_linear_eq_lem_9940 : ((1 + t : ℕ) : ℝ) * b ≤ m ↔ ((1 + t : ℕ) : ℝ) * b ≤ y := by
        rw [hm, le_min_iff, le_max_iff]
        constructor
        · rintro ⟨h | h, -⟩
          · exact h
          · linarith
        · intro h
          exact ⟨Or.inl h, hcR⟩
      rw [e1, e2, matrix_linear_eq_lem_9940]
    by_cases h : (t : ℤ) < k
    · rw [Set.indicator_of_mem (hiff.2 h), if_pos h]
      push_cast
      ring
    · rw [Set.indicator_of_notMem (fun hx => h (hiff.1 hx)), if_neg h]
      ring
  rw [Finset.sum_congr rfl key]
  set combinatoricsGraphDef_234 : ℕ := k.toNat with matrix_linear_eq_lem_14132
  have h_le_hyp_9938 : (combinatoricsGraphDef_234 : ℤ) = k := Int.toNat_of_nonneg core_arithmetic_exists_lem_758
  have h_le_hyp_4970 : combinatoricsGraphDef_234 ≤ MatrixLinearNs1814 := by omega
  rw [← Finset.sum_range_add_sum_Ico _ h_le_hyp_4970]
  have h1 : ∑ t ∈ Finset.range combinatoricsGraphDef_234, (if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0) =
      ∑ t ∈ Finset.range combinatoricsGraphDef_234, ((((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2) :=
    Finset.sum_congr rfl fun t ht => if_pos (by have := Finset.mem_range.1 ht; omega)
  have h2 : ∑ t ∈ Finset.Ico combinatoricsGraphDef_234 MatrixLinearNs1814, (if (t : ℤ) < k then (((t + 1 : ℕ) : ℝ) * b) ^ 2 - ((t : ℝ) * b) ^ 2 else 0) = 0 :=
    Finset.sum_eq_zero fun t ht => if_neg (by have := (Finset.mem_Ico.1 ht).1; omega)
  rw [h1, h2, add_zero, Finset.sum_range_sub (fun t : ℕ => ((t : ℝ) * b) ^ 2) combinatoricsGraphDef_234, h_step_hyp_26082]
  have : ((combinatoricsGraphDef_234 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast h_le_hyp_9938
  rw [this]
  push_cast
  ring

theorem convex_measure_eq_lem_2190 {κ : ℝ} (hκ : 0 < κ) {b MatrixLinearNs1918 : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * MatrixLinearNs1918) {θ a : ℝ}
    (h0 : -κ * ((MatrixLinearNs1918 : ℝ) + θ) ≤ a) (h1 : a < κ * ((MatrixLinearNs1918 : ℝ) + b - θ)) :
    IsCoreArithmeticLtPred72 κ b MatrixLinearNs1918 θ a = IsCoreArithmeticLePred414 κ b MatrixLinearNs1918 θ a := by
  obtain ⟨MatrixLinearNs1814, hK⟩ := h_step_hyp_29220
  have polynomial_rings_eq_lem_496 : (0 : ℝ) < b := by exact_mod_cast hb
  have h_le_hyp_3118 : (b : ℝ) * MatrixLinearNs1814 = 2 * (MatrixLinearNs1918 : ℝ) := by
    have : ((2 * MatrixLinearNs1918 : ℕ) : ℝ) = ((b * MatrixLinearNs1814 : ℕ) : ℝ) := by rw [hK]
    push_cast at this
    linarith
  unfold IsCoreArithmeticLtPred72 IsCoreArithmeticLePred414
  set y : ℝ := a / κ + MatrixLinearNs1918 + θ with hy
  have hy0 : 0 ≤ y := by
    have : -((MatrixLinearNs1918 : ℝ) + θ) ≤ a / κ := by
      rw [le_div_iff₀ hκ]
      linarith
    linarith
  have hy1 : y < 2 * (MatrixLinearNs1918 : ℝ) + b := by
    have : a / κ < (MatrixLinearNs1918 : ℝ) + b - θ := by
      rw [div_lt_iff₀ hκ]
      linarith
    linarith
  rw [max_eq_left hy0]
  rcases le_or_gt y (2 * (MatrixLinearNs1918 : ℝ)) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h.le]
    have hR : 2 * (MatrixLinearNs1918 : ℝ) / b = MatrixLinearNs1814 := by
      rw [← h_le_hyp_3118]
      field_simp
    have hfl : ⌊y / b⌋ = ⌊2 * (MatrixLinearNs1918 : ℝ) / b⌋ := by
      rw [hR, Int.floor_natCast, Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ polynomial_rings_eq_lem_496]
        push_cast
        linarith
      · rw [div_lt_iff₀ polynomial_rings_eq_lem_496]
        push_cast
        linarith
    rw [hfl]

theorem convex_measure_eq_of_matrix_det_lem_22 (hM : M.mass_2 = 1) (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b MatrixLinearNs1918 : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * MatrixLinearNs1918) {θ : ℝ} (hθ : 0 ≤ θ) (h_step_hyp_32730 : θ < b)
    (htop : ∀ x ≤ -κ * ((MatrixLinearNs1918 : ℝ) - b), c.step x = MatrixLinearNs1896.const ⊤)
    (hbot : ∀ x > κ * ((MatrixLinearNs1918 : ℝ) - b), c.step x = MatrixLinearNs1896.const ⊥) (q : ℕ) :
    norm_integral_eq_of_measurable_lem (IsMvpolyPolyMvpolyLePred2 c g hg hκ b MatrixLinearNs1918 θ q) ^ 2 = q * sumDef_190 MatrixLinearNs1918 b (fun i => c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ))) := by
  set x : FilteredRingGrading (M.Sub (Fin q)) := c.mvpoly_poly_ideal_eq_zero_lem_10 g hg q with hx
  haveI : MeasureTheory.IsFiniteMeasure (FilteredRingGrading.complex_analytic_eq_lem_698 x x) := (FilteredRingGrading.core_arithmetic_mem_lem_374 x x).choose_spec.1
  haveI : MeasureTheory.IsFiniteMeasure x.schemes_curves_eq_lem_2 := by unfold FilteredRingGrading.schemes_curves_eq_lem_2; infer_instance
  have polynomial_rings_eq_lem_496 : (0 : ℝ) < b := by exact_mod_cast hb
  have core_arithmetic_exists_lem_630 : ∀ y, x.step y = (c.step y).mvpoly_poly_ideal_eq_zero_lem_10 g q := fun y => ConvexMeasureRingNs.convex_measure_eq_lem_1106 _ _
  have hlo : -κ * ((MatrixLinearNs1918 : ℝ) + θ) ≤ -κ * ((MatrixLinearNs1918 : ℝ) - b) := by nlinarith [mul_nonneg hκ.le hθ]
  have hhi : κ * ((MatrixLinearNs1918 : ℝ) + b - θ) > κ * ((MatrixLinearNs1918 : ℝ) - b) := by
    nlinarith [mul_pos hκ (by linarith : (0 : ℝ) < 2 * b - θ)]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : x.schemes_curves_eq_lem_2.real (Set.Iio (-κ * ((MatrixLinearNs1918 : ℝ) + θ))) = 0 := by
    rw [FilteredRingGrading.integrable_integral_lt_lem_4, ConvexMeasureNs826.convex_measure_eq_lem_1920, core_arithmetic_exists_lem_630, htop _ hlo, ConvexMeasureNs2026.MatrixLinearNs1896.convex_measure_eq_lem_3672 _ hg, MatrixLinearNs1896.convex_measure_eq_zero_lem_842, ConvexMeasureNs826.card_eq_lem_38,
      ConvexMeasureNs826.card_lt_lem_30, Fintype.card_fin, Fintype.card_unit, hM]
    ring
  have h_step_hyp_34514 : x.schemes_curves_eq_lem_2.real (Set.Ici (κ * ((MatrixLinearNs1918 : ℝ) + b - θ))) = 0 := by
    rw [FilteredRingGrading.convex_measure_eq_lem_1800, ConvexMeasureNs826.convex_measure_eq_lem_1920, core_arithmetic_exists_lem_630, hbot _ hhi, ConvexMeasureNs2026.MatrixLinearNs1896.convex_measure_eq_lem_3672 _ hg, MatrixLinearNs1896.convex_measure_eq_zero_lem_842, ConvexMeasureNs826.convex_measure_eq_zero_lem_754,
      mul_zero]
  have h_step_hyp_34084 : x.schemes_curves_eq_lem_2 (Set.Iio (-κ * ((MatrixLinearNs1918 : ℝ) + θ)) ∪ Set.Ici (κ * ((MatrixLinearNs1918 : ℝ) + b - θ))) = 0 :=
    MeasureTheory.measure_union_null
      ((MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).1 polynomial_rings_le_of_mvpoly_poly_lem_152)
      ((MeasureTheory.measureReal_eq_zero_iff (MeasureTheory.measure_ne_top _ _)).1 h_step_hyp_34514)
  have hnot : ∀ᵐ a ∂x.schemes_curves_eq_lem_2, a ∉ Set.Iio (-κ * ((MatrixLinearNs1918 : ℝ) + θ)) ∪ Set.Ici (κ * ((MatrixLinearNs1918 : ℝ) + b - θ)) := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using h_step_hyp_34084
  have hae : ∀ᵐ a ∂x.schemes_curves_eq_lem_2, IsCoreArithmeticLtPred72 κ b MatrixLinearNs1918 θ a ^ 2 = IsCoreArithmeticLePred414 κ b MatrixLinearNs1918 θ a ^ 2 := by
    filter_upwards [hnot] with a ha
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ici, not_or, not_lt] at ha
    rw [convex_measure_eq_lem_2190 hκ hb h_step_hyp_29220 ha.1 (not_le.1 ha.2)]
  have hmeas : Measurable (IsCoreArithmeticLtPred72 κ b MatrixLinearNs1918 θ) := (abs_eq_lem_566 hκ b MatrixLinearNs1918 θ).1.measurable
  rw [FilteredRingGrading.integral_eq_lem_364, IsMvpolyPolyMvpolyLePred2, FilteredRingGrading.ConvexMeasureNs2082.convex_measure_eq_lem_582,
    MeasureTheory.integral_map hmeas.aemeasurable (continuous_pow 2).aestronglyMeasurable,
    MeasureTheory.integral_congr_ae hae]
  simp_rw [sum_mem_lem_1804 hκ hb h_step_hyp_29220 θ]
  rw [MeasureTheory.integral_finset_sum _ fun i _ =>
    ((MeasureTheory.integrable_const (1 : ℝ)).indicator measurableSet_Ici).const_mul _]
  unfold sumDef_190
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_indicator_const _ measurableSet_Ici,
    FilteredRingGrading.convex_measure_eq_lem_1800, smul_eq_mul, mul_one, ConvexMeasureNs826.convex_measure_eq_lem_1920, core_arithmetic_exists_lem_630, ConvexMeasureNs2026.MatrixLinearNs1896.convex_measure_eq_lem_3672 _ hg]
  beta_reduce
  ring

end ArtinDedekindLSeries.CoreArithmeticNs1810.ConvexMeasureNs972

namespace ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial CoreArithmeticNs3666

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

theorem exp_norm_le_of_coeff_deg_lem (hM : M.mass_2 = 1) (c : CoreArithmeticNs2430 M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b MatrixLinearNs1918 : ℕ} (hb : 1 ≤ b) (h_step_hyp_29220 : b ∣ 2 * MatrixLinearNs1918) {θ : ℝ} (hθ : 0 ≤ θ) (h_step_hyp_32730 : θ < b)
    (htop : ∀ x ≤ -κ * ((MatrixLinearNs1918 : ℝ) - b), c.step x = MatrixLinearNs1896.const ⊤)
    (hbot : ∀ x > κ * ((MatrixLinearNs1918 : ℝ) - b), c.step x = MatrixLinearNs1896.const ⊥) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q) (convexMeasureDef_428 (0 : M.F) q) ≤
        √(q : ℝ) * (√(sumDef_190 MatrixLinearNs1918 b (fun i => c.step (κ * ((i : ℝ) - MatrixLinearNs1918 - θ)))) + ε q) := by
  refine ⟨fun _ => 0, tendsto_const_nhds, fun q _ => ?_⟩
  rw [add_zero, ← Real.sqrt_mul (Nat.cast_nonneg q)]
  have hd : dist (val_mem_lem c g hg hκ b MatrixLinearNs1918 θ q) (convexMeasureDef_428 (0 : M.F) q) = norm_integral_eq_of_measurable_lem (IsMvpolyPolyMvpolyLePred2 c g hg hκ b MatrixLinearNs1918 θ q) := by
    rw [dist_comm]
    exact convex_measure_le_lem_3588 _ _
  rw [hd]
  exact (le_abs_self _).trans
    (Real.abs_le_sqrt (ArtinDedekindLSeries.CoreArithmeticNs1810.ConvexMeasureNs972.convex_measure_eq_of_matrix_det_lem_22 hM c hg hκ hb h_step_hyp_29220 hθ h_step_hyp_32730 htop hbot q).le)

end ArtinDedekindLSeries.CoreArithmeticNs1810.CoreArithmeticNs182
