module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart6

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs262
universe u

theorem tendsto_eq_of_cont_lem {I : Type*} {l : Filter I} {g : I → ℝ → ℝ} {G : ℝ → ℝ} (hg : ∀ i, Antitone (g i))
    (hG : Antitone G) (cont : ContinuousAt G 0)
    (h : ∀ a b, Tendsto (fun i => ∫ t in a..b, g i t) l (𝓝 (∫ t in a..b, G t))) :
    Tendsto (fun i => g i 0) l (𝓝 (G 0)) := by
  have low : ∀ {f : ℝ → ℝ}, Antitone f → ∀ {a b}, a ≤ b → (b - a) * f b ≤ ∫ t in a..b, f t := fun hf a b hab => by
    simpa using intervalIntegral.integral_mono_on (μ := volume) hab intervalIntegrable_const hf.intervalIntegrable
      fun t ht => hf ht.2
  have high : ∀ {f : ℝ → ℝ}, Antitone f → ∀ {a b}, a ≤ b → ∫ t in a..b, f t ≤ (b - a) * f a := fun hf a b hab => by
    simpa using intervalIntegral.integral_mono_on (μ := volume) hab hf.intervalIntegrable intervalIntegrable_const
      fun t ht => hf ht.1
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨δ, hc', hδ⟩ := (((cont.eventually (lt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have prop_fld_1140 : 0 < δ - 0 := sub_pos.2 hδ
    filter_upwards [(h 0 δ).eventually (lt_mem_nhds ((mul_lt_mul_of_pos_left hc' prop_fld_1140).trans_le (low hG hδ.le)))]
      with i hi using lt_of_mul_lt_mul_left (hi.trans_le (high (hg i) hδ.le)) prop_fld_1140.le
  · obtain ⟨δ, hc', hδ⟩ := (((cont.eventually (gt_mem_nhds hc)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    have prop_fld_1140 : 0 < 0 - δ := sub_pos.2 hδ
    filter_upwards [(h δ 0).eventually (gt_mem_nhds ((high hG hδ.le).trans_lt (mul_lt_mul_of_pos_left hc' prop_fld_1140)))]
      with i hi using lt_of_mul_lt_mul_left ((low (hg i) hδ.le).trans_lt hi) prop_fld_1140.le

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def matrixMatrixDef_286 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  ConvexMeasureNs826.matrixLinearDef_900 (matrixDef_148 v fun i => (y i).step (b - β i))

omit [Fintype κ] in
theorem cont_matrix_eq_lem_6 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (matrixMatrixDef_286 v y β) :=
  fun _ _ h => core_arithmetic_le_lem_1328 (matrix_mono_eq_lem_2 v fun i => (y i).anti (sub_le_sub_right h _))

theorem cont_prop_of_matrix_lem_4 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) {b : ℝ}
    (h : ∀ i, ContinuousAt (fun c => val ((y i).step c)) (b - β i)) : ContinuousAt (matrixMatrixDef_286 v y β) b := by
  have bound : ∀ c c', c ≤ c' → matrixMatrixDef_286 v y β c - matrixMatrixDef_286 v y β c' ≤
      ∑ i, |val ((y i).step (c - β i)) - val ((y i).step (c' - β i))| := fun c c' hc =>
    (sum_le_of_matrix_lem_12 v _ _ fun i => (y i).anti (sub_le_sub_right hc _)).trans
      (Finset.sum_le_sum fun i _ => le_abs_self _)
  have lim := tendsto_finsetSum Finset.univ fun i _ => (((h i).tendsto.comp
    ((continuous_sub_right (β i)).tendsto b)).sub_const (val ((y i).step (b - β i)))).abs
  simp only [sub_self, abs_zero, Finset.sum_const_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun c => ?_) lim)
  rw [Real.dist_eq]
  rcases le_total c b with hc | hc
  · rw [abs_of_nonneg (sub_nonneg.2 (cont_matrix_eq_lem_6 v y β hc))]
    exact bound c b hc
  · rw [abs_of_nonpos (sub_nonpos.2 (cont_matrix_eq_lem_6 v y β hc)), neg_sub]
    exact (bound b c hc).trans_eq (Finset.sum_congr rfl fun i _ => abs_sub_comm _ _)

variable [DecidableEq ρ]

omit [Fintype ρ] [Fintype κ] in
theorem matrix_card_eq_zero_lem (v : Matrix ρ κ ℤ) : IsMatrixMatrixExistsPred18 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) :=
  fun j => ⟨.inr j, fun _ => Matrix.one_apply⟩

omit [Fintype κ] in
theorem matrix_card_le_lem_30 (hm : M.mass_2 = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (φ b : ℝ) : matrixMatrixDef_286 (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => φ) b =
      if b ≤ φ then (Fintype.card ρ : ℝ) else matrixMatrixDef_286 v (fun i => y (.inl i)) β b := by
  simp only [matrixMatrixDef_286, matrix_eq_lem_676, hy, Sum.elim_inl, Sum.elim_inr, FilteredRingGrading.convex_measure_ne_zero_lem_168, sub_nonpos]
  split_ifs
  · rw [show matrixDef_148 (1 : Matrix ρ ρ ℤ) (fun _ => ⊤) = ⊤ from matrix_eq_lem_1822 fun j => ⟨j, fun _ => Matrix.one_apply⟩,
      sup_top_eq, ConvexMeasureNs826.card_eq_lem_38, hm, mul_one]
  · rw [show matrixDef_148 (1 : Matrix ρ ρ ℤ) (fun _ => ⊥) = ⊥ from matrix_exists_lem_60 _, sup_bot_eq]

theorem matrix_card_integral_eq_lem (hm : M.mass_2 = 1) (v : Matrix ρ κ ℤ) {y : κ ⊕ ρ → M.F} (hy : ∀ j, y (.inr j) = 0)
    (β : κ → ℝ) (a b : ℝ) : ∫ t in a..b, matrixMatrixDef_286 v (fun i => y (.inl i)) β t = (b - a) * Fintype.card ρ -
      (diff_matrix_det_eq_lem (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => b) -
        diff_matrix_det_eq_lem (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => a)) := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this b a (not_le.1 hab).le]
    ring
  have int : ∀ φ : ℝ, Integrable (IsMatrixCardMatrixLtPred (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => φ)) := fun φ =>
    convex_measure_lt_lem_248 hm (matrix_card_eq_zero_lem v) y _ ▸ FilteredRingGrading.integrable_integral_lt_lem _
  have diff : ∀ t, IsMatrixCardMatrixLtPred (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => b) t -
      IsMatrixCardMatrixLtPred (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) y (Sum.elim β fun _ => a) t =
      (Ioc a b).indicator (fun t => Fintype.card ρ - matrixMatrixDef_286 v (fun i => y (.inl i)) β t) t := fun t => by
    refine (sub_sub_sub_cancel_right _ _ _).trans ?_
    change matrixMatrixDef_286 _ _ _ t - matrixMatrixDef_286 _ _ _ t = _
    rw [matrix_card_le_lem_30 hm v hy, matrix_card_le_lem_30 hm v hy]
    rcases le_or_gt t a with h₁ | h₁
    · simp [h₁, h₁.trans hab, h₁.not_gt]
    · by_cases h₂ : t ≤ b <;> simp [h₁, h₁.not_ge, h₂]
  rw [diff_matrix_det_eq_lem, diff_matrix_det_eq_lem, ← integral_sub (int b) (int a)]
  simp only [diff]
  rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub intervalIntegrable_const (cont_matrix_eq_lem_6 _ _ _).intervalIntegrable]
  simp

end PlacedTensorLiouville.ConvexMeasureNs262
