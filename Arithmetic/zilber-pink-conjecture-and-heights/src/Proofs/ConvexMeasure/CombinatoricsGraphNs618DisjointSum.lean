module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2604
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MatrixDetNe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegral

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators
namespace AnalyticZeroFree
namespace ConvexMeasureNs130

def disjointSumDef (g : CoreArithmeticNs2422) (u : ℕ → ℝ) (μ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range g.K, u i * (g.absDef_114 i).indicator (1 : ℝ → ℝ) μ

theorem disjoint_le_lem_14 (g : CoreArithmeticNs2422) {i j : ℕ} (hij : i ≠ j) : Disjoint (g.absDef_114 i) (g.absDef_114 j) := by
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · rw [Set.disjoint_left]
    intro μ hi hj
    have h1 : g.β * Real.exp ((i + 1 : ℝ) * g.η) ≤ g.β * Real.exp ((j : ℝ) * g.η) := by
      have : ((i : ℝ) + 1) ≤ j := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this g.val_fld_6058.le)) g.val_fld_5168.le
    simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hi hj
    linarith [hi.2, hj.1]
  · rw [Set.disjoint_left]
    intro μ hi hj
    have h1 : g.β * Real.exp ((j + 1 : ℝ) * g.η) ≤ g.β * Real.exp ((i : ℝ) * g.η) := by
      have : ((j : ℝ) + 1) ≤ i := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this g.val_fld_6058.le)) g.val_fld_5168.le
    simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hi hj
    linarith [hj.2, hi.1]

theorem convex_measure_eq_lem_4652 (g : CoreArithmeticNs2422) (i j : ℕ) (μ : ℝ) :
    (g.absDef_114 i).indicator (1 : ℝ → ℝ) μ * (g.absDef_114 j).indicator (1 : ℝ → ℝ) μ =
      if i = j then (g.absDef_114 i).indicator (1 : ℝ → ℝ) μ else 0 := by
  split_ifs with h
  · subst h
    by_cases h1 : μ ∈ g.absDef_114 i <;> simp [h1]
  · have hd := disjoint_le_lem_14 g h
    by_cases h1 : μ ∈ g.absDef_114 i
    · have h2 : μ ∉ g.absDef_114 j := Set.disjoint_left.mp hd h1
      simp [h1, h2]
    · simp [h1]

theorem convex_measure_eq_lem_678 (g : CoreArithmeticNs2422) (u v : ℕ → ℝ) (μ : ℝ) :
    disjointSumDef g u μ * disjointSumDef g v μ = disjointSumDef g (fun i => u i * v i) μ := by
  unfold disjointSumDef
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : ∀ j ∈ Finset.range g.K, u i * (g.absDef_114 i).indicator (1 : ℝ → ℝ) μ *
      (v j * (g.absDef_114 j).indicator (1 : ℝ → ℝ) μ) =
      if i = j then u i * v i * (g.absDef_114 i).indicator (1 : ℝ → ℝ) μ else 0 := by
    intro j _
    have := convex_measure_eq_lem_4652 g i j μ
    split_ifs with h
    · subst h
      simp only [ite_true] at this
      calc u i * (g.absDef_114 i).indicator (1 : ℝ → ℝ) μ * (v i * (g.absDef_114 i).indicator (1 : ℝ → ℝ) μ)
          = u i * v i * ((g.absDef_114 i).indicator (1 : ℝ → ℝ) μ * (g.absDef_114 i).indicator (1 : ℝ → ℝ) μ) := by ring
        _ = u i * v i * (g.absDef_114 i).indicator (1 : ℝ → ℝ) μ := by rw [this]
    · simp only [h, ite_false] at this
      calc u i * (g.absDef_114 i).indicator (1 : ℝ → ℝ) μ * (v j * (g.absDef_114 j).indicator (1 : ℝ → ℝ) μ)
          = u i * v j * ((g.absDef_114 i).indicator (1 : ℝ → ℝ) μ * (g.absDef_114 j).indicator (1 : ℝ → ℝ) μ) := by ring
        _ = 0 := by rw [this, mul_zero]
  rw [Finset.sum_congr rfl this]
  simp [Finset.sum_ite_eq, hi]


theorem exp_le_lem_508 (g : CoreArithmeticNs2422) (i : ℕ) : 0 < g.β * Real.exp ((i : ℝ) * g.η) :=
  mul_pos g.val_fld_5168 (Real.exp_pos _)

theorem exp_le_lem_628 (g : CoreArithmeticNs2422) (i : ℕ) :
    g.β * Real.exp ((i : ℝ) * g.η) ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [g.val_fld_6058])) g.val_fld_5168.le

theorem convex_measure_eq_lem_1464 (g : CoreArithmeticNs2422) (i : ℕ) :
    (fun μ : ℝ => (g.absDef_114 i).indicator (1 : ℝ → ℝ) μ / μ) = (g.absDef_114 i).indicator (fun μ => μ⁻¹) := by
  ext μ
  by_cases h : μ ∈ g.absDef_114 i <;> simp [h]

theorem integrable_eq_lem_188 (g : CoreArithmeticNs2422) (i : ℕ) : IntegrableOn (fun μ : ℝ => μ⁻¹) (g.absDef_114 i) := by
  have hlo := exp_le_lem_508 g i
  have hc : ContinuousOn (fun μ : ℝ => μ⁻¹)
      (Set.Icc (g.β * Real.exp ((i : ℝ) * g.η)) (g.β * Real.exp (((i : ℝ) + 1) * g.η))) := by
    apply ContinuousOn.inv₀ continuousOn_id
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le hlo hx.1)
  have := hc.integrableOn_Icc (μ := volume)
  refine this.mono_set ?_
  intro x hx
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hx
  exact ⟨hx.1.le, hx.2⟩

theorem integrable_eq_lem_128 (g : CoreArithmeticNs2422) (i : ℕ) :
    IntegrableOn (fun μ : ℝ => (g.absDef_114 i).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
  rw [convex_measure_eq_lem_1464]
  exact ((integrable_eq_lem_188 g i).integrable_indicator measurableSet_Ioc).integrableOn

theorem integral_eq_lem_424 (g : CoreArithmeticNs2422) (i : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (g.absDef_114 i).indicator (1 : ℝ → ℝ) μ / μ = g.η := by
  have hlo := exp_le_lem_508 g i
  have hle := exp_le_lem_628 g i
  have hsub : Set.Ioi (0 : ℝ) ∩ g.absDef_114 i = g.absDef_114 i := by
    apply Set.inter_eq_right.mpr
    intro x hx
    simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at hx
    exact lt_trans hlo hx.1
  have hm : MeasurableSet (g.absDef_114 i) := by unfold CoreArithmeticNs2422.absDef_114; exact measurableSet_Ioc
  rw [convex_measure_eq_lem_1464, setIntegral_indicator hm, hsub]
  have ht : g.absDef_114 i = Set.Ioc (g.β * Real.exp ((i : ℝ) * g.η)) (g.β * Real.exp (((i : ℝ) + 1) * g.η)) := by
    simp [CoreArithmeticNs2422.absDef_114]
  rw [ht, ← intervalIntegral.integral_of_le hle, integral_inv_of_pos hlo (lt_of_lt_of_le hlo hle)]
  rw [mul_div_mul_left _ _ g.val_fld_5168.ne', ← Real.exp_sub, Real.log_exp]
  ring

theorem sum_integral_mem_lem_36 (g : CoreArithmeticNs2422) (u : ℕ → ℝ) :
    ∫ μ in Set.Ioi (0 : ℝ), disjointSumDef g u μ / μ = g.η * ∑ i ∈ Finset.range g.K, u i := by
  have h1 : (fun μ => disjointSumDef g u μ / μ) =
      fun μ => ∑ i ∈ Finset.range g.K, u i * ((g.absDef_114 i).indicator (1 : ℝ → ℝ) μ / μ) := by
    ext μ
    simp only [disjointSumDef, Finset.sum_div, mul_div_assoc]
  rw [h1, integral_finsetSum]
  · simp_rw [integral_const_mul, integral_eq_lem_424]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · intro i _
    exact (integrable_eq_lem_128 g i).const_mul _


theorem convex_measure_eq_lem_878 (s : Set ℝ) (μ : ℝ) :
    ((s.indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) = s.indicator (1 : ℝ → ℝ) μ := by
  by_cases h : μ ∈ s <;> simp [h]

theorem convex_measure_lt_lem_40 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) (m : ℕ) (μ : ℝ) :
    ((S.convex_measure_eq_lem_2594 m μ : ℝ≥0) : ℝ) = disjointSumDef g (fun i => if m < S.f i then (S.φ i : ℝ) else 0) μ := by
  unfold WittSubspaceNs8.convex_measure_eq_lem_2594 disjointSumDef
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · push_cast; congr 1
  · simp

theorem convex_measure_eq_lem_326 (g : CoreArithmeticNs2422) (S : WittSubspaceNs8 g) (hi s : ℝ) (P : ℕ) (MatrixLinearNs298 : ℝ) (k m : ℕ) (μ : ℝ) :
    ((sumDef_524 g S hi s P MatrixLinearNs298 k m μ : ℝ≥0) : ℝ) =
      disjointSumDef g (fun i => (((((S.f i - (m + k) : ℕ) : ℝ) * matrix_det_ne_zero_lem_72 g S hi s P i / MatrixLinearNs298).toNNReal : ℝ≥0) : ℝ))
        μ := by
  unfold sumDef_524 disjointSumDef
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1

theorem core_arithmetic_eq_lem_4392 {g : CoreArithmeticNs2422} (S S' : WittSubspaceNs8 g) (hi s : ℝ) (P : ℕ) (MatrixLinearNs298 : ℝ) (k n : ℕ) :
    sumIntegralDef n S.convex_measure_eq_lem_2594 (sumDef_524 g S' hi s P MatrixLinearNs298 k) =
      ∑ m ∈ Finset.range n, g.η * ∑ i ∈ Finset.range g.K, (if m < S.f i then (S.φ i : ℝ) else 0) *
        (((((S'.f i - (m + k) : ℕ) : ℝ) * matrix_det_ne_zero_lem_72 g S' hi s P i / MatrixLinearNs298).toNNReal : ℝ≥0) : ℝ) := by
  unfold sumIntegralDef
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [convex_measure_lt_lem_40, convex_measure_eq_lem_326, convex_measure_eq_lem_678]
  exact sum_integral_mem_lem_36 g _

theorem sum_mem_lem_2074 (g : CoreArithmeticNs2422) (S' : WittSubspaceNs8 g) (hi s : ℝ) (P : ℕ) (MatrixLinearNs298 : ℝ) (k n : ℕ) :
    IsPrimeSumIntegralNeZeroPred n (sumDef_524 g S' hi s P MatrixLinearNs298 k) =
      ∑ m ∈ Finset.range n, g.η * ∑ i ∈ Finset.range g.K,
        (((((S'.f i - (m + k) : ℕ) : ℝ) * matrix_det_ne_zero_lem_72 g S' hi s P i / MatrixLinearNs298).toNNReal : ℝ≥0) : ℝ) := by
  unfold IsPrimeSumIntegralNeZeroPred
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [convex_measure_eq_lem_326]
  exact sum_integral_mem_lem_36 g _

theorem sum_lt_lem_84 (φ : ℝ) (f n : ℕ) (hf : f ≤ n) (hφ : 2 ≤ f → φ = 1) :
    ∑ m ∈ Finset.range n, ((if m < f then φ else 0) * ((f - (m + 0) : ℕ) : ℝ) - ((f - (m + 1) : ℕ) : ℝ)) =
      φ * f := by
  rcases Nat.lt_or_ge f 2 with h | h
  · interval_cases f
    · simp
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        have : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
        simp [show ¬ b < 1 by omega, show 1 - b = 0 by omega]
      · intro h0
        exfalso; exact h0 (Finset.mem_range.mpr (by omega))
  · rw [hφ h, one_mul]
    have : ∀ m ∈ Finset.range n, ((if m < f then (1 : ℝ) else 0) * ((f - (m + 0) : ℕ) : ℝ) -
        ((f - (m + 1) : ℕ) : ℝ)) = if m < f then 1 else 0 := by
      intro m _
      split_ifs with hm
      · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
      · simp [show f - m = 0 by omega, show f - (m + 1) = 0 by omega]
    rw [Finset.sum_congr rfl this, Finset.sum_boole]
    congr 1
    rw [show (Finset.range n).filter (fun m => m < f) = Finset.range f by
      ext m; simp; omega]
    simp


theorem convex_measure_le_lem_3134 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    0 ≤ matrix_det_ne_zero_lem_72 g S hi s P i := by
  unfold matrix_det_ne_zero_lem_72
  split_ifs
  · exact le_min (exp_le_lem_508 g i).le (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

theorem exp_le_lem_236 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    g.η * (matrix_det_ne_zero_lem_72 g S hi s P i * ((S.φ i : ℝ) * S.f i)) =
      if 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η) then
        g.η * S.φ i * min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s else 0 := by
  unfold matrix_det_ne_zero_lem_72
  by_cases hφ : S.φ i = 0
  · simp [hφ]
  by_cases hf : S.f i = 0
  · simp [hf, min_eq_left hs]
  by_cases hl : 3 * hi / P ≤ g.β * Real.exp ((i : ℝ) * g.η)
  · rw [if_pos ⟨hφ, hf, hl⟩, if_pos hl]
    have h_finrank_le_hyp_114 : (0 : ℝ) < S.f i := by exact_mod_cast Nat.pos_of_ne_zero hf
    have : (S.f i : ℝ) * min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i) =
        min (S.f i * (g.β * Real.exp ((i : ℝ) * g.η))) s := by
      rw [mul_min_of_nonneg _ _ h_finrank_le_hyp_114.le, mul_div_cancel₀ _ h_finrank_le_hyp_114.ne']
    calc g.η * (min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i) * ((S.φ i : ℝ) * S.f i))
        = g.η * S.φ i * ((S.f i : ℝ) * min (g.β * Real.exp ((i : ℝ) * g.η)) (s / S.f i)) := by ring
      _ = _ := by rw [this]
  · rw [if_neg (fun h => hl h.2.2), if_neg hl]
    simp

theorem sum_le_lem_1100 {g : CoreArithmeticNs2422} (S : WittSubspaceNs8 g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P : ℕ) {MatrixLinearNs298 : ℝ} (h_measurable_hyp_14 : 0 < MatrixLinearNs298) (n : ℕ)
    (hf : ∀ i, S.f i ≤ n) :
    S.wittSubspaceDef_534 hi s P = MatrixLinearNs298 * (sumIntegralDef n S.convex_measure_eq_lem_2594 (sumDef_524 g S hi s P MatrixLinearNs298 0) -
      IsPrimeSumIntegralNeZeroPred n (sumDef_524 g S hi s P MatrixLinearNs298 1)) := by
  rw [core_arithmetic_eq_lem_4392, sum_mem_lem_2074]
  have hnn : ∀ (k m i : ℕ), (((((S.f i - (m + k) : ℕ) : ℝ) * matrix_det_ne_zero_lem_72 g S hi s P i / MatrixLinearNs298).toNNReal : ℝ≥0) : ℝ) =
      ((S.f i - (m + k) : ℕ) : ℝ) * matrix_det_ne_zero_lem_72 g S hi s P i / MatrixLinearNs298 := by
    intro k m i
    exact Real.coe_toNNReal _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (convex_measure_le_lem_3134 S hi hs P i))
      h_measurable_hyp_14.le)
  simp_rw [hnn]
  simp only [← mul_sub, ← Finset.sum_sub_distrib]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold WittSubspaceNs8.wittSubspaceDef_534
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← exp_le_lem_236 S hi hs P i, ← sum_lt_lem_84 (S.φ i : ℝ) (S.f i) n (hf i)
    (fun h => by rw [S.φ_one i h]; simp)]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  field_simp

end ConvexMeasureNs130
end AnalyticZeroFree
