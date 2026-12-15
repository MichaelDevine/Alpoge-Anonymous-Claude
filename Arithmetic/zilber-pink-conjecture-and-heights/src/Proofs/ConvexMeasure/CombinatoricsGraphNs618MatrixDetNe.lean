module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumIntegral
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2604

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace AnalyticZeroFree
open PlacedTensorLiouville MeasureTheory

def matrix_det_ne_zero_lem_72 (g : CoreArithmeticNs2422) (S : WittSubspaceNs8 g) (hi s : ℝ) (P : ℕ) (i : ℕ) : ℝ :=
  if S.φ i ≠ 0 ∧ S.f i ≠ 0 ∧ 3 * hi / P ≤ g.β * Real.exp (i * g.η) then
    min (g.β * Real.exp (i * g.η)) (s / S.f i)
  else 0

def sumDef_524 (g : CoreArithmeticNs2422) (S : WittSubspaceNs8 g) (hi s : ℝ) (P : ℕ) (MatrixLinearNs298 : ℝ) (k : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => ∑ i ∈ Finset.range g.K,
    ((((S.f i - (m + k) : ℕ) : ℝ) * matrix_det_ne_zero_lem_72 g S hi s P i / MatrixLinearNs298).toNNReal) * (g.absDef_114 i).indicator 1 μ

private theorem convex_measure_lt_lem_194 {g : CoreArithmeticNs2422} {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.absDef_114 i) (hj : μ ∈ g.absDef_114 j) :
    i = j := by
  have key : ∀ a b : ℕ, μ ∈ g.absDef_114 a → μ ∈ g.absDef_114 b → a < b → False := by
    intro a b ha hb hab
    have h1 : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η := by
      have : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.val_fld_6058.le
    have h2 : g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) g.val_fld_5168.le
    simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j hi hj h).elim
  · exact h
  · exact (key j i hj hi h).elim

private theorem sum_mem_lem_1030 {R : Type*} [Semiring R] {g : CoreArithmeticNs2422} (c : ℕ → R) {j : ℕ} (hj : j < g.K)
    {μ : ℝ} (hμ : μ ∈ g.absDef_114 j) :
    ∑ i ∈ Finset.range g.K, c i * (g.absDef_114 i).indicator 1 μ = c j := by
  rw [Finset.sum_eq_single j]
  · simp [hμ]
  · intro i _ hij
    have : μ ∉ g.absDef_114 i := fun h => hij (convex_measure_lt_lem_194 h hμ)
    simp [this]
  · intro h
    exact absurd (Finset.mem_range.mpr hj) h

private theorem sum_eq_zero_lem_212 {R : Type*} [Semiring R] {g : CoreArithmeticNs2422} (c : ℕ → R) {μ : ℝ}
    (h : ∀ i < g.K, μ ∉ g.absDef_114 i) :
    ∑ i ∈ Finset.range g.K, c i * (g.absDef_114 i).indicator 1 μ = 0 :=
  Finset.sum_eq_zero fun i hi => by simp [h i (Finset.mem_range.mp hi)]

private theorem convex_measure_le_lem_3134 (g : CoreArithmeticNs2422) (S : WittSubspaceNs8 g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    0 ≤ matrix_det_ne_zero_lem_72 g S hi s P i := by
  unfold matrix_det_ne_zero_lem_72
  split_ifs
  · exact le_min (mul_pos g.val_fld_5168 (Real.exp_pos _)).le (div_nonneg hs (Nat.cast_nonneg _))
  · exact le_rfl

private theorem convex_measure_le_lem_2212 (g : CoreArithmeticNs2422) (S : WittSubspaceNs8 g) (hi : ℝ) {s : ℝ} (hs : 0 ≤ s) (P i : ℕ) :
    (S.f i : ℝ) * matrix_det_ne_zero_lem_72 g S hi s P i ≤ s := by
  unfold matrix_det_ne_zero_lem_72
  split_ifs with h
  · have hf : (0 : ℝ) < S.f i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h.2.1)
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hf.le).trans (le_of_eq (by field_simp))
  · simpa using hs

theorem convex_measure_le_of_prime_lem_16 (n : ℕ) (g : CoreArithmeticNs2422) (P : Nat.Primes) (S : WittSubspaceNs8 g) (hi : ℝ) (hf : ∀ i, S.f i ≤ n)
    {s MatrixLinearNs298 : ℝ} (hs : 0 ≤ s) (h_measurable_hyp_14 : s ≤ MatrixLinearNs298) (k : ℕ) :
    ConvexMeasureNs1910 n (sumDef_524 g S hi s P MatrixLinearNs298 k) ∧ g.CoreArithmeticNs2604 (sumDef_524 g S hi s P MatrixLinearNs298 k) ∧
      ∀ m μ, sumDef_524 g S hi s P MatrixLinearNs298 k m μ ≤ 1 := by
  have h_le_hyp_13260 : 0 ≤ MatrixLinearNs298 := hs.trans h_measurable_hyp_14
  have hle : ∀ m μ, sumDef_524 g S hi s P MatrixLinearNs298 k m μ ≤ 1 := by
    intro m μ
    have h_step_hyp_40776 : ∀ i, ((((S.f i - (m + k) : ℕ) : ℝ) * matrix_det_ne_zero_lem_72 g S hi s P i / MatrixLinearNs298).toNNReal) ≤ 1 := by
      intro i
      rw [Real.toNNReal_le_one]
      refine div_le_one_of_le₀ ?_ h_le_hyp_13260
      have h1 : ((S.f i - (m + k) : ℕ) : ℝ) ≤ S.f i := by exact_mod_cast Nat.sub_le _ _
      calc ((S.f i - (m + k) : ℕ) : ℝ) * matrix_det_ne_zero_lem_72 g S hi s P i
          ≤ S.f i * matrix_det_ne_zero_lem_72 g S hi s P i :=
            mul_le_mul_of_nonneg_right h1 (convex_measure_le_lem_3134 g S hi hs P i)
        _ ≤ s := convex_measure_le_lem_2212 g S hi hs P i
        _ ≤ MatrixLinearNs298 := h_measurable_hyp_14
    unfold sumDef_524
    by_cases h : ∃ j < g.K, μ ∈ g.absDef_114 j
    · obtain ⟨j, hj, hμ⟩ := h
      rw [sum_mem_lem_1030 (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * matrix_det_ne_zero_lem_72 g S hi s P i / MatrixLinearNs298).toNNReal))
        hj hμ]
      exact h_step_hyp_40776 j
    · push Not at h
      rw [sum_eq_zero_lem_212 _ h]
      exact zero_le_one
  refine ⟨⟨fun m => ?_, ⟨1, hle⟩, fun m μ => ?_, fun m hm => ?_⟩, ⟨fun m i h_step_hyp_53404 μ hμ μ' hμ' => ?_, fun m μ h => ?_⟩, hle⟩
  · unfold sumDef_524
    exact Finset.measurable_sum _ fun i _ =>
      measurable_const.mul (measurable_const.indicator (by simp only [CoreArithmeticNs2422.absDef_114]; exact measurableSet_Ioc))
  · unfold sumDef_524
    refine Finset.sum_le_sum fun i _ => ?_
    refine mul_le_mul_of_nonneg_right (Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right ?_ h_le_hyp_13260))
      (by positivity)
    refine mul_le_mul_of_nonneg_right ?_ (convex_measure_le_lem_3134 g S hi hs P i)
    exact_mod_cast Nat.sub_le_sub_left (by omega) _
  · funext μ
    unfold sumDef_524
    refine Finset.sum_eq_zero fun i _ => ?_
    have := hf i
    rw [Nat.sub_eq_zero_of_le (by omega : S.f i ≤ m + k)]
    simp
  · unfold sumDef_524
    rw [sum_mem_lem_1030 (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * matrix_det_ne_zero_lem_72 g S hi s P i / MatrixLinearNs298).toNNReal))
        h_step_hyp_53404 hμ,
      sum_mem_lem_1030 (fun i => ((((S.f i - (m + k) : ℕ) : ℝ) * matrix_det_ne_zero_lem_72 g S hi s P i / MatrixLinearNs298).toNNReal))
        h_step_hyp_53404 hμ']
  · unfold sumDef_524
    exact sum_eq_zero_lem_212 _ h

theorem convex_measure_eq_lem_6128 (g : CoreArithmeticNs2422) (S : WittSubspaceNs8 g) (hi : ℝ) (P : ℕ) {s MatrixLinearNs298 : ℝ} (hs : 0 ≤ s)
    (h_measurable_hyp_14 : 0 < MatrixLinearNs298) (k m : ℕ) (μ : ℝ) :
    (s / MatrixLinearNs298).toNNReal * sumDef_524 g S hi s P s k m μ = sumDef_524 g S hi s P MatrixLinearNs298 k m μ := by
  unfold sumDef_524
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc]
  congr 1
  rcases hs.eq_or_lt with rfl | hs'
  · have h0 : matrix_det_ne_zero_lem_72 g S hi 0 P i = 0 := by
      unfold matrix_det_ne_zero_lem_72
      split_ifs
      · simp [min_eq_right (mul_pos g.val_fld_5168 (Real.exp_pos _)).le]
      · rfl
    simp [h0]
  · rw [← Real.toNNReal_mul (div_nonneg hs h_measurable_hyp_14.le)]
    congr 1
    field_simp

end AnalyticZeroFree
