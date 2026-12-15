module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs3666
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {n n' x y z : X}
theorem convex_measure_eq_lem_916 (h : n ⊞₂ n' = 0) : norm_integral_eq_of_measurable_lem n' = norm_integral_eq_of_measurable_lem n ∧ tensorLiouvilleDef_126 n n' = -norm_integral_eq_of_measurable_lem n ^ 2 ∧ dist n n' = 2 * norm_integral_eq_of_measurable_lem n := by
  have h₁ : norm_integral_eq_of_measurable_lem n' = norm_integral_eq_of_measurable_lem n := by rw [← convex_measure_le_lem_3588 n n', h, norm_integral_eq_of_measurable_lem]
  have h₂ : tensorLiouvilleDef_126 n n' = -norm_integral_eq_of_measurable_lem n ^ 2 := by
    have := convex_measure_le_lem_3988 n n'
    rw [h, h₁, convex_measure_iff_lem_362] at this
    linarith
  refine ⟨h₁, h₂, ?_⟩
  rw [← pow_left_inj₀ dist_nonneg (mul_nonneg zero_le_two (convex_measure_eq_zero_lem_728 n)) two_ne_zero, abs_le_lem_16, h₁, h₂]
  ring
theorem convex_measure_eq_zero_lem_138 (h : norm_integral_eq_of_measurable_lem n' = norm_integral_eq_of_measurable_lem n) (h' : tensorLiouvilleDef_126 n n' ≤ -norm_integral_eq_of_measurable_lem n ^ 2) : n ⊞₂ n' = 0 := by
  have h₁ : norm_integral_eq_of_measurable_lem (n ⊞₂ n') ^ 2 ≤ 0 := by rw [convex_measure_le_lem_3988, h]; linarith
  exact convex_measure_iff_lem_82.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₁ (sq_nonneg _)))
theorem convex_measure_eq_zero_lem_706 (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by rw [← convex_measure_eq_lem_5054, h, convex_measure_eq_zero_lem_2]
theorem convex_measure_le_lem_3018 (h : n ⊞₂ n' = 0) (z : X) : tensorLiouvilleDef_126 z n + tensorLiouvilleDef_126 z n' ≤ 0 := by simpa [h] using convex_measure_le_lem_3684 z n n'
theorem ConvexMeasureNs1122.symm (h : ConvexMeasureNs1122 n n' z) : ConvexMeasureNs1122 n' n z := (add_comm _ _).trans h
theorem convex_measure_eq_zero_lem_1000 (n n' : X) : ConvexMeasureNs1122 n n' 0 := by simp [ConvexMeasureNs1122]
theorem convex_measure_eq_lem_1828 (h : n ⊞₂ n' = 0) : ConvexMeasureNs1122 n n' n := by simp [ConvexMeasureNs1122, convex_measure_eq_zero_lem_266, (convex_measure_eq_lem_916 h).2.1]
theorem ConvexMeasureNs1122.smul (hz : ConvexMeasureNs1122 n n' z) (a : ℝ≥0) : ConvexMeasureNs1122 n n' (a • z) := by
  rw [ConvexMeasureNs1122, convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, ← mul_add, hz, mul_zero]
theorem ConvexMeasureNs1122.abs_eq_lem_10 (hz : ConvexMeasureNs1122 n n' z) (a : ℝ≥0) : ConvexMeasureNs1122 (a • n) (a • n') z := by
  rw [ConvexMeasureNs1122, convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, ← mul_add, hz, mul_zero]
theorem ConvexMeasureNs1122.box (h : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) (hy : ConvexMeasureNs1122 n n' y) : ConvexMeasureNs1122 n n' (x ⊞₂ y) := by
  have h₁ := convex_measure_le_lem_3684 n x y
  have h₂ := convex_measure_le_lem_3684 n' x y
  rw [convex_measure_eq_lem_500 n, convex_measure_eq_lem_500 n, convex_measure_eq_lem_500 n] at h₁
  rw [convex_measure_eq_lem_500 n', convex_measure_eq_lem_500 n', convex_measure_eq_lem_500 n'] at h₂
  exact le_antisymm (convex_measure_le_lem_3018 h _) (by linarith [hx.ge, hy.ge])
theorem closed_abs_eq_zero_lem_2 (n n' : X) : IsClosed {z | ConvexMeasureNs1122 n n' z} :=
  isClosed_eq ((cont_eq_lem_206.comp (.prodMk_left n)).add (cont_eq_lem_206.comp (.prodMk_left n'))) continuous_const
theorem abs_eq_zero_lem_22 (h : n ⊞₂ n' = 0) : CoreArithmeticNs176.ConvexMeasureNs650 {z | ConvexMeasureNs1122 n n' z} :=
  ⟨closed_abs_eq_zero_lem_2 n n', convex_measure_prop_lem_108 (fun a _ hx => ConvexMeasureNs1122.smul hx a) fun _ hx _ hy => ConvexMeasureNs1122.box h hx hy, 0, convex_measure_eq_zero_lem_1000 n n'⟩
theorem ConvexMeasureNs1122.convex_measure_eq_lem_5946 (h : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) (hy : ConvexMeasureNs1122 n n' y) :
    tensorLiouvilleDef_126 n (x ⊞₂ y) = tensorLiouvilleDef_126 n x + tensorLiouvilleDef_126 n y := by
  have h₁ := convex_measure_le_lem_3684 n' x y
  have h₂ := convex_measure_le_lem_3018 h (x ⊞₂ y)
  rw [convex_measure_eq_lem_500 n', convex_measure_eq_lem_500 n', convex_measure_eq_lem_500 n'] at h₁
  refine le_antisymm ?_ (convex_measure_le_lem_3684 n x y)
  rw [convex_measure_eq_lem_500 n, convex_measure_eq_lem_500 n, convex_measure_eq_lem_500 n]
  linarith [hx.ge, hy.ge]
theorem ConvexMeasureNs1122.witt_subspace_prop_lem_2 (h : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) : x ⊞₂ n ⊞₂ n' = x := by
  obtain ⟨hn, hi, -⟩ := convex_measure_eq_lem_916 h
  have h₁ : norm_integral_eq_of_measurable_lem (x ⊞₂ n ⊞₂ n') ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 := by
    rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_eq_lem_500 _ n', ConvexMeasureNs1122.convex_measure_eq_lem_5946 ((convex_measure_eq_lem_5090 n' n).trans h) hx.symm (convex_measure_eq_lem_1828 h).symm,
      convex_measure_eq_lem_500 n', convex_measure_eq_lem_500 n', hn, hi]
    linarith [hx.ge, hx.le]
  have h₂ := convex_measure_le_lem_3684 x (x ⊞₂ n) n'
  have h₃ := convex_measure_le_lem_3684 x x n
  have h₄ : dist x (x ⊞₂ n ⊞₂ n') ^ 2 ≤ 0 := by
    rw [convex_measure_eq_zero_lem_266] at h₃
    rw [abs_le_lem_16, h₁]
    linarith [hx.ge]
  exact (eq_of_dist_eq_zero ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm h₄ (sq_nonneg _)))).symm
theorem ConvexMeasureNs1122.convex_measure_le_lem_3684 (h : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) (hz : ConvexMeasureNs1122 n n' z) :
    tensorLiouvilleDef_126 z (x ⊞₂ n) = tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z n := by
  have h₁ := CoreArithmeticNs3666.convex_measure_le_lem_3684 z (x ⊞₂ n) n'
  rw [hx.witt_subspace_prop_lem_2 h] at h₁
  exact le_antisymm (by linarith [hz.ge]) (CoreArithmeticNs3666.convex_measure_le_lem_3684 z x n)
theorem ConvexMeasureNs1122.convex_measure_eq_lem_7224 (h : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) (hy : ConvexMeasureNs1122 n n' y) :
    dist (x ⊞₂ n) (y ⊞₂ n) = dist x y := by
  have h₁ := CoreArithmeticNs3666.convex_measure_eq_lem_7224 x n y n
  have h₂ := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (x ⊞₂ n) n' (y ⊞₂ n) n'
  rw [hx.witt_subspace_prop_lem_2 h, hy.witt_subspace_prop_lem_2 h] at h₂
  rw [dist_self, add_zero] at h₁ h₂
  exact le_antisymm h₁ h₂
theorem ConvexMeasureNs1122.convex_measure_eq_lem_18 (h : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) (hy : ConvexMeasureNs1122 n n' y) : x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) := by
  have hn : norm_integral_eq_of_measurable_lem (x ⊞₂ y ⊞₂ n) ^ 2 = norm_integral_eq_of_measurable_lem (x ⊞₂ (y ⊞₂ n)) ^ 2 := by
    rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_le_lem_3988, convex_measure_eq_lem_500 _ n, hx.convex_measure_eq_lem_5946 h hy, hy.convex_measure_le_lem_3684 h hx,
      convex_measure_eq_lem_500 n, convex_measure_eq_lem_500 n]
    ring
  refine convex_measure_eq_lem_7478 (le_of_sq_le_sq hn.le (convex_measure_eq_zero_lem_728 _)) ?_
  have h₁ := CoreArithmeticNs3666.convex_measure_le_lem_3684 (x ⊞₂ y ⊞₂ n) y n
  have h₂ : ∀ z, tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z y + tensorLiouvilleDef_126 z n ≤ tensorLiouvilleDef_126 (x ⊞₂ y ⊞₂ n) z := fun z => by
    rw [convex_measure_eq_lem_500 _ z]
    linarith [CoreArithmeticNs3666.convex_measure_le_lem_3684 z (x ⊞₂ y) n, CoreArithmeticNs3666.convex_measure_le_lem_3684 z x y]
  have hx' := h₂ x
  have hy' := h₂ y
  have hn' := h₂ n
  rw [convex_measure_eq_zero_lem_266] at hx' hy' hn'
  rw [convex_measure_eq_lem_500 y x] at hy'
  rw [convex_measure_eq_lem_500 n x, convex_measure_eq_lem_500 n y] at hn'
  rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, hy.convex_measure_le_lem_3684 h hx]
  linarith
theorem ConvexMeasureNs1122.convex_measure_eq_lem_7110 (h : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) (a b : ℝ≥0) :
    x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n ∧ x ⊞₂ (a + b) • n ⊞₂ b • n' = x ⊞₂ a • n := by
  have ha := (convex_measure_eq_lem_1828 h).smul a
  have h₁ : x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n := by
    rw [(hx.abs_eq_lem_10 b).convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 h b) (ha.abs_eq_lem_10 b), convex_measure_mem_lem_142]
  exact ⟨h₁, by rw [← h₁, ((hx.box h ha).abs_eq_lem_10 b).witt_subspace_prop_lem_2 (convex_measure_eq_zero_lem_706 h b)]⟩
theorem convex_measure_eq_zero_lem_826 {m m' : X} (h : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (h₁ : ConvexMeasureNs1122 n n' m) (h₂ : ConvexMeasureNs1122 n n' m') :
    (m ⊞₂ n) ⊞₂ (m' ⊞₂ n') = 0 ∧ ∀ z, ConvexMeasureNs1122 n n' z → ConvexMeasureNs1122 m m' z → ConvexMeasureNs1122 (m ⊞₂ n) (m' ⊞₂ n') z := by
  have h' : n' ⊞₂ n = 0 := (convex_measure_eq_lem_5090 n' n).trans h
  obtain ⟨hn, hi, -⟩ := convex_measure_eq_lem_916 h
  obtain ⟨hn', hi', -⟩ := convex_measure_eq_lem_916 hm
  have h₃ : tensorLiouvilleDef_126 m n + tensorLiouvilleDef_126 m' n = 0 := by
    rw [convex_measure_eq_lem_500 m, convex_measure_eq_lem_500 m', ← h₁.convex_measure_eq_lem_5946 h h₂, hm, convex_measure_eq_zero_lem_128]
  have e₁ : tensorLiouvilleDef_126 m n + tensorLiouvilleDef_126 m n' = 0 := h₁
  have e₂ : tensorLiouvilleDef_126 m' n + tensorLiouvilleDef_126 m' n' = 0 := h₂
  have hsq : norm_integral_eq_of_measurable_lem (m' ⊞₂ n') ^ 2 = norm_integral_eq_of_measurable_lem (m ⊞₂ n) ^ 2 := by
    rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, hn, hn']
    linarith
  refine ⟨convex_measure_eq_zero_lem_138 ((pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 hsq) (le_of_eq ?_),
    fun z hz hz' => ?_⟩
  · rw [h₂.symm.convex_measure_le_lem_3684 h' (h₁.box h (convex_measure_eq_lem_1828 h)).symm, convex_measure_eq_lem_500 _ m', convex_measure_eq_lem_500 _ n', h₁.convex_measure_le_lem_3684 h h₂,
      h₁.symm.convex_measure_eq_lem_5946 h' (convex_measure_eq_lem_1828 h).symm, convex_measure_le_lem_3988, convex_measure_eq_lem_500 m' m, convex_measure_eq_lem_500 n' m, convex_measure_eq_lem_500 n' n, hi, hi']
    linarith
  · rw [ConvexMeasureNs1122, h₁.convex_measure_le_lem_3684 h hz, h₂.symm.convex_measure_le_lem_3684 h' hz.symm]
    linarith [hz.ge, hz.le, hz'.ge, hz'.le]
end CoreArithmeticNs3666

end PlacedTensorLiouville
