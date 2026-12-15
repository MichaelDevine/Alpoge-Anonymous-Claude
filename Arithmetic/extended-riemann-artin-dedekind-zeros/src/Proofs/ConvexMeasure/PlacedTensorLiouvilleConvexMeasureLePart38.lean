module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace CoreArithmeticNs3666
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {n n' x y z : X}

private theorem convex_measure_le_lem_4122 (z x y : X) : tensorLiouvilleDef_126 x z + tensorLiouvilleDef_126 y z ≤ tensorLiouvilleDef_126 (x ⊞₂ y) z := by
  simpa only [convex_measure_eq_lem_500 _ z] using CoreArithmeticNs3666.convex_measure_le_lem_3684 z x y

private theorem convex_measure_eq_zero_lem_696 {x y : X} (h : norm_integral_eq_of_measurable_lem x ^ 2 = norm_integral_eq_of_measurable_lem y ^ 2) : norm_integral_eq_of_measurable_lem x = norm_integral_eq_of_measurable_lem y :=
  (pow_left_inj₀ (convex_measure_eq_zero_lem_728 _) (convex_measure_eq_zero_lem_728 _) two_ne_zero).1 h

theorem convex_measure_eq_lem_916 (h : n ⊞₂ n' = 0) :
    norm_integral_eq_of_measurable_lem n' = norm_integral_eq_of_measurable_lem n ∧ tensorLiouvilleDef_126 n n' = -norm_integral_eq_of_measurable_lem n ^ 2 ∧ dist n n' = 2 * norm_integral_eq_of_measurable_lem n := by
  have h1 : norm_integral_eq_of_measurable_lem n' = norm_integral_eq_of_measurable_lem n := by rw [← convex_measure_le_lem_3588 n n', h]; rfl
  have h2 : tensorLiouvilleDef_126 n n' = -norm_integral_eq_of_measurable_lem n ^ 2 := by
    have e := convex_measure_le_lem_3988 n n'
    norm_num [h, h1] at e; linarith
  refine ⟨h1, h2, (pow_left_inj₀ dist_nonneg (by linarith [convex_measure_eq_zero_lem_728 n]) two_ne_zero).1 ?_⟩
  rw [abs_le_lem_16, h1, h2]; ring

theorem convex_measure_eq_zero_lem_138 (h : norm_integral_eq_of_measurable_lem n' = norm_integral_eq_of_measurable_lem n) (h' : tensorLiouvilleDef_126 n n' ≤ -norm_integral_eq_of_measurable_lem n ^ 2) : n ⊞₂ n' = 0 := by
  refine (convex_measure_eq_lem_7478 (w := 0) (by simp [convex_measure_eq_zero_lem_728]) ?_).symm
  rw [convex_measure_eq_zero_lem_578, convex_measure_eq_zero_lem_578, convex_measure_le_lem_3988, h]; linarith

theorem convex_measure_eq_zero_lem_706 (h : n ⊞₂ n' = 0) (a : ℝ≥0) : a • n ⊞₂ a • n' = 0 := by
  rw [← convex_measure_eq_lem_5054, h, convex_measure_eq_zero_lem_2]

theorem convex_measure_le_lem_3018 (h : n ⊞₂ n' = 0) (z : X) : tensorLiouvilleDef_126 z n + tensorLiouvilleDef_126 z n' ≤ 0 := by
  simpa [h] using CoreArithmeticNs3666.convex_measure_le_lem_3684 z n n'

theorem ConvexMeasureNs1122.symm (h : ConvexMeasureNs1122 n n' z) : ConvexMeasureNs1122 n' n z := (add_comm _ _).trans h

theorem convex_measure_eq_zero_lem_1000 (n n' : X) : ConvexMeasureNs1122 n n' 0 := by simp [ConvexMeasureNs1122]

theorem convex_measure_eq_lem_1828 (h : n ⊞₂ n' = 0) : ConvexMeasureNs1122 n n' n := by
  simp [ConvexMeasureNs1122, convex_measure_eq_zero_lem_266, (convex_measure_eq_lem_916 h).2.1]

theorem ConvexMeasureNs1122.smul (hz : ConvexMeasureNs1122 n n' z) (a : ℝ≥0) : ConvexMeasureNs1122 n n' (a • z) := by
  simp_all [ConvexMeasureNs1122, convex_measure_eq_lem_1146, ← mul_add]

theorem ConvexMeasureNs1122.abs_eq_lem_10 (hz : ConvexMeasureNs1122 n n' z) (a : ℝ≥0) : ConvexMeasureNs1122 (a • n) (a • n') z := by
  simp_all [ConvexMeasureNs1122, convex_measure_eq_lem_5064, ← mul_add]

theorem ConvexMeasureNs1122.box (h : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) (hy : ConvexMeasureNs1122 n n' y) : ConvexMeasureNs1122 n n' (x ⊞₂ y) := by
  unfold ConvexMeasureNs1122 at *
  linarith [convex_measure_le_lem_4122 n x y, convex_measure_le_lem_4122 n' x y, convex_measure_le_lem_3018 h (x ⊞₂ y)]

theorem closed_abs_eq_zero_lem_2 (n n' : X) : IsClosed {z | ConvexMeasureNs1122 n n' z} :=
  isClosed_eq ((cont_eq_lem_206.comp (.prodMk_left n)).add (cont_eq_lem_206.comp (.prodMk_left n')))
    continuous_const

theorem abs_eq_zero_lem_22 (h : n ⊞₂ n' = 0) : CoreArithmeticNs176.ConvexMeasureNs650 {z | ConvexMeasureNs1122 n n' z} :=
  ⟨closed_abs_eq_zero_lem_2 n n',
    convex_measure_prop_lem_108 (fun a _ hz => ConvexMeasureNs1122.smul hz a) (fun _ hx _ hy => ConvexMeasureNs1122.box h hx hy),
    ⟨0, convex_measure_eq_zero_lem_1000 n n'⟩⟩

theorem ConvexMeasureNs1122.convex_measure_eq_lem_5946 (h : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) (hy : ConvexMeasureNs1122 n n' y) :
    tensorLiouvilleDef_126 n (x ⊞₂ y) = tensorLiouvilleDef_126 n x + tensorLiouvilleDef_126 n y := by
  have h_ne_zero_hyp_1222 := hx.box h hy
  unfold ConvexMeasureNs1122 at *
  rw [convex_measure_eq_lem_500 n (x ⊞₂ y), convex_measure_eq_lem_500 n x, convex_measure_eq_lem_500 n y]
  linarith [convex_measure_le_lem_4122 n x y, convex_measure_le_lem_4122 n' x y]

theorem ConvexMeasureNs1122.witt_subspace_prop_lem_2 (h : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) : x ⊞₂ n ⊞₂ n' = x := by
  have h' : n' ⊞₂ n = 0 := convex_measure_eq_lem_5090 n n' ▸ h
  obtain ⟨h_step_hyp_16176, hnn, -⟩ := convex_measure_eq_lem_916 h
  have e := ConvexMeasureNs1122.convex_measure_eq_lem_5946 h' hx.symm (convex_measure_eq_lem_1828 h).symm
  unfold ConvexMeasureNs1122 at hx
  have sq : norm_integral_eq_of_measurable_lem (x ⊞₂ n ⊞₂ n') ^ 2 = norm_integral_eq_of_measurable_lem x ^ 2 := by
    rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, h_step_hyp_16176]; linarith [convex_measure_eq_lem_500 (x ⊞₂ n) n', convex_measure_eq_lem_500 n' x, convex_measure_eq_lem_500 n' n]
  refine (convex_measure_eq_lem_7478 (convex_measure_eq_zero_lem_696 sq).ge ?_).symm
  rw [sq]; linarith [CoreArithmeticNs3666.convex_measure_le_lem_3684 x x n, convex_measure_eq_zero_lem_266 x]

theorem ConvexMeasureNs1122.convex_measure_le_lem_3684 (h : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) (hz : ConvexMeasureNs1122 n n' z) :
    tensorLiouvilleDef_126 z (x ⊞₂ n) = tensorLiouvilleDef_126 z x + tensorLiouvilleDef_126 z n := by
  have c := CoreArithmeticNs3666.convex_measure_le_lem_3684 z (x ⊞₂ n) n'
  rw [hx.witt_subspace_prop_lem_2 h] at c
  unfold ConvexMeasureNs1122 at hz
  linarith [CoreArithmeticNs3666.convex_measure_le_lem_3684 z x n]

theorem ConvexMeasureNs1122.convex_measure_eq_lem_7224 (h : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) (hy : ConvexMeasureNs1122 n n' y) :
    dist (x ⊞₂ n) (y ⊞₂ n) = dist x y := by
  refine le_antisymm (by simpa using CoreArithmeticNs3666.convex_measure_eq_lem_7224 x n y n) ?_
  simpa [hx.witt_subspace_prop_lem_2 h, hy.witt_subspace_prop_lem_2 h] using CoreArithmeticNs3666.convex_measure_eq_lem_7224 (x ⊞₂ n) n' (y ⊞₂ n) n'

theorem ConvexMeasureNs1122.convex_measure_eq_lem_18 (h : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) (hy : ConvexMeasureNs1122 n n' y) :
    x ⊞₂ y ⊞₂ n = x ⊞₂ (y ⊞₂ n) := by
  have e1 := ConvexMeasureNs1122.convex_measure_eq_lem_5946 h hx hy
  have e2 := ConvexMeasureNs1122.convex_measure_le_lem_3684 h hy hx
  have := convex_measure_le_lem_3988 (x ⊞₂ y) n
  have := convex_measure_le_lem_3988 x y
  have := convex_measure_eq_lem_500 (x ⊞₂ y) n
  have := convex_measure_eq_lem_500 n x
  have := convex_measure_eq_lem_500 n y
  have sq : norm_integral_eq_of_measurable_lem (x ⊞₂ y ⊞₂ n) ^ 2 = norm_integral_eq_of_measurable_lem (x ⊞₂ (y ⊞₂ n)) ^ 2 := by
    linarith [convex_measure_le_lem_3988 x (y ⊞₂ n), convex_measure_le_lem_3988 y n]
  refine convex_measure_eq_lem_7478 (convex_measure_eq_zero_lem_696 sq).le ?_
  rw [← sq]
  linarith [convex_measure_eq_lem_500 (x ⊞₂ y ⊞₂ n) x, CoreArithmeticNs3666.convex_measure_le_lem_3684 x (x ⊞₂ y) n, CoreArithmeticNs3666.convex_measure_le_lem_3684 x x y, convex_measure_eq_zero_lem_266 x,
    convex_measure_eq_lem_500 (x ⊞₂ y ⊞₂ n) (y ⊞₂ n), CoreArithmeticNs3666.convex_measure_le_lem_3684 (y ⊞₂ n) (x ⊞₂ y) n, CoreArithmeticNs3666.convex_measure_le_lem_3684 (y ⊞₂ n) x y,
    convex_measure_eq_lem_500 (y ⊞₂ n) x, convex_measure_eq_lem_500 (y ⊞₂ n) y, CoreArithmeticNs3666.convex_measure_le_lem_3684 y y n, convex_measure_eq_zero_lem_266 y,
    convex_measure_eq_lem_500 (y ⊞₂ n) n, CoreArithmeticNs3666.convex_measure_le_lem_3684 n y n, convex_measure_eq_zero_lem_266 n]

theorem ConvexMeasureNs1122.convex_measure_eq_lem_7110 (h : n ⊞₂ n' = 0) (hx : ConvexMeasureNs1122 n n' x) (a b : ℝ≥0) :
    x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n ∧ x ⊞₂ (a + b) • n ⊞₂ b • n' = x ⊞₂ a • n := by
  have hb := convex_measure_eq_zero_lem_706 h b
  have hxb : ConvexMeasureNs1122 (b • n) (b • n') x := hx.abs_eq_lem_10 b
  have hab : ConvexMeasureNs1122 (b • n) (b • n') (a • n) := ((convex_measure_eq_lem_1828 h).smul a).abs_eq_lem_10 b
  have first : x ⊞₂ a • n ⊞₂ b • n = x ⊞₂ (a + b) • n := by
    rw [hxb.convex_measure_eq_lem_18 hb hab, convex_measure_mem_lem_142]
  exact ⟨first, first ▸ (hxb.box hb hab).witt_subspace_prop_lem_2 hb⟩

theorem convex_measure_eq_zero_lem_826 {m m' : X} (h : n ⊞₂ n' = 0) (hm : m ⊞₂ m' = 0) (h₁ : ConvexMeasureNs1122 n n' m)
    (h₂ : ConvexMeasureNs1122 n n' m') :
    (m ⊞₂ n) ⊞₂ (m' ⊞₂ n') = 0 ∧ ∀ z, ConvexMeasureNs1122 n n' z → ConvexMeasureNs1122 m m' z → ConvexMeasureNs1122 (m ⊞₂ n) (m' ⊞₂ n') z := by
  have h' : n' ⊞₂ n = 0 := convex_measure_eq_lem_5090 n n' ▸ h
  have hn := convex_measure_eq_lem_1828 h
  obtain ⟨nn, core_arithmetic_exists_lem_384, -⟩ := convex_measure_eq_lem_916 h
  obtain ⟨mm, h_step_hyp_53720, -⟩ := convex_measure_eq_lem_916 hm
  have k : tensorLiouvilleDef_126 n m + tensorLiouvilleDef_126 n m' = 0 := by rw [← ConvexMeasureNs1122.convex_measure_eq_lem_5946 h h₁ h₂, hm, convex_measure_eq_zero_lem_128]
  have e₁ : tensorLiouvilleDef_126 m n + tensorLiouvilleDef_126 m n' = 0 := h₁
  have e₂ : tensorLiouvilleDef_126 m' n + tensorLiouvilleDef_126 m' n' = 0 := h₂
  have sq : norm_integral_eq_of_measurable_lem (m' ⊞₂ n') ^ 2 = norm_integral_eq_of_measurable_lem (m ⊞₂ n) ^ 2 := by
    rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988, nn, mm]; linarith [convex_measure_eq_lem_500 m' n, convex_measure_eq_lem_500 n m]
  have f1 := ConvexMeasureNs1122.convex_measure_le_lem_3684 h h₁ h₂
  have f2 := ConvexMeasureNs1122.convex_measure_le_lem_3684 h' h₂.symm (h₁.box h hn).symm
  have linear_recurrence_eq_lem_228 := ConvexMeasureNs1122.convex_measure_eq_lem_5946 h' h₁.symm hn.symm
  refine ⟨convex_measure_eq_zero_lem_138 (convex_measure_eq_zero_lem_696 sq) ?_, ?_⟩
  · linarith [convex_measure_le_lem_3988 m n, convex_measure_eq_lem_500 (m ⊞₂ n) m', convex_measure_eq_lem_500 (m ⊞₂ n) n', convex_measure_eq_lem_500 m' m,
      convex_measure_eq_lem_500 n' n, convex_measure_eq_lem_500 n' m, convex_measure_eq_lem_500 n m, convex_measure_eq_lem_500 n m']
  · intro z hz hz'
    rw [ConvexMeasureNs1122, ConvexMeasureNs1122.convex_measure_le_lem_3684 h h₁ hz, ConvexMeasureNs1122.convex_measure_le_lem_3684 h' h₂.symm hz.symm]
    unfold ConvexMeasureNs1122 at hz hz'
    linarith
end CoreArithmeticNs3666

end PlacedTensorLiouville
