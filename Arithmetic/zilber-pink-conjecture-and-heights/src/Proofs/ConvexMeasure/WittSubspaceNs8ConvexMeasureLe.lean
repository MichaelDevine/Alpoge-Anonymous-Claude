module
public import Proofs.ConvexMeasure.WittSubspaceNs8ConvexMeasure900
public import Proofs.ConvexMeasure.WittSubspaceNs8ExpLe108

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.WittSubspaceNs8

open AnalyticZeroFree.CoreArithmeticNs3406 MeasureTheory Set
open scoped ENNReal

theorem convex_measure_le_lem_2256 {m μ u : ℝ} (hm : 0 < m) (hμ : 0 < μ) (B j : ℕ)
    (hu : u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) :
    1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) ≤ 1 - 4 * B * μ / m - 4 * j * convexMeasureDef_282 B := by
  obtain ⟨hu1, hu2⟩ := hu
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu1
  rw [div_lt_iff₀ hm] at hu1
  rw [lt_div_iff₀ hm] at hu2
  have h1 : 4 * B * μ / m ≤ 2 * u := by
    rw [div_le_iff₀ hm]; linarith
  have h2 : 4 * j * convexMeasureDef_282 B ≤ 4 * ((j : ℝ) * μ) / (m * u) := by
    unfold convexMeasureDef_282
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu2.le hj0]
  linarith

theorem convex_measure_le_lem_1984 {m μ u : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 2 ≤ B) (j : ℕ)
    (hu : u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m))
    (ha : 0 < 1 + 8 * convexMeasureDef_282 B - 4 * B * μ / m - 4 * convexMeasureDef_282 B * (j + 5)) :
    1 + 8 * convexMeasureDef_282 B - 4 * B * μ / m - 4 * convexMeasureDef_282 B * (j + 5) ≤
      1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) := by
  obtain ⟨hu1, hu2⟩ := hu
  have val_fld_2436 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hu0 : 0 < u := lt_of_le_of_lt (by positivity) hu1
  rw [div_lt_iff₀ hm] at hu1
  rw [lt_div_iff₀ hm] at hu2
  set S := 4 * B * μ / m with hS
  have hSB : 4 * μ / m = S / B := by
    rw [hS]; field_simp
  have h1 : 2 * u ≤ S + S / B := by
    rw [← hSB, hS, ← add_div, le_div_iff₀ hm]; linarith
  have h2 : 4 * ((j : ℝ) * μ) / (m * u) ≤ 2 * j / B := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hu1.le hj0]
  have he : convexMeasureDef_282 B * (2 * B + 2) = 1 := by
    unfold convexMeasureDef_282; field_simp
  have he0 : 0 < convexMeasureDef_282 B := by unfold convexMeasureDef_282; positivity
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have key : S / B + 2 * j / B ≤ 4 * convexMeasureDef_282 B * j + 12 * convexMeasureDef_282 B := by
    rw [← add_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left val_fld_2436 he0.le, mul_nonneg hj0 he0.le]
  linarith

theorem convex_measure_lt_lem_94 (B : ℕ) : 0 < convexMeasureDef_282 B := by
  unfold convexMeasureDef_282; positivity

theorem convex_measure_eq_lem_846 (B : ℕ) : convexMeasureDef_444 B = 1 + 8 * convexMeasureDef_282 B := by
  unfold convexMeasureDef_444 convexMeasureDef_282
  field_simp
  ring

theorem convex_measure_lt_lem_98 (B₁ : ℕ) : (convexMeasureDef_900 B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by
  unfold convexMeasureDef_900; push_cast; ring

private theorem convex_measure_lt_lem_96 (B₁ : ℕ) : (0 : ℝ) < convexMeasureDef_900 B₁ := by
  rw [convex_measure_lt_lem_98]; positivity

theorem log_integral_le_lem_16 {m μ c : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 1 ≤ B) (j : ℕ)
    (hc : ∀ u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m),
      1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u) ≤ c) :
    ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), contSumZmodDef m (j * μ) u ≤
      ENNReal.ofReal (Real.log (1 + 1 / B) * (max c 0) ^ 2) := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpos : 0 < 2 * B * μ / m := by positivity
  have hint : IntegrableOn (fun u : ℝ => u⁻¹) (Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hpos hx.1).ne'
  calc ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), contSumZmodDef m (j * μ) u
      ≤ ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), ENNReal.ofReal ((max c 0) ^ 2 * u⁻¹) := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        have hu0 : 0 < u := lt_trans hpos hu.1
        unfold contSumZmodDef
        rw [← div_eq_mul_inv]
        gcongr
        exact hc u hu
    _ = ENNReal.ofReal (∫ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), (max c 0) ^ 2 * u⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have := lt_trans hpos hu.1
        positivity
    _ = ENNReal.ofReal (Real.log (1 + 1 / B) * (max c 0) ^ 2) := by
        rw [integral_const_mul, log_integral_eq_lem_26 hm hμ hB, mul_comm]

theorem log_integral_le_lem_6 {m μ a : ℝ} (hm : 0 < m) (hμ : 0 < μ) {B : ℕ} (hB : 1 ≤ B) (j : ℕ)
    (ha0 : 0 ≤ a) (ha : ∀ u ∈ Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m),
      a ≤ max (1 - 2 * u - 4 * ((j : ℝ) * μ) / (m * u)) 0) :
    ENNReal.ofReal (Real.log (1 + 1 / B) * a ^ 2) ≤
      ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), contSumZmodDef m (j * μ) u := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hpos : 0 < 2 * B * μ / m := by positivity
  have hint : IntegrableOn (fun u : ℝ => u⁻¹) (Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m)) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
    exact continuousOn_inv₀.mono fun x hx => (lt_of_lt_of_le hpos hx.1).ne'
  calc ENNReal.ofReal (Real.log (1 + 1 / B) * a ^ 2)
      = ENNReal.ofReal (∫ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), a ^ 2 * u⁻¹) := by
        rw [integral_const_mul, log_integral_eq_lem_26 hm hμ hB, mul_comm]
    _ = ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), ENNReal.ofReal (a ^ 2 * u⁻¹) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)]
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        have := lt_trans hpos hu.1
        positivity
    _ ≤ ∫⁻ u in Ioo (2 * B * μ / m) ((2 * B + 2) * μ / m), contSumZmodDef m (j * μ) u := by
        refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
        have hu0 : 0 < u := lt_trans hpos hu.1
        unfold contSumZmodDef
        rw [← div_eq_mul_inv]
        gcongr
        exact ha u hu

theorem convex_measure_le_lem_4362 (B₁ : ℕ) {B : ℕ} (hB : 2 ≤ B) {μ : ℝ} (hμ : 0 < μ) (i : ℕ) :
    (max (convexMeasureDef_722 B₁ B μ - 4 * convexMeasureDef_282 B * (i + 1 / 2) - convexMeasureDef_282 B) 0) ^ 2 ≤
        8 * convexMeasureDef_282 B * card_exists_lem_2 (convexMeasureDef_722 B₁ B μ) (convexMeasureDef_282 B) (combinatorics_graph_le_lem_1572 B) i ∧
      8 * convexMeasureDef_282 B * card_exists_lem_2 (convexMeasureDef_722 B₁ B μ) (convexMeasureDef_282 B) (combinatorics_graph_le_lem_1572 B) i ≤
        (max (convexMeasureDef_722 B₁ B μ - 4 * convexMeasureDef_282 B * i) 0) ^ 2 := by
  have val_fld_2436 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hS : 0 ≤ 4 * B * μ / convexMeasureDef_900 B₁ := by
    have := convex_measure_lt_lem_96 B₁
    positivity
  have hle : convexMeasureDef_722 B₁ B μ ≤ convexMeasureDef_444 B := by
    unfold convexMeasureDef_722
    exact max_le (by linarith) (by unfold convexMeasureDef_444; positivity)
  have hτ : convexMeasureDef_444 B ≤ 7 / 3 := by
    unfold convexMeasureDef_444
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine core_arithmetic_le_lem_252 hB rfl (le_max_right _ _) (hle.trans hτ) ?_ le_rfl i
  rw [div_le_iff₀ (by have := convex_measure_lt_lem_94 B; positivity)]
  calc convexMeasureDef_722 B₁ B μ ≤ convexMeasureDef_444 B := hle
    _ = ((B : ℝ) + 5) / 2 * (4 * convexMeasureDef_282 B) := by
      unfold convexMeasureDef_444 convexMeasureDef_282
      field_simp
      ring

theorem log_le_lem_62 (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := by
  have h1 : 0 ≤ 1 / (B : ℝ) := by positivity
  exact Real.log_nonneg (by linarith)

theorem log_le_lem_1188 (B₁ B : ℕ) (μ : ℝ) (i : ℕ) :
    0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * convexMeasureDef_282 B) *
      card_exists_lem_2 (convexMeasureDef_722 B₁ B μ) (convexMeasureDef_282 B) (combinatorics_graph_le_lem_1572 B) i := by
  have := convex_measure_lt_lem_94 B
  exact mul_nonneg (mul_nonneg (log_le_lem_62 B) (by positivity))
    (mono_abs_le_lem_28 _ _ _ i)

theorem convex_measure_le_lem_1864 {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i j : ℕ} (hj : 1 ≤ j)
    (hij : i ≤ j + 1) :
    combinatorics_graph_prop_lem_824 (convexMeasureDef_900 B₁) (j * μ) μ ≤ ENNReal.ofReal (logSumDef_6 B₁ μ i) := by
  have hm := convex_measure_lt_lem_96 B₁
  rw [sum_integral_mem_lem (convex_measure_lt_lem_98 B₁) hμ hj, logSumDef_6,
    ENNReal.ofReal_sum_of_nonneg fun B _ => log_le_lem_1188 B₁ B μ i]
  refine Finset.sum_le_sum fun B hB => ?_
  have val_fld_2436 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  refine (log_integral_le_lem_16 hm hμ (by omega) j
    fun u hu => convex_measure_le_lem_2256 hm hμ B j hu).trans ?_
  have he := convex_measure_lt_lem_94 B
  have hij' : (i : ℝ) ≤ j + 1 := by exact_mod_cast hij
  have hc : 1 - 4 * B * μ / convexMeasureDef_900 B₁ - 4 * j * convexMeasureDef_282 B ≤
      convexMeasureDef_722 B₁ B μ - 4 * convexMeasureDef_282 B * (i + 1 / 2) - convexMeasureDef_282 B := by
    have h1 : convexMeasureDef_444 B - 4 * B * μ / convexMeasureDef_900 B₁ ≤ convexMeasureDef_722 B₁ B μ := le_max_left _ _
    rw [convex_measure_eq_lem_846] at h1
    nlinarith [mul_le_mul_of_nonneg_left hij' he.le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (Real.log (1 + 1 / (B : ℝ))) (8 * convexMeasureDef_282 B)]
  refine mul_le_mul_of_nonneg_left ?_ (log_le_lem_62 B)
  exact (pow_le_pow_left₀ (le_max_right _ _) (max_le_max hc le_rfl) 2).trans
    (convex_measure_le_lem_4362 B₁ val_fld_2436 hμ i).1

theorem convex_measure_le_lem_3054 {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i j : ℕ} (hj : 1 ≤ j)
    (hij : i = j + 5) :
    ENNReal.ofReal (logSumDef_6 B₁ μ i) ≤ combinatorics_graph_prop_lem_824 (convexMeasureDef_900 B₁) (j * μ) μ := by
  have hm := convex_measure_lt_lem_96 B₁
  rw [sum_integral_mem_lem (convex_measure_lt_lem_98 B₁) hμ hj, logSumDef_6,
    ENNReal.ofReal_sum_of_nonneg fun B _ => log_le_lem_1188 B₁ B μ i]
  refine Finset.sum_le_sum fun B hB => ?_
  have val_fld_2436 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have he := convex_measure_lt_lem_94 B
  refine le_trans ?_ (log_integral_le_lem_6 hm hμ (by omega) j
    (a := max (convexMeasureDef_722 B₁ B μ - 4 * convexMeasureDef_282 B * i) 0) (le_max_right _ _) ?_)
  · apply ENNReal.ofReal_le_ofReal
    rw [mul_assoc (Real.log (1 + 1 / (B : ℝ))) (8 * convexMeasureDef_282 B)]
    exact mul_le_mul_of_nonneg_left (convex_measure_le_lem_4362 B₁ val_fld_2436 hμ i).2 (log_le_lem_62 B)
  · intro u hu
    rcases le_or_gt (convexMeasureDef_722 B₁ B μ - 4 * convexMeasureDef_282 B * i) 0 with h | h
    · rw [max_eq_right h]; exact le_max_right _ _
    · rw [max_eq_left h.le]
      refine le_max_of_le_left ?_
      have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have h_abs_lt_hyp_2 : 0 < convexMeasureDef_722 B₁ B μ := by nlinarith
      have hx : 0 < convexMeasureDef_444 B - 4 * B * μ / convexMeasureDef_900 B₁ := by
        by_contra hc
        push_neg at hc
        have : convexMeasureDef_722 B₁ B μ = 0 := max_eq_right hc
        linarith
      have hγ : convexMeasureDef_722 B₁ B μ = 1 + 8 * convexMeasureDef_282 B - 4 * B * μ / convexMeasureDef_900 B₁ := by
        rw [← convex_measure_eq_lem_846]; exact max_eq_left hx.le
      subst hij
      push_cast at h ⊢
      rw [hγ] at h ⊢
      have key := convex_measure_le_lem_1984 hm hμ val_fld_2436 j hu (by linarith)
      linarith

theorem convex_measure_le_lem_3660 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ : ℝ} (hμ : 0 < μ) {i : ℕ} (hi : 1 ≤ i) :
    combinatorics_graph_prop_lem_824 (convexMeasureDef_900 B₁) (i * μ) μ ≤ ENNReal.ofReal (logSumDef_6 B₁ μ i) :=
  convex_measure_le_lem_1864 hμ hi (by omega)

theorem convex_measure_le_lem_642 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ : ℝ} (hμ : 0 < μ) {i : ℕ} (hi : 6 ≤ i) :
    ENNReal.ofReal (logSumDef_6 B₁ μ i) ≤ combinatorics_graph_prop_lem_824 (convexMeasureDef_900 B₁) (((i : ℝ) - 5) * μ) μ := by
  have := convex_measure_le_lem_3054 (B₁ := B₁) hμ (i := i) (j := i - 5) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 5 ≤ i)] at this
  push_cast at this
  exact this

end AnalyticZeroFree.WittSubspaceNs8
