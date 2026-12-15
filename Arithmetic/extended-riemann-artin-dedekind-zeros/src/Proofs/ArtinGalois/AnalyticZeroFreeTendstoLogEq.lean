module

public import Proofs.ArtinGalois.AnalyticZeroFreeFrobeniusConvexMeasureNs2038
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLePart14
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeLogLe826

@[expose] public section

namespace AnalyticZeroFree

open Real MeasureTheory Filter Topology NumberField


variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

theorem tendsto_log_eq_lem_4 {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => b / Real.log x) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa [div_eq_mul_inv] using (Real.tendsto_log_atTop.inv_tendsto_atTop).const_mul b
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos hb (Real.log_pos hx)

theorem artin_galois_eq_lem_9826 : ConvexMeasureNs1848 (primeAbsDef_8 L) := by
  classical
  intro A hA
  obtain ⟨K, hK⟩ := finrank_log_eventually_of_galois_lem L
  obtain ⟨C, hC, h_lt_hyp_398⟩ := sum_eventually_lem_20
  set n : ℝ := (Module.finrank ℚ L : ℝ) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast Module.finrank_pos
  set K₀ := max K 0 with hK₀
  set M := rexp (3 * n + 2 * K₀) with hM
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have prop_fld_1538 : 0 < M := by positivity
  set a := 1 / (M * rexp 1 * C * A) with ha
  have ha0 : 0 < a := by positivity
  set B := C / a + 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B, 1, one_pos, ?_⟩
  have t1 := tendsto_log_eq_lem_4 ha0
  have t2 := tendsto_log_eq_lem_4 (mul_pos prop_fld_1538 ha0)
  have matrix_linear_le_lem_2088 := tendsto_log_eq_lem_4 (by positivity : (0 : ℝ) < 1 / A)
  filter_upwards [t1.eventually hK, t2.eventually hK, t1.eventually h_lt_hyp_398, matrix_linear_le_lem_2088.eventually h_lt_hyp_398,
    eventually_gt_atTop 1] with x h1 h2 h3 h4 hx
  have h_step_hyp_15620 : 0 < Real.log x := Real.log_pos hx
  set ε := a / Real.log x with hε
  have hε0 : 0 < ε := div_pos ha0 h_step_hyp_15620
  have h_le_hyp_2612 : M * a / Real.log x = M * ε := by rw [hε, mul_div_assoc]
  have hη : 1 / A / Real.log x = 1 / (A * Real.log x) := by rw [div_div]
  rw [h_le_hyp_2612] at h2
  rw [hη] at h4
  set φ₁ := ∑' m, zetaLseriesDef_18 L ε m
  set φ₂ := ∑' m, zetaLseriesDef_18 L (M * ε) m
  have h_le_hyp_3986 : Real.log (1 / (M * ε)) = Real.log (1 / ε) - Real.log M := by
    rw [show 1 / (M * ε) = (1 / ε) / M by field_simp, Real.log_div (by positivity) prop_fld_1538.ne']
  have hdiff : 3 ≤ φ₁ - φ₂ := by
    have h_log_le_hyp_124 : Real.log M = 3 * n + 2 * K₀ := Real.log_exp _
    have a1 := (abs_le.mp h1).1
    have a2 := (abs_le.mp h2).2
    rw [h_le_hyp_3986, h_log_le_hyp_124] at a2
    have h_subset_hyp_216 : K ≤ K₀ := le_max_left _ _
    have : 3 * n ≤ n * (φ₁ - φ₂) := by nlinarith
    nlinarith
  have hs1 := prime_sum_lt_lem L hε0
  have det_eq_lem_132 := prime_sum_lt_lem L (mul_pos prop_fld_1538 hε0)
  have h_le_hyp_860 : ∀ m ∉ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊, IsCoreArithmeticLePred6 L x A B m = 0 := fun m hm => by
    simp [IsCoreArithmeticLePred6, hm]
  have h_step_hyp_14074 : Summable (IsCoreArithmeticLePred6 L x A B) := summable_of_ne_finset_zero h_le_hyp_860
  have hsa := (core_arithmetic_eq_lem_17756 (by positivity : (0 : ℝ) < 1 / (A * Real.log x))).mul_left
    (M * ε * rexp 1)
  have finrank_le_lem_260 := (core_arithmetic_eq_lem_17756 hε0).mul_left (1 / (B * Real.log x))
  have hsum : φ₁ - φ₂ ≤ M * ε * rexp 1 * ∑' m, IsLogPrimeLePred (1 / (A * Real.log x)) m +
      ∑' m, IsCoreArithmeticLePred6 L x A B m + 1 / (B * Real.log x) * ∑' m, IsLogPrimeLePred ε m := by
    rw [← Summable.tsum_sub hs1 det_eq_lem_132, ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add hsa h_step_hyp_14074, ← Summable.tsum_add (hsa.add h_step_hyp_14074) finrank_le_lem_260]
    exact Summable.tsum_le_tsum (fun m => log_le_lem_1066 L hx hA hB0 hε0 hM1 m)
      (hs1.sub det_eq_lem_132) ((hsa.add h_step_hyp_14074).add finrank_le_lem_260)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : M * ε * rexp 1 * ∑' m, IsLogPrimeLePred (1 / (A * Real.log x)) m ≤ 1 := by
    calc M * ε * rexp 1 * ∑' m, IsLogPrimeLePred (1 / (A * Real.log x)) m
        ≤ M * ε * rexp 1 * (C / (1 / (A * Real.log x))) := by gcongr
      _ = 1 := by
        rw [hε, ha]
        field_simp
  have h_step_hyp_34514 : 1 / (B * Real.log x) * ∑' m, IsLogPrimeLePred ε m ≤ 1 := by
    calc 1 / (B * Real.log x) * ∑' m, IsLogPrimeLePred ε m ≤ 1 / (B * Real.log x) * (C / ε) := by
          gcongr
      _ = C / (a * B) := by
          rw [hε]
          field_simp
      _ ≤ 1 := by
          rw [div_le_one (by positivity), hB, mul_add, mul_div_cancel₀ _ ha0.ne']
          linarith
  have hmid : ∑' m, IsCoreArithmeticLePred6 L x A B m =
      ∑ q ∈ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊ with q ∈ primeAbsDef_8 L, (1 : ℝ) / q := by
    rw [tsum_eq_sum h_le_hyp_860, Finset.sum_filter]
    exact Finset.sum_congr rfl fun m hm => by simp [IsCoreArithmeticLePred6, hm]
  rw [← hmid]
  linarith

open scoped Classical in
theorem log_sum_le_lem_46 {A : ℝ} (hA : 0 < A) :
    ∃ B c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∃ Y : ℝ, x ^ A ≤ Y ∧ Y ≤ x ^ B ∧
      c * Y ≤ ∑ p ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with p ∈ primeAbsDef_8 L, Real.log p := by
  obtain ⟨B', c', hc', matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := artin_galois_eq_lem_9826 L A hA
  set D := max (B' - A) 0 / Real.log 2 with hD
  have hD0 : 0 ≤ D := div_nonneg (le_max_right _ _) (Real.log_nonneg one_le_two)
  refine ⟨B', A * c' / (D + 1), by positivity, ?_⟩
  filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12, eventually_ge_atTop (rexp 1)] with x hx hxe
  have hx1 : 1 < x := lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9]) hxe
  have h_step_hyp_15620 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxe
  have hx0 : 1 ≤ x ^ A := Real.one_le_rpow hx1.le hA.le
  have h_step_hyp_31534 : x ^ A ≤ x ^ B' := by
    obtain ⟨q, hq⟩ := Finset.nonempty_of_sum_ne_zero (by linarith : (∑ q ∈ Finset.Icc ⌈x ^ A⌉₊
      ⌊x ^ B'⌋₊ with q ∈ primeAbsDef_8 L, (1 : ℝ) / q) ≠ 0)
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    calc x ^ A ≤ q := Nat.ceil_le.mp hq.1.1
      _ ≤ x ^ B' := (Nat.le_floor_iff (by positivity)).mp hq.1.2
  obtain ⟨j, h_mem_hyp_632, h_step_hyp_38690, h_step_hyp_50830⟩ := log_sum_exists_lem_2 (primeAbsDef_8 L) hx0 h_step_hyp_31534 hx
  set J := ⌊Real.logb 2 (x ^ B' / x ^ A)⌋₊ with matrix_eq_zero_lem_168
  set Y := (2 : ℝ) ^ j * x ^ A with hY
  have h_mem_hyp_1628 : x ^ A ≤ Y := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  have h_le_hyp_11368 : 1 ≤ Y := hx0.trans h_mem_hyp_1628
  refine ⟨Y, h_mem_hyp_1628, h_step_hyp_38690, ?_⟩
  have h_log_hyp_74 : A * Real.log x ≤ Real.log Y := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by positivity) h_mem_hyp_1628
  have h_le_hyp_12792 : (J : ℝ) + 1 ≤ (D + 1) * Real.log x := by
    have h_log_hyp_354 : Real.logb 2 (x ^ B' / x ^ A) = (B' - A) * Real.log x / Real.log 2 := by
      rw [Real.logb, Real.log_div (by positivity) (by positivity),
        Real.log_rpow (by linarith), Real.log_rpow (by linarith)]
      ring
    have h1 : (J : ℝ) ≤ D * Real.log x := by
      calc (J : ℝ) ≤ Real.logb 2 (x ^ B' / x ^ A) :=
            Nat.floor_le (Real.logb_nonneg one_lt_two ((one_le_div (by positivity)).mpr h_step_hyp_31534))
        _ = (B' - A) * Real.log x / Real.log 2 := h_log_hyp_354
        _ ≤ max (B' - A) 0 * Real.log x / Real.log 2 := by
            gcongr
            exact le_max_left _ _
        _ = D * Real.log x := by
            rw [hD]
            ring
    nlinarith
  have h_lt_hyp_1466 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  calc A * c' / (D + 1) * Y = Y * (A * Real.log x) * (c' / ((D + 1) * Real.log x)) := by
        field_simp
    _ ≤ Y * Real.log Y * (c' / ((J : ℝ) + 1)) := by
        gcongr
        exact mul_nonneg (by positivity) (Real.log_nonneg h_le_hyp_11368)
    _ ≤ Y * Real.log Y * ∑ q ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with q ∈ primeAbsDef_8 L, (1 : ℝ) / q := by
        gcongr
        exact mul_nonneg (by positivity) (Real.log_nonneg h_le_hyp_11368)
    _ ≤ _ := log_sum_le_lem_146 (primeAbsDef_8 L) h_le_hyp_11368

end AnalyticZeroFree
