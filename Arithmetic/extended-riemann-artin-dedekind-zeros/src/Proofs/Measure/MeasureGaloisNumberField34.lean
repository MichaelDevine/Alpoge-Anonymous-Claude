module

public import Proofs.Measure.MeasureIntegralGalois4
public import Proofs.NumberField.NumberFieldPrimeFilter
public import Proofs.Finset.LogFinsetSumLe14

@[expose] public section

namespace aux_sym_9833

open Real MeasureTheory Filter Topology NumberField


variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

theorem tendsto_nhds_lem_14 {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => b / Real.log x) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa [div_eq_mul_inv] using (Real.tendsto_log_atTop.inv_tendsto_atTop).const_mul b
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos hb (Real.log_pos hx)

theorem aux_lem_30964 : AuxNs5701 (primeDef_167 L) := by
  classical
  intro A hA
  obtain ⟨K, hK⟩ := finrank_eventually_le_of_galois_lem L
  obtain ⟨C, hC, h_step_10439⟩ := eventually_nhds_le_lem_5
  set n : ℝ := (Module.finrank ℚ L : ℝ) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast Module.finrank_pos
  set K₀ := max K 0 with hK₀
  set M := rexp (3 * n + 2 * K₀) with hM
  have hM1 : 1 ≤ M := Real.one_le_exp (by positivity)
  have aux_sym_7333 : 0 < M := by positivity
  set a := 1 / (M * rexp 1 * C * A) with ha
  have ha0 : 0 < a := by positivity
  set B := C / a + 1 with hB
  have hB0 : 0 < B := by positivity
  refine ⟨B, 1, one_pos, ?_⟩
  have t1 := tendsto_nhds_lem_14 ha0
  have t2 := tendsto_nhds_lem_14 (mul_pos aux_sym_7333 ha0)
  have aux_sym_9222 := tendsto_nhds_lem_14 (by positivity : (0 : ℝ) < 1 / A)
  filter_upwards [t1.eventually hK, t2.eventually hK, t1.eventually h_step_10439, aux_sym_9222.eventually h_step_10439,
    eventually_gt_atTop 1] with x h1 h2 h3 h4 hx
  have h_step_13788 : 0 < Real.log x := Real.log_pos hx
  set ε := a / Real.log x with hε
  have hε0 : 0 < ε := div_pos ha0 h_step_13788
  have h_step_9679 : M * a / Real.log x = M * ε := by rw [hε, mul_div_assoc]
  have hη : 1 / A / Real.log x = 1 / (A * Real.log x) := by rw [div_div]
  rw [h_step_9679] at h2
  rw [hη] at h4
  set φ₁ := ∑' m, auxDef_12401 L ε m
  set φ₂ := ∑' m, auxDef_12401 L (M * ε) m
  have h_step_14570 : Real.log (1 / (M * ε)) = Real.log (1 / ε) - Real.log M := by
    rw [show 1 / (M * ε) = (1 / ε) / M by field_simp, Real.log_div (by positivity) aux_sym_7333.ne']
  have hdiff : 3 ≤ φ₁ - φ₂ := by
    have h_step_5770 : Real.log M = 3 * n + 2 * K₀ := Real.log_exp _
    have a1 := (abs_le.mp h1).1
    have a2 := (abs_le.mp h2).2
    rw [h_step_14570, h_step_5770] at a2
    have h_step_48209 : K ≤ K₀ := le_max_left _ _
    have : 3 * n ≤ n * (φ₁ - φ₂) := by nlinarith
    nlinarith
  have hs1 := aux_lem_26182 L hε0
  have aux_sym_4074 := aux_lem_26182 L (mul_pos aux_sym_7333 hε0)
  have h_step_3053 : ∀ m ∉ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊, finsetDef_15 L x A B m = 0 := fun m hm => by
    simp [finsetDef_15, hm]
  have h_step_12413 : Summable (finsetDef_15 L x A B) := summable_of_ne_finset_zero h_step_3053
  have hsa := (aux_lem_23050 (by positivity : (0 : ℝ) < 1 / (A * Real.log x))).mul_left
    (M * ε * rexp 1)
  have aux_sym_8090 := (aux_lem_23050 hε0).mul_left (1 / (B * Real.log x))
  have hsum : φ₁ - φ₂ ≤ M * ε * rexp 1 * ∑' m, primeLogDef (1 / (A * Real.log x)) m +
      ∑' m, finsetDef_15 L x A B m + 1 / (B * Real.log x) * ∑' m, primeLogDef ε m := by
    rw [← Summable.tsum_sub hs1 aux_sym_4074, ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add hsa h_step_12413, ← Summable.tsum_add (hsa.add h_step_12413) aux_sym_8090]
    exact Summable.tsum_le_tsum (fun m => log_le_lem_573 L hx hA hB0 hε0 hM1 m)
      (hs1.sub aux_sym_4074) ((hsa.add h_step_12413).add aux_sym_8090)
  have aux_sym_8976 : M * ε * rexp 1 * ∑' m, primeLogDef (1 / (A * Real.log x)) m ≤ 1 := by
    calc M * ε * rexp 1 * ∑' m, primeLogDef (1 / (A * Real.log x)) m
        ≤ M * ε * rexp 1 * (C / (1 / (A * Real.log x))) := by gcongr
      _ = 1 := by
        rw [hε, ha]
        field_simp
  have h_step_30432 : 1 / (B * Real.log x) * ∑' m, primeLogDef ε m ≤ 1 := by
    calc 1 / (B * Real.log x) * ∑' m, primeLogDef ε m ≤ 1 / (B * Real.log x) * (C / ε) := by
          gcongr
      _ = C / (a * B) := by
          rw [hε]
          field_simp
      _ ≤ 1 := by
          rw [div_le_one (by positivity), hB, mul_add, mul_div_cancel₀ _ ha0.ne']
          linarith
  have hmid : ∑' m, finsetDef_15 L x A B m =
      ∑ q ∈ Finset.Icc ⌈x ^ A⌉₊ ⌊x ^ B⌋₊ with q ∈ primeDef_167 L, (1 : ℝ) / q := by
    rw [tsum_eq_sum h_step_3053, Finset.sum_filter]
    exact Finset.sum_congr rfl fun m hm => by simp [finsetDef_15, hm]
  rw [← hmid]
  linarith

open scoped Classical in
theorem eventually_filter_le_lem_44 {A : ℝ} (hA : 0 < A) :
    ∃ B c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∃ Y : ℝ, x ^ A ≤ Y ∧ Y ≤ x ^ B ∧
      c * Y ≤ ∑ p ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with p ∈ primeDef_167 L, Real.log p := by
  obtain ⟨B', c', hc', aux_sym_398⟩ := aux_lem_30964 L A hA
  set D := max (B' - A) 0 / Real.log 2 with hD
  have hD0 : 0 ≤ D := div_nonneg (le_max_right _ _) (Real.log_nonneg one_le_two)
  refine ⟨B', A * c' / (D + 1), by positivity, ?_⟩
  filter_upwards [aux_sym_398, eventually_ge_atTop (rexp 1)] with x hx hxe
  have hx1 : 1 < x := lt_of_lt_of_le (by linarith [Real.exp_one_gt_d9]) hxe
  have h_step_13788 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxe
  have hx0 : 1 ≤ x ^ A := Real.one_le_rpow hx1.le hA.le
  have h_step_27813 : x ^ A ≤ x ^ B' := by
    obtain ⟨q, hq⟩ := Finset.nonempty_of_sum_ne_zero (by linarith : (∑ q ∈ Finset.Icc ⌈x ^ A⌉₊
      ⌊x ^ B'⌋₊ with q ∈ primeDef_167 L, (1 : ℝ) / q) ≠ 0)
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    calc x ^ A ≤ q := Nat.ceil_le.mp hq.1.1
      _ ≤ x ^ B' := (Nat.le_floor_iff (by positivity)).mp hq.1.2
  obtain ⟨j, h_step_7750, h_step_34167, h_step_45008⟩ := finset_sum_le_lem_136 (primeDef_167 L) hx0 h_step_27813 hx
  set J := ⌊Real.logb 2 (x ^ B' / x ^ A)⌋₊ with aux_sym_5952
  set Y := (2 : ℝ) ^ j * x ^ A with hY
  have h_step_20285 : x ^ A ≤ Y := le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
  have h_step_40752 : 1 ≤ Y := hx0.trans h_step_20285
  refine ⟨Y, h_step_20285, h_step_34167, ?_⟩
  have h_step_8188 : A * Real.log x ≤ Real.log Y := by
    rw [← Real.log_rpow (by linarith)]
    exact Real.log_le_log (by positivity) h_step_20285
  have h_step_45966 : (J : ℝ) + 1 ≤ (D + 1) * Real.log x := by
    have h_step_37051 : Real.logb 2 (x ^ B' / x ^ A) = (B' - A) * Real.log x / Real.log 2 := by
      rw [Real.logb, Real.log_div (by positivity) (by positivity),
        Real.log_rpow (by linarith), Real.log_rpow (by linarith)]
      ring
    have h1 : (J : ℝ) ≤ D * Real.log x := by
      calc (J : ℝ) ≤ Real.logb 2 (x ^ B' / x ^ A) :=
            Nat.floor_le (Real.logb_nonneg one_lt_two ((one_le_div (by positivity)).mpr h_step_27813))
        _ = (B' - A) * Real.log x / Real.log 2 := h_step_37051
        _ ≤ max (B' - A) 0 * Real.log x / Real.log 2 := by
            gcongr
            exact le_max_left _ _
        _ = D * Real.log x := by
            rw [hD]
            ring
    nlinarith
  have h_step_35628 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  calc A * c' / (D + 1) * Y = Y * (A * Real.log x) * (c' / ((D + 1) * Real.log x)) := by
        field_simp
    _ ≤ Y * Real.log Y * (c' / ((J : ℝ) + 1)) := by
        gcongr
        exact mul_nonneg (by positivity) (Real.log_nonneg h_step_40752)
    _ ≤ Y * Real.log Y * ∑ q ∈ Finset.Icc ⌈Y⌉₊ ⌊2 * Y⌋₊ with q ∈ primeDef_167 L, (1 : ℝ) / q := by
        gcongr
        exact mul_nonneg (by positivity) (Real.log_nonneg h_step_40752)
    _ ≤ _ := log_finset_le_lem_43 (primeDef_167 L) h_step_40752

end aux_sym_9833
