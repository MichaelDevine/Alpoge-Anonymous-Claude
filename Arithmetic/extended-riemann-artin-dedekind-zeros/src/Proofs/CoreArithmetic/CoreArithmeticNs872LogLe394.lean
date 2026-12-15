module
public import Proofs.ConvexMeasure.CoreArithmeticNs872MatrixLinearNs1402
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872

open AnalyticZeroFree

set_option maxHeartbeats 800000 in
theorem log_le_lem_394 : ∀ (C₀ c : ℕ) (ϑ K B : ℝ), 0 < ϑ → 1 ≤ C₀ → 1 ≤ c → ∃ x₀ : ℝ, 1 ≤ x₀ ∧
    ∀ {ce : ℕ} {b₀ b a x : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} {M : ℕ},
    x₀ ≤ x → ConvexMeasureNs1532.LogStruct46 ce (c * ⌈b⌉₊) B x sc h → x ^ ϑ ≤ sc.n → (sc.n : ℝ) ≤ x ^ (0.95 : ℝ) →
    2 ≤ b₀ → b₀ ≤ b → a ≤ b → x ^ (-a) ≤ η → η ≤ x ^ (-(C₀ * b₀)) → (M : ℝ) ≤ x ^ b →
    MatrixLinearNs1402 ce c C₀ B x (x ^ b₀) (x ^ b) sc h η M ∧
      K * Real.log x ^ 2 * Real.log (h * sc.T) ^ 2 ≤ sc.n := by
  intro C₀ c ϑ K B val_fld_2606 hC₀ hc
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 8 / ϑ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = (|K| + 1) * (B ^ 2 + 1) * (D + 1) ^ 4 + 2 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; positivity
  have hK1 : 1 ≤ |K| + 1 := by linarith [abs_nonneg K]
  have hB1 : 1 ≤ B ^ 2 + 1 := by linarith [sq_nonneg B]
  have hD1 : 1 ≤ (D + 1) ^ 4 := one_le_pow₀ (by linarith)
  have h_eq_hyp_594 : D ≤ (D + 1) ^ 4 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ D + 1) (by norm_num))
  have h_nat_deg_eq_hyp_30 : |B| ≤ B ^ 2 + 1 := by nlinarith [sq_abs B, abs_nonneg B]
  have hP0 : 0 ≤ (|K| + 1) * (B ^ 2 + 1) * (D + 1) ^ 4 := by positivity
  have h_le_hyp_668 : 2 ≤ R := by rw [hR]; linarith
  refine ⟨max (max 100 (20 * (|B| + 1))) (R ^ (8 / ϑ)),
    le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro ce b₀ b a x sc h η M hx hS hnl h_eq_hyp_2426 hb₀ h_le_hyp_5666 hab h_mem_hyp_2914 h_mem_hyp_272 hM
  have h_le_hyp_1736 : 100 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxB : 20 * (|B| + 1) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxR : R ^ (8 / ϑ) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have h_le_hyp_4022 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_le_hyp_5122 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = x ^ (ϑ / 8) := ⟨_, rfl⟩
  have h_mem_hyp_98 : R ≤ u := by
    have h1 : (R ^ (8 / ϑ)) ^ (ϑ / 8) ≤ x ^ (ϑ / 8) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) hxR (by positivity)
    rwa [← Real.rpow_mul (by linarith), show 8 / ϑ * (ϑ / 8) = 1 by field_simp, Real.rpow_one, ← hu] at h1
  have hu1 : 1 ≤ u := by linarith
  have h_step_hyp_10218 : Real.log x ≤ D * u := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x ^ (ϑ / 8) by positivity)
    rw [Real.log_rpow hx0, ← hu] at h1
    calc Real.log x = D * (ϑ / 8 * Real.log x) := by rw [hD]; field_simp
      _ ≤ D * u := mul_le_mul_of_nonneg_left (by linarith) hD0.le
  have h_le_hyp_6828 : x ^ ϑ = u ^ 8 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
  have h_le_hyp_14442 : u ^ 2 ≤ u ^ 8 := pow_le_pow_right₀ hu1 (by norm_num)
  have h_le_hyp_5412 : u ^ 5 ≤ u ^ 8 := pow_le_pow_right₀ hu1 (by norm_num)
  have h_le_hyp_11468 : u ^ 8 ≤ sc.n := h_le_hyp_6828 ▸ hnl
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans hS.prop_fld_1688
  have h_mem_hyp_2814 : 0 < h * sc.T := by positivity
  have h_log_le_hyp_514 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have hceil : (2 : ℝ) ≤ ⌈b⌉₊ := le_trans (by linarith) (Nat.le_ceil b)
  have hk : ((c * ⌈b⌉₊ : ℕ) : ℝ) * Real.log (h * sc.T) ≤ Real.log sc.Y := by
    have h1 : (h * sc.T) ^ (c * ⌈b⌉₊) ≤ sc.Y := hS.convex_measure_le_lem_1784.trans sc.combinatorics_graph_le_lem_1604
    have h2 := Real.log_le_log (pow_pos h_mem_hyp_2814 _) h1
    rwa [Real.log_pow] at h2
  have h_step_hyp_56102 : Real.log sc.Y ≤ |B| * Real.log x :=
    hS.log_le_fld_68.trans (mul_le_mul_of_nonneg_right (le_abs_self B) h_le_hyp_4022)
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hcb : (c : ℝ) ≤ ((c * ⌈b⌉₊ : ℕ) : ℝ) := by
    push_cast; nlinarith
  have h_log_hyp_10 : c * Real.log (h * sc.T) ≤ |B| * Real.log x :=
    (mul_le_mul_of_nonneg_right hcb h_log_le_hyp_514).trans (hk.trans h_step_hyp_56102)
  have h_log_hyp_176 : Real.log (h * sc.T) ≤ |B| * Real.log x :=
    (le_mul_of_one_le_left h_log_le_hyp_514 hc1).trans h_log_hyp_10
  have h_abs_le_hyp_22 : 0 ≤ |B| * Real.log x := mul_nonneg (abs_nonneg B) h_le_hyp_4022
  have h_abs_le_hyp_148 : |B| * D ≤ R := by
    have h1 : |B| * D ≤ (B ^ 2 + 1) * (D + 1) ^ 4 := mul_le_mul h_nat_deg_eq_hyp_30 h_eq_hyp_594 hD0.le (by positivity)
    have h2 : (B ^ 2 + 1) * (D + 1) ^ 4 ≤ (|K| + 1) * (B ^ 2 + 1) * (D + 1) ^ 4 := by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hK1
    rw [hR]; linarith
  have h_log_abs_le_hyp_8 : |B| * Real.log x ≤ sc.n := by
    calc |B| * Real.log x ≤ |B| * (D * u) := mul_le_mul_of_nonneg_left h_step_hyp_10218 (abs_nonneg B)
      _ = (|B| * D) * u := by ring
      _ ≤ u * u := mul_le_mul_of_nonneg_right (h_abs_le_hyp_148.trans h_mem_hyp_98) (by linarith)
      _ = u ^ 2 := by ring
      _ ≤ sc.n := h_le_hyp_14442.trans h_le_hyp_11468
  have h_log_le_hyp_42 : Real.log x ≤ 20 * x ^ (0.05 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < x ^ (0.05 : ℝ) by positivity)
    rw [Real.log_rpow hx0] at h1
    linarith
  have hx2 : x * x = x ^ (2 : ℕ) := by ring
  have h_le_hyp_15186 : (sc.n : ℝ) * Real.log sc.Y ≤ x ^ (2 : ℕ) := by
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have hxx : x ^ (0.95 : ℝ) * x ^ (0.05 : ℝ) = x := by
      rw [← Real.rpow_add hx0]; norm_num
    calc (sc.n : ℝ) * Real.log sc.Y ≤ sc.n * (|B| * Real.log x) := mul_le_mul_of_nonneg_left h_step_hyp_56102 core_arithmetic_le_lem_1142
      _ ≤ x ^ (0.95 : ℝ) * (|B| * Real.log x) := mul_le_mul_of_nonneg_right h_eq_hyp_2426 h_abs_le_hyp_22
      _ ≤ x ^ (0.95 : ℝ) * (|B| * (20 * x ^ (0.05 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_log_le_hyp_42 (abs_nonneg B)) (by positivity)
      _ = 20 * |B| * (x ^ (0.95 : ℝ) * x ^ (0.05 : ℝ)) := by ring
      _ = 20 * |B| * x := by rw [hxx]
      _ ≤ x * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
      _ = x ^ (2 : ℕ) := hx2
  have h_log_hyp_20 : Real.log (h * sc.T) ≤ x ^ (2 : ℕ) := by
    rw [← hx2]
    calc Real.log (h * sc.T) ≤ |B| * Real.log x := h_log_hyp_176
      _ ≤ |B| * x := mul_le_mul_of_nonneg_left h_le_hyp_5122 (abs_nonneg B)
      _ ≤ x * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
  have h_step_hyp_52526 : ∀ {t : ℝ}, 2 ≤ t → x ^ (2 : ℕ) ≤ x ^ t := fun ht => by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have h_eq_hyp_5506 := h_step_hyp_52526 hb₀
  have h_eq_hyp_7384 := h_step_hyp_52526 (hb₀.trans h_le_hyp_5666)
  have h_le_hyp_11280 : (100 : ℝ) ≤ x ^ (2 : ℕ) := by nlinarith
  have h_lt_hyp_260 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_mem_hyp_2914
  have hcle : c ≤ c * ⌈b⌉₊ := Nat.le_mul_of_pos_right c (by exact_mod_cast (show (0 : ℝ) < ⌈b⌉₊ by linarith))
  have core_arithmetic_exists_lem_630 : CoreArithmeticNs130.LogStruct c (x ^ b) sc h η M :=
    { ge := h_le_hyp_11280.trans h_eq_hyp_7384
      pow_le := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        refine le_trans ?_ hS.artin_galois_le_lem_1846
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
        push_cast
        rw [mul_comm b]; exact mul_le_mul_of_nonneg_left (Nat.le_ceil b) (by positivity)
      names := hM
      eta := by
        have h1 : η⁻¹ ≤ (x ^ (-a))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos hx0 _) h_mem_hyp_2914
        rw [Real.rpow_neg hx0.le, inv_inv] at h1
        exact h1.trans (Real.rpow_le_rpow_of_exponent_le hx1 hab)
      coreArithmeticDef_1150 := h_le_hyp_15186.trans h_eq_hyp_7384
      hT := h_log_hyp_20.trans h_eq_hyp_7384
      coeff_eq_lem_930 := h_lt_hyp_260
      convex_measure_le_lem_2342 := by
        refine h_mem_hyp_272.trans (le_trans (Real.rpow_le_rpow_of_exponent_le hx1
          (show -((C₀ : ℝ) * b₀) ≤ -2 by
            have : (1 : ℝ) ≤ C₀ := by exact_mod_cast hC₀
            nlinarith)) ?_)
        rw [Real.rpow_neg hx0.le, Real.rpow_two, one_div]
        exact inv_anti₀ (by norm_num) (by nlinarith)
      prop_fld_2204 := by
        have h1 : (2 : ℝ) ≤ sc.n := le_trans (by linarith) (((le_self_pow₀ hu1 (by norm_num)).trans h_le_hyp_11468))
        exact_mod_cast h1 }
  refine ⟨⟨CoreArithmeticNs96.core_arithmetic_prop_lem_3648 hx1 hcle hS, core_arithmetic_exists_lem_630, h_le_hyp_11280.trans h_eq_hyp_5506, Real.rpow_le_rpow_of_exponent_le hx1 h_le_hyp_5666,
    h_lt_hyp_260, ?_, h_le_hyp_15186.trans h_eq_hyp_5506, h_log_hyp_20.trans h_eq_hyp_5506, h_log_hyp_10.trans h_log_abs_le_hyp_8⟩, ?_⟩
  · rw [← Real.rpow_mul hx0.le, show b₀ * -(C₀ : ℝ) = -(C₀ * b₀) by ring]; exact h_mem_hyp_272
  ·
    have hsq : Real.log (h * sc.T) ^ 2 ≤ (|B| * Real.log x) ^ 2 := pow_le_pow_left₀ h_log_le_hyp_514 h_log_hyp_176 2
    have val_fld_1586 : Real.log x ^ 4 ≤ (D * u) ^ 4 := pow_le_pow_left₀ h_le_hyp_4022 h_step_hyp_10218 4
    have h_abs_le_hyp_174 : |K| * B ^ 2 * D ^ 4 ≤ R := by
      have h1 : |K| ≤ |K| + 1 := by linarith
      have h2 : B ^ 2 ≤ B ^ 2 + 1 := by linarith
      have h3 : D ^ 4 ≤ (D + 1) ^ 4 := pow_le_pow_left₀ hD0.le (by linarith) 4
      have h4 : |K| * B ^ 2 * D ^ 4 ≤ (|K| + 1) * (B ^ 2 + 1) * (D + 1) ^ 4 :=
        mul_le_mul (mul_le_mul h1 h2 (sq_nonneg B) (by positivity)) h3 (by positivity) (by positivity)
      rw [hR]; linarith
    have h_lt_hyp_562 : 0 ≤ u ^ 4 := by positivity
    calc K * Real.log x ^ 2 * Real.log (h * sc.T) ^ 2
        ≤ |K| * Real.log x ^ 2 * Real.log (h * sc.T) ^ 2 := by
          gcongr; exact le_abs_self K
      _ ≤ |K| * Real.log x ^ 2 * (|B| * Real.log x) ^ 2 := by gcongr
      _ = |K| * B ^ 2 * Real.log x ^ 4 := by rw [mul_pow, sq_abs]; ring
      _ ≤ |K| * B ^ 2 * (D * u) ^ 4 := by gcongr
      _ = (|K| * B ^ 2 * D ^ 4) * u ^ 4 := by ring
      _ ≤ R * u ^ 4 := mul_le_mul_of_nonneg_right h_abs_le_hyp_174 h_lt_hyp_562
      _ ≤ u * u ^ 4 := mul_le_mul_of_nonneg_right h_mem_hyp_98 h_lt_hyp_562
      _ = u ^ 5 := by ring
      _ ≤ sc.n := h_le_hyp_5412.trans h_le_hyp_11468

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872
