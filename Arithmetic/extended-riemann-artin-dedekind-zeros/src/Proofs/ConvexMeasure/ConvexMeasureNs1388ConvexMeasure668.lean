module

public import Proofs.ConvexMeasure.ConvexMeasureNs1388MatrixLinearNs708
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLtPart4
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1388

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_prop_lem_668 {c j : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {T'' : ℝ} (hW : ArtinGaloisNs1314 c sc g sc.T) (h_step_hyp_26376 : sc.T ≤ T'')
    (deriv_coeff_nat_deg_le_lem_6 : T'' ^ j ≤ sc.T ^ c) (hb : (g.β * T'') ^ j ≤ (g.β * sc.T) ^ c) : ArtinGaloisNs1314 j sc g T'' := by
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ := hW
  have val_fld_2864 : 0 < T'' := by linarith [sc.artin_galois_le_lem_1846]
  refine ⟨h1.trans h_step_hyp_26376, h2.trans h_step_hyp_26376, deriv_coeff_nat_deg_le_lem_6.trans h3, hb.trans h4, hb.trans h5, core_arithmetic_eq_lem_23628, fun P hP => ?_, h_dvd_hyp_98⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ (T'' ^ j)⁻¹ := inv_anti₀ (by positivity) deriv_coeff_nat_deg_le_lem_6
  gcongr

theorem nat_deg_sum_iff_lem (sc : CoreArithmeticNs3364) {β : ℝ} (hβ : 1 ≤ β) {C k cH : ℕ}
    (hC : 10 * (cH + 1) * (2 * k + 3) + 30 * k + 40 ≤ C) (hY : (β * sc.T) ^ C ≤ sc.Y) (q : ℕ) [NeZero q]
    (h_log_hyp_70 : Real.log q ≤ sc.T / 4) :
    ∃ (Q₀ : ℕ) (_ : NeZero Q₀), (q : ℝ) * (4 * sc.T) ^ (k + 10) ≤ Q₀ ∧
      sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ Q₀ ∧ Real.log Q₀ ≤ 2 * sc.T := by
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have h_step_hyp_11512 := CoreArithmeticNs3364.log_le_lem_1206 sc
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
  have h_log_hyp_74 : Real.log sc.Y ≤ sc.T := by nlinarith [sc.log_le_fld_60, h_step_hyp_11512.2.1]
  have h_log_le_hyp_372 : 0 ≤ Real.log β := Real.log_nonneg hβ
  have h_log_le_hyp_166 : Real.log 4 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  have h_log_le_hyp_614 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_log_hyp_580 : Real.log (β * sc.T) = Real.log β + Real.log sc.T :=
    Real.log_mul (by positivity) (by positivity)
  have val_fld_4140 : (C : ℝ) * Real.log (β * sc.T) ≤ sc.T := by
    have hpos : 0 < (β * sc.T) ^ C := pow_pos (by nlinarith) C
    have h1 : Real.log ((β * sc.T) ^ C) ≤ Real.log sc.Y := Real.log_le_log hpos hY
    rw [Real.log_pow] at h1
    linarith
  have h_le_hyp_11608 : 0 ≤ Real.log (β * sc.T) := by rw [h_log_hyp_580]; linarith
  have h_log_le_hyp_1004 : Real.log (4 * sc.T) ≤ 2 * Real.log (β * sc.T) := by
    rw [Real.log_mul (by norm_num) (by positivity), h_log_hyp_580]; linarith
  have h_log_hyp_412 : Real.log (β * (4 * sc.T) ^ (k + 1)) ≤ (2 * k + 3) * Real.log (β * sc.T) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    have : Real.log β ≤ Real.log (β * sc.T) := by rw [h_log_hyp_580]; linarith
    nlinarith
  have val_fld_5610 : 4 * ((k : ℝ) + 10) * Real.log (β * sc.T) ≤ C * Real.log (β * sc.T) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4 * (k + 10) ≤ C by omega)) h_le_hyp_11608
  have val_fld_1540 : 2 * (cH : ℝ) * (2 * k + 3) * Real.log (β * sc.T) ≤ C * Real.log (β * sc.T) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 * cH * (2 * k + 3) ≤ C by nlinarith)) h_le_hyp_11608
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have h_mem_hyp_2608 : 0 < sc.Y := by linarith [h_step_hyp_11512.1]
  have h_le_hyp_834 : 1 ≤ (q : ℝ) * (4 * sc.T) ^ (k + 10) :=
    one_le_mul_of_one_le_of_one_le polynomial_rings_eq_lem_774 (one_le_pow₀ (by linarith))
  have h_log_hyp_494 : Real.log ((q : ℝ) * (4 * sc.T) ^ (k + 10)) ≤ 3 * sc.T / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have e1 : ((k + 10 : ℕ) : ℝ) = (k : ℝ) + 10 := by push_cast; ring
    rw [e1]
    have h1 : ((k : ℝ) + 10) * Real.log (4 * sc.T) ≤ ((k : ℝ) + 10) * (2 * Real.log (β * sc.T)) :=
      mul_le_mul_of_nonneg_left h_log_le_hyp_1004 (by positivity)
    linarith
  have h_log_hyp_120 : Real.log (sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH) ≤ 3 * sc.T / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (cH : ℝ) * Real.log (β * (4 * sc.T) ^ (k + 1)) ≤
        (cH : ℝ) * ((2 * k + 3) * Real.log (β * sc.T)) :=
      mul_le_mul_of_nonneg_left h_log_hyp_412 (Nat.cast_nonneg _)
    have h3 := sc.log_le_fld_60
    linarith
  obtain ⟨M, hM1, hM2, h_le_hyp_13892, h_le_hyp_3986⟩ : ∃ M : ℝ, (q : ℝ) * (4 * sc.T) ^ (k + 10) ≤ M ∧
      sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ M ∧ 1 ≤ M ∧ Real.log M ≤ 3 * sc.T / 2 := by
    rcases le_total ((q : ℝ) * (4 * sc.T) ^ (k + 10)) (sc.Y ^ sc.n * (β * (4 * sc.T) ^ (k + 1)) ^ cH) with h | h
    · exact ⟨_, h, le_rfl, h_le_hyp_834.trans h, h_log_hyp_120⟩
    · exact ⟨_, le_rfl, h, h_le_hyp_834, h_log_hyp_494⟩
  have h_lt_hyp_814 : 0 < ⌈M⌉₊ := Nat.ceil_pos.2 (by linarith)
  have h_le_hyp_1214 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have h_le_hyp_14148 : (⌈M⌉₊ : ℝ) ≤ 2 * M := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  refine ⟨⌈M⌉₊, ⟨h_lt_hyp_814.ne'⟩, hM1.trans h_le_hyp_1214, hM2.trans h_le_hyp_1214, ?_⟩
  have h1 := Real.log_le_log (by positivity) h_le_hyp_14148
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  have := Real.log_two_lt_d9
  linarith

set_option maxHeartbeats 800000 in
theorem exp_le_lem_442 (hS : IsExpGaloisExistsPred) (k : ℕ) :
    ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      MatrixLinearNs708 c sc g q₀ l L m a q →
      ∃ (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹),
        MatrixLinearNs708 k (polyDef_24 sc k hG he) g q₀ l L m a q ∧ (4 * sc.T) ^ 10 ≤ sc.G ∧
        ∃ (Q₀ : ℕ) (_ : NeZero Q₀), (q : ℝ) * (polyDef_24 sc k hG he).T ^ 10 ≤ Q₀ ∧
          (q : ℝ) * (polyDef_24 sc k hG he).T ^ k ≤ Q₀ ∧
          Real.log Q₀ ≤ (polyDef_24 sc k hG he).T / 2 ∧ Nonempty (w.ConvexMeasureNs1206 (polyDef_24 sc k hG he) Q₀ a) := by
  obtain ⟨cH, hH⟩ := log_card_le_of_galois_lem hS
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 10 * (cH + 1) * (2 * k + 3) + 30 * k + 40 := ⟨_, rfl⟩
  refine ⟨C, ?_⟩
  intro w sc g q₀ l L m a q _ h_closed_hyp_32
  obtain ⟨⟨⟨he, h_mem_hyp_2884⟩, hW⟩, hG, hq₀, h_le_hyp_7478, h_step_hyp_45838, hL, hm, hst, hle, hon, h_le_hyp_860, hq, h_log_hyp_70⟩ := h_closed_hyp_32
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans hW.2.2.1
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ val_fld_5822
  have h_step_hyp_14712 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hβ
  have hA : 4 * sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_step_hyp_53676 : ∀ j : ℕ, (4 * sc.T) ^ j ≤ sc.T ^ (2 * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hA j
  have h_mem_hyp_1064 : ∀ j : ℕ, j ≤ C → sc.T ^ j ≤ sc.T ^ C := fun j hj => pow_le_pow_right₀ val_fld_5822 hj
  have h_le_hyp_12984 : ∀ j : ℕ, j ≤ C → (g.β * sc.T) ^ j ≤ (g.β * sc.T) ^ C := fun j hj => pow_le_pow_right₀ h_mem_hyp_3552 hj
  have h_mvpoly_poly_mem_hyp_4 : ∀ i j : ℕ, (g.β * (4 * sc.T) ^ j) ^ i ≤ (g.β * sc.T) ^ ((2 * j + 1) * i) := by
    intro i j
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc g.β * (4 * sc.T) ^ j ≤ g.β * sc.T ^ (2 * j) := mul_le_mul_of_nonneg_left (h_step_hyp_53676 j) (by linarith)
      _ ≤ g.β ^ (2 * j + 1) * sc.T ^ (2 * j + 1) :=
          mul_le_mul (le_self_pow₀ hβ (by omega)) (pow_le_pow_right₀ val_fld_5822 (by omega)) (by positivity)
            (by positivity)
      _ = (g.β * sc.T) ^ (2 * j + 1) := (mul_pow _ _ _).symm
  have val_fld_650 : 8 * sc.T ≤ sc.G := by
    have h1 := h_le_hyp_12984 2 (by omega)
    have h2 : sc.T ^ 2 ≤ (g.β * sc.T) ^ 2 := pow_le_pow_left₀ (by linarith) h_step_hyp_14712 2
    nlinarith
  have h_le_hyp_13034 : (4 * sc.T) ^ 10 ≤ sc.G :=
    ((h_step_hyp_53676 10).trans (h_mem_hyp_1064 _ (by omega))).trans ((pow_le_pow_left₀ (by linarith) h_step_hyp_14712 C).trans hG)
  have h_step_hyp_17292 : 4 * (4 * sc.T) ^ (k + 1) ≤ sc.T ^ C := by
    calc 4 * (4 * sc.T) ^ (k + 1) ≤ sc.T * sc.T ^ (2 * (k + 1)) :=
          mul_le_mul (by linarith) (h_step_hyp_53676 _) (by positivity) (by linarith)
      _ = sc.T ^ (2 * (k + 1) + 1) := by ring
      _ ≤ _ := h_mem_hyp_1064 _ (by omega)
  have h_lt_hyp_2108 : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹ := by
    have hpos : 0 < (4 * sc.T) ^ (k + 1) := by positivity
    have h_lt_hyp_1972 : 0 < sc.T ^ C := by positivity
    calc 4 * sc.e ≤ 4 * (sc.T ^ C)⁻¹ := by linarith
      _ ≤ ((4 * sc.T) ^ (k + 1))⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ h_lt_hyp_1972, inv_mul_eq_div, le_div_iff₀ hpos]
        exact h_step_hyp_17292
  have hb1 : (g.β * (4 * sc.T)) ^ k ≤ (g.β * sc.T) ^ (3 * k) := by
    have := h_mvpoly_poly_mem_hyp_4 k 1
    rw [pow_one] at this
    simpa [show (2 * 1 + 1) * k = 3 * k by ring] using this
  refine ⟨val_fld_650, h_lt_hyp_2108, ⟨⟨⟨?_, h_mem_hyp_2884⟩, ?_⟩, ?_, hq₀, ?_, h_step_hyp_45838, ?_, hm, hst, hle, hon, h_le_hyp_860, ?_, ?_⟩, h_le_hyp_13034, ?_⟩
  · show ((4 * sc.T) ^ (k + 1))⁻¹ ≤ ((4 * sc.T) ^ k)⁻¹
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  · show ArtinGaloisNs1314 k sc g (4 * sc.T)
    exact convex_measure_prop_lem_668 hW (by linarith) ((h_step_hyp_53676 k).trans (h_mem_hyp_1064 _ (by omega))) (hb1.trans (h_le_hyp_12984 _ (by omega)))
  · show (g.β * (4 * sc.T)) ^ k ≤ max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10))
    refine le_max_of_le_right (convex_measure_le_lem_3116 (by positivity) ?_)
    calc ((g.β * (4 * sc.T)) ^ k) ^ 10 ≤ ((g.β * sc.T) ^ (3 * k)) ^ 10 := pow_le_pow_left₀ (by positivity) hb1 10
      _ = (g.β * sc.T) ^ (30 * k) := by rw [← pow_mul]; ring_nf
      _ ≤ (g.β * sc.T) ^ C := h_le_hyp_12984 _ (by omega)
      _ ≤ sc.G := hG
  · show (q₀ : ℝ) ≤ 4 * sc.T
    linarith
  · show Real.exp (L * g.η) ≤ q₀ * (1 - 1 / (4 * sc.T))
    refine hL.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have : 1 / (4 * sc.T) ≤ 1 / sc.T := one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith
  · show (q₀ : ℝ) ^ m * (4 * sc.T) ^ k ≤ q
    exact (mul_le_mul_of_nonneg_left ((h_step_hyp_53676 k).trans (h_mem_hyp_1064 _ (by omega))) (by positivity)).trans hq
  · show Real.log q ≤ 4 * sc.T / 4
    linarith
  · obtain ⟨Q₀, _, hQa, hQb, h_log_le_hyp_1158⟩ := nat_deg_sum_iff_lem sc hβ (C := C) (k := k) (cH := cH) (by omega)
      (hW.2.2.2.1.trans sc.combinatorics_graph_le_lem_1604) q h_log_hyp_70
    have hA1 : 1 ≤ 4 * sc.T := by linarith
    refine ⟨Q₀, inferInstance, ?_, ?_, ?_, ?_⟩
    · show (q : ℝ) * (4 * sc.T) ^ 10 ≤ Q₀
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 (by omega)) (by positivity)).trans hQa
    · show (q : ℝ) * (4 * sc.T) ^ k ≤ Q₀
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 (by omega)) (by positivity)).trans hQa
    · show Real.log Q₀ ≤ 4 * sc.T / 2
      linarith
    · have h_step_hyp_49958 : 4 * sc.T ≤ (4 * sc.T) ^ (k + 1) := le_self_pow₀ hA1 (by omega)
      have deriv_coeff_nat_deg_le_lem_6 : ((4 * sc.T) ^ (k + 1)) ^ cH ≤ sc.T ^ C := by
        rw [← pow_mul]; exact (h_step_hyp_53676 _).trans (h_mem_hyp_1064 _ (by nlinarith))
      have hb : (g.β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ (g.β * sc.T) ^ ((2 * (k + 1) + 1) * cH) := h_mvpoly_poly_mem_hyp_4 cH (k + 1)
      have h_mem_hyp_2310 : (g.β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ (g.β * sc.T) ^ C := hb.trans (h_le_hyp_12984 _ (by nlinarith))
      have hbG : (g.β * (4 * sc.T) ^ (k + 1)) ^ cH ≤ max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) := by
        refine le_max_of_le_right (convex_measure_le_lem_3116 (by positivity) ?_)
        calc ((g.β * (4 * sc.T) ^ (k + 1)) ^ cH) ^ 10 ≤ ((g.β * sc.T) ^ ((2 * (k + 1) + 1) * cH)) ^ 10 :=
              pow_le_pow_left₀ (by positivity) hb 10
          _ = (g.β * sc.T) ^ ((2 * (k + 1) + 1) * cH * 10) := by rw [← pow_mul]
          _ ≤ (g.β * sc.T) ^ C := h_le_hyp_12984 _ (by nlinarith)
          _ ≤ sc.G := hG
      have he1 : sc.e ≤ 1 := sc.tot_deg_le_lem_36.trans (by rw [div_le_one (by linarith)]; linarith)
      have hτ : sc.τ ≤ (((4 * sc.T) ^ (k + 1)) ^ cH)⁻¹ := by
        have val_fld_2864 : 0 < sc.T := by linarith
        have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.polynomial_rings_lt_lem_40.le val_fld_5822
        have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
          pow_le_of_le_one (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) (h1.trans he1) (by norm_num)
        have h3 : (sc.T ^ C)⁻¹ ≤ (((4 * sc.T) ^ (k + 1)) ^ cH)⁻¹ := inv_anti₀ (by positivity) deriv_coeff_nat_deg_le_lem_6
        exact sc.prop_fld_2020.trans (h2.trans (h1.trans (he.trans h3)))
      have h_sum_hyp_174 : ConvexMeasureNs1910 sc.n a := ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
      have matrix_linear_eq_lem_5150 : (Q₀ : ℝ) ≤ Real.exp (4 * sc.T) := by
        rw [← Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₀) : (0 : ℝ) < Q₀)]
        exact Real.exp_le_exp.2 (by linarith)
      have h_eq_hyp_6304 : ArtinGaloisNs1314 cH sc g ((4 * sc.T) ^ (k + 1)) :=
        convex_measure_prop_lem_668 hW ((by linarith : sc.T ≤ 4 * sc.T).trans h_step_hyp_49958) deriv_coeff_nat_deg_le_lem_6 h_mem_hyp_2310
      exact hH w (polyDef_24 sc k val_fld_650 h_lt_hyp_2108) g ((4 * sc.T) ^ (k + 1)) h_step_hyp_49958 le_rfl h_eq_hyp_6304 hbG hτ h_mem_hyp_2884 a Q₀ h_sum_hyp_174 hon hle hQb matrix_linear_eq_lem_5150
