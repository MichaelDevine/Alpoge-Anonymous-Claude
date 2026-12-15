module
public import Proofs.ConvexMeasure.ConvexMeasureNs1532LogLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1532LogAbsNe
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs1532
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

set_option maxHeartbeats 800000 in
theorem log_le_lem_604 : ∀ (c₂ : ℝ) (cG cS : ℕ), IsLogLePred 1 c₂ cG →
    ∀ (ϑ A a₄ MatrixLinearNs650 : ℝ) (K IsZmodLePred10 : ℕ), 0 < ϑ → 6 ≤ K → A + 1 ≤ K → 3 * K ≤ a₄ →
    1000 * (⌈a₄⌉₊ + cG + cS + 3 * K + 20) ≤ IsZmodLePred10 →
    ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, 0 < η → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h : ℝ), sc.n = n → x ^ IsZmodLePred10 ≤ sc.T → 0 < Real.log sc.Y →
      Real.log sc.T ≤ Real.log sc.Y → Real.log sc.Y ≤ B * Real.log x → IsLogLePred54 w sc h η cS →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
    ∀ (r N M' : ℕ) (g : Fin N → ℤ → ℕ) (e₀ G' : ℕ) (sumDef_212 : ℝ), r ≤ n → 1 ≤ N → 1 ≤ M' → ConvexMeasureNs1968 η g → (∀ t k, g t k ≤ r) →
      ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ →
      ((e₀ + (G' + 1) * r : ℕ) : ℝ) ≤ 2 * n * Real.log x ^ 3 → K * max c₂ 0 / Real.log 2 * Real.log x ≤ G' →
      (r + 1) * Real.log 5 + ((cG + cS : ℕ) : ℝ) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 →
      sumDef_212 ≤ MatrixLinearNs650 * n ^ 3 →
      ConvexMeasureNs1330 cG (x ^ K) sc h η (Fintype.card (Fin N × Fin M') * (r + 1)) →
      ConvexMeasureStruct144 w sc h η r (Λ := Fin N × Fin M') (fun α => g α.1) (fun s => e₀ + (G' + 1) * s) sumDef_212 n
        (sc.T ^ (-(3 / 5 : ℝ))) (x ^ (-(K * c₂))) →
      ∃ (artinGaloisDef_162 : ℕ) (E ρ o ε : ℝ), (q : ℝ) * sc.T ^ 10 ≤ 2 ^ artinGaloisDef_162 ∧ (2 : ℝ) ^ artinGaloisDef_162 ≤ 2 * q * sc.T ^ 10 ∧
        0 ≤ E ∧ E ≤ max sumDef_212 0 + 1 ∧ E ≤ x ^ 6 ∧ 0 ≤ ρ ∧ ρ ≤ x ^ a₄ ∧ 0 ≤ o ∧ o ≤ sc.T ^ (-(1 / 2 : ℝ)) ∧
        0 ≤ ε ∧ ε ≤ x ^ (-(A + 1)) ∧
        Nonempty (ConvexMeasureStruct144 w sc h η r (Λ := Fin N × Fin M') (fun α => g α.1) (convexMeasureDef_286 e₀ artinGaloisDef_162) E ρ o ε) := by
  intro c₂ cG cS hG ϑ A a₄ MatrixLinearNs650 K IsZmodLePred10 val_fld_2606 h_le_hyp_4506 hAK h_eq_zero_hyp_52 h_eq_hyp_6320 B
  obtain ⟨x₁, hx₁⟩ := log_le_lem_1454
  obtain ⟨x₂, hx₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop val_fld_2606).eventually_ge_atTop ((cG : ℝ) + cS + 2))
  refine ⟨max (max x₁ x₂) (max (10 ^ 9) (max (|MatrixLinearNs650| + 1) (10 * |B| + 1))), ?_⟩
  intro x hx η hη n hn1 hn2 w sc h hsn hT h_mem_hyp_2608 hTY h_step_hyp_56102 hSup q _ norm_le_lem_540 hq3 r N M' g e₀ G' sumDef_212 hr hN hM' h_step_hyp_43736 hg
    hNM absDef_164 hG' he₀ h_closed_hyp_24 h_le_hyp_8786 S
  obtain ⟨⟨h_eq_hyp_6694, hx₂'⟩, hxb, hxK, hxB⟩ :
      (x₁ ≤ x ∧ x₂ ≤ x) ∧ (10 : ℝ) ^ 9 ≤ x ∧ |MatrixLinearNs650| + 1 ≤ x ∧ 10 * |B| + 1 ≤ x := by
    simpa only [max_le_iff] using hx
  have hx1 : (1 : ℝ) ≤ x := by linarith only [hxb]
  have hx0 : (0 : ℝ) < x := by linarith only [hx1]
  have h_le_hyp_3590 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_step_hyp_15620 : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith only [])
  have h_le_hyp_7126 : (1000 : ℝ) * ((⌈a₄⌉₊ : ℝ) + cG + cS + 3 * K + 20) ≤ IsZmodLePred10 := by exact_mod_cast h_eq_hyp_6320
  have h_le_hyp_2818 : a₄ ≤ (⌈a₄⌉₊ : ℝ) := Nat.le_ceil a₄
  have h_le_hyp_12686 : (0 : ℝ) ≤ cG := Nat.cast_nonneg _
  have h_step_hyp_44846 : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have h_le_hyp_7320 : (20000 : ℝ) ≤ IsZmodLePred10 := by
    linarith only [h_le_hyp_7126, (Nat.cast_nonneg ⌈a₄⌉₊ : (0 : ℝ) ≤ ⌈a₄⌉₊), h_le_hyp_12686, h_step_hyp_44846, hK0]
  have h_ne_zero_hyp_130 : IsZmodLePred10 ≠ 0 := by omega
  have h_step_hyp_20156 : x ≤ sc.T := (le_self_pow₀ hx1 h_ne_zero_hyp_130).trans hT
  have val_fld_2864 : 0 < sc.T := by linarith only [h_step_hyp_20156, hx0]
  have val_fld_5822 : 1 ≤ sc.T := by linarith only [h_step_hyp_20156, hx1]
  have h_ne_zero_hyp_1346 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_log_le_hyp_138 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
  have h_mem_hyp_1610 : Real.log 5 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith only [h_step_hyp_20156, hxb])
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h_log_eq_hyp_10 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h_log_lt_hyp_28 : 0 < Real.log 2 := by linarith only [polynomial_rings_mem_of_mvpoly_poly_lem_170]
  have h_step_hyp_44922 : Real.log sc.T ≤ |B| * x := by
    have h1 : B * Real.log x ≤ |B| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self B) h_le_hyp_3590
    have h2 : |B| * Real.log x ≤ |B| * x := mul_le_mul_of_nonneg_left h_step_hyp_15620 (abs_nonneg B)
    linarith only [h1, h2, h_step_hyp_56102, hTY]
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show (0.95 : ℝ) ≤ 1 by norm_num))
  have hrn : (r : ℝ) ≤ n := by exact_mod_cast hr
  have hrx : (r : ℝ) ≤ x := hrn.trans hnx
  have h_le_hyp_4664 : (cG : ℝ) + cS + 2 ≤ n := (hx₂ x hx₂').trans hn1
  have h_prime_mem_hyp_6 : ∀ p y : ℝ, 0 ≤ y → p ≤ (IsZmodLePred10 : ℝ) * y → x ^ p ≤ sc.T ^ y := by
    intro p y hy hp
    calc x ^ p ≤ x ^ ((IsZmodLePred10 : ℝ) * y) := Real.rpow_le_rpow_of_exponent_le hx1 hp
      _ = (x ^ (IsZmodLePred10 : ℝ)) ^ y := Real.rpow_mul hx0.le _ _
      _ = (x ^ IsZmodLePred10) ^ y := by rw [Real.rpow_natCast]
      _ ≤ sc.T ^ y := Real.rpow_le_rpow (pow_nonneg hx0.le _) hT hy
  have h_eq_hyp_5220 : ∀ (k : ℕ) (y : ℝ), 0 ≤ y → (k : ℝ) ≤ (IsZmodLePred10 : ℝ) * y → x ^ k ≤ sc.T ^ y := by
    intro k y hy hk
    rw [← Real.rpow_natCast]
    exact h_prime_mem_hyp_6 _ _ hy hk
  have h_step_hyp_38312 : ∀ y : ℝ, 0 ≤ y → 1 ≤ (IsZmodLePred10 : ℝ) * y → x ≤ sc.T ^ y := by
    intro y hy hk
    simpa using h_eq_hyp_5220 1 y hy (by simpa using hk)
  have h_le_hyp_1240 : x ≤ x ^ K := le_self_pow₀ hx1 (by omega)
  have h_le_hyp_7058 : x ^ 6 ≤ x ^ K := pow_le_pow_right₀ hx1 h_le_hyp_4506
  have h_step_hyp_7176 : 0 < x ^ K := pow_pos hx0 K
  have hΘ : (10 : ℝ) ^ 9 ≤ x ^ K := hxb.trans h_le_hyp_1240
  have hx3 : x ≤ x ^ 3 := le_self_pow₀ hx1 (by norm_num)
  have h_step_hyp_21594 : 0 ≤ x ^ 3 := pow_nonneg hx0.le 3
  have hxx : (10 * |B| + 1) * x ≤ x * x := mul_le_mul_of_nonneg_right hxB hx0.le
  have h_le_hyp_5480 : x * x ≤ x ^ 3 := by
    calc x * x = x * x * 1 := by ring
      _ ≤ x * x * x := mul_le_mul_of_nonneg_left hx1 (mul_self_nonneg x)
      _ = x ^ 3 := by ring
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by linarith only [polynomial_rings_eq_lem_774]
  have h_ne_zero_hyp_2010 : (0 : ℝ) < sc.T ^ 10 := pow_pos val_fld_2864 10
  have h_step_hyp_9322 : (1 : ℝ) ≤ q * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le polynomial_rings_eq_lem_774 (one_le_pow₀ val_fld_5822)
  obtain ⟨artinGaloisDef_162, h_step_hyp_13998, h_step_hyp_38894⟩ := exists_nat_pow_near (show (1 : ℝ) ≤ 2 * (q * sc.T ^ 10) by linarith only [h_step_hyp_9322])
    (show (1 : ℝ) < 2 by norm_num)
  have h_le_hyp_650 : (q : ℝ) * sc.T ^ 10 ≤ 2 ^ artinGaloisDef_162 := by rw [pow_succ (2 : ℝ) artinGaloisDef_162] at h_step_hyp_38894; linarith only [h_step_hyp_38894]
  have h_le_hyp_4128 : (2 : ℝ) ^ artinGaloisDef_162 ≤ 2 * q * sc.T ^ 10 := by rw [mul_assoc]; exact h_step_hyp_13998
  have h_log_hyp_200 : Real.log ((2 : ℝ) ^ artinGaloisDef_162) = artinGaloisDef_162 * Real.log 2 := Real.log_pow _ _
  have h_log_le_hyp_634 : (artinGaloisDef_162 : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log q + 10 * Real.log sc.T := by
    have h1 := Real.log_le_log (pow_pos two_pos artinGaloisDef_162) h_le_hyp_4128
    rw [h_log_hyp_200, Real.log_mul (mul_pos two_pos polynomial_rings_eq_lem_1442).ne' h_ne_zero_hyp_2010.ne', Real.log_mul two_ne_zero polynomial_rings_eq_lem_1442.ne',
      Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  have h_log_le_hyp_660 : Real.log q + 10 * Real.log sc.T ≤ (artinGaloisDef_162 : ℝ) * Real.log 2 := by
    have h1 := Real.log_le_log (by linarith only [h_step_hyp_9322]) h_le_hyp_650
    rw [h_log_hyp_200, Real.log_mul polynomial_rings_eq_lem_1442.ne' h_ne_zero_hyp_2010.ne', Real.log_pow] at h1
    push_cast at h1
    linarith only [h1]
  have h_log_le_hyp_636 : (artinGaloisDef_162 : ℝ) * Real.log 2 ≤ 2 * x ^ 3 := by
    linarith only [h_log_le_hyp_634, hq3, h_step_hyp_44922, hxx, h_le_hyp_5480, h_log_eq_hyp_10, hx1]
  have h_le_hyp_8044 : (artinGaloisDef_162 : ℝ) ≤ 3 * x ^ 3 := by
    have := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170.le (Nat.cast_nonneg artinGaloisDef_162 : (0 : ℝ) ≤ artinGaloisDef_162)
    linarith only [this, h_log_le_hyp_636, h_step_hyp_21594]
  have h_le_hyp_10330 : x ^ 2 ≤ artinGaloisDef_162 := by
    have := mul_le_mul_of_nonneg_left (h_log_eq_hyp_10.le.trans (by norm_num) : Real.log 2 ≤ 1)
      (Nat.cast_nonneg artinGaloisDef_162 : (0 : ℝ) ≤ artinGaloisDef_162)
    linarith only [this, h_log_le_hyp_660, norm_le_lem_540, h_ne_zero_hyp_1346]
  have h_step_hyp_7938 : e₀ + (G' + 1) * r ≤ artinGaloisDef_162 := by
    have : ((e₀ + (G' + 1) * r : ℕ) : ℝ) ≤ artinGaloisDef_162 := absDef_164.trans ((hx₁ x h_eq_hyp_6694 n hn2).trans h_le_hyp_10330)
    exact_mod_cast this
  have h_le_hyp_11086 : e₀ ≤ artinGaloisDef_162 := le_trans (Nat.le_add_right _ _) h_step_hyp_7938
  have hlast : ∀ s, convexMeasureDef_286 e₀ artinGaloisDef_162 s ≤ artinGaloisDef_162 := by
    intro s
    unfold convexMeasureDef_286
    split_ifs <;> omega
  have h_le_hyp_15270 : 2 * x ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : 2 * x ^ 3 ≤ x ^ 10 := by
      have h7 : x ≤ x ^ 7 := le_self_pow₀ hx1 (by norm_num)
      have e1 : x ^ 10 = x ^ 7 * x ^ 3 := by ring
      rw [e1]
      exact mul_le_mul_of_nonneg_right (by linarith only [h7, hxb]) h_step_hyp_21594
    exact h1.trans (h_eq_hyp_5220 10 _ (by norm_num) (by push_cast; linarith only [h_le_hyp_7320]))
  have ha0 : 0 < sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos val_fld_2864 _
  have hab : sc.T ^ (-(1 / 2 : ℝ)) ≤ sc.T ^ (-(1 / 10 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hb : sc.T ^ (-(1 / 10 : ℝ)) ≤ 1 / 4 := by
    rw [Real.rpow_neg val_fld_2864.le]
    have h_step_hyp_48100 : x ≤ sc.T ^ (1 / 10 : ℝ) := h_step_hyp_38312 _ (by norm_num) (by linarith only [h_le_hyp_7320])
    have h4 : (1 / 4 : ℝ)⁻¹ ≤ sc.T ^ (1 / 10 : ℝ) := by
      rw [show (1 / 4 : ℝ)⁻¹ = 4 by norm_num]
      linarith only [h_step_hyp_48100, hxb]
    exact inv_le_of_inv_le₀ (by norm_num) h4
  have h_step_hyp_25706 : sc.T ^ (-(3 / 5 : ℝ)) = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ (-(1 / 10 : ℝ)) := by
    rw [← Real.rpow_add val_fld_2864]
    congr 1
    norm_num
  have h_step_hyp_53464 : sc.T⁻¹ = sc.T ^ (-(1 / 2 : ℝ)) * sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add val_fld_2864, ← Real.rpow_neg_one]
    congr 1
    norm_num
  have h_lt_hyp_1894 := mul_le_mul_of_nonneg_left hb ha0.le
  have h_eq_hyp_3872 := mul_le_mul_of_nonneg_left (hab.trans hb) ha0.le
  have h_le_hyp_1830 : sc.T ^ (-(3 / 5 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) / 2 := by
    rw [h_step_hyp_25706]
    linarith only [h_lt_hyp_1894, ha0]
  have h_step_hyp_43854 : 2 * sc.T ^ (-(3 / 5 : ℝ)) + sc.T⁻¹ ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [h_step_hyp_25706, h_step_hyp_53464]
    linarith only [h_lt_hyp_1894, h_eq_hyp_3872, ha0]
  have abs_sum_le_lem_246 : 0 < sc.T ^ (1 / 2000 : ℝ) := Real.rpow_pos_of_pos val_fld_2864 _
  have hvx : x ≤ sc.T ^ (1 / 2000 : ℝ) := h_step_hyp_38312 _ (by norm_num) (by linarith only [h_le_hyp_7320])
  have h_eq_hyp_9068 : sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) := by
    rw [← Real.rpow_add val_fld_2864]
    congr 1
    norm_num
  have hlv : Real.log sc.T = 2000 * Real.log (sc.T ^ (1 / 2000 : ℝ)) := by
    rw [Real.log_rpow val_fld_2864]
    ring
  have h_le_hyp_11790 : Real.log (sc.T ^ (1 / 2000 : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) :=
    (Real.log_le_sub_one_of_pos abs_sum_le_lem_246).trans (by linarith only [])
  have h_le_hyp_2042 : (x ^ K) ^ 3 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    rw [← pow_mul]
    exact h_eq_hyp_5220 _ _ (by norm_num) (by push_cast; linarith only [h_le_hyp_7126, h_le_hyp_2818, h_eq_zero_hyp_52, h_le_hyp_12686, h_step_hyp_44846, hK0])
  have h_step_hyp_25666 : 10 ^ 9 * sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) * sc.T ^ (1 / 2000 : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hvx, hxb]) abs_sum_le_lem_246.le
  have hw0 : 0 < sc.T ^ (1 / 1000 : ℝ) := Real.rpow_pos_of_pos val_fld_2864 _
  have hsplit : sc.T = sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) := by
    rw [← Real.rpow_add val_fld_2864, show (1 / 1000 : ℝ) + 999 / 1000 = 1 by norm_num, Real.rpow_one]
  have h_eq_hyp_4274 : x ≤ sc.T ^ (999 / 1000 : ℝ) := h_step_hyp_38312 _ (by norm_num) (by linarith only [h_le_hyp_7320])
  have h_step_hyp_21354 : sc.T ^ (1 / 1000 : ℝ) * 4 ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (999 / 1000 : ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith only [h_eq_hyp_4274, hxb]) hw0.le
  have hUT : sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T + 30 * Real.log sc.T ≤ sc.T / 4 := by
    linarith only [hsplit, h_step_hyp_21354]
  have hU : 2 * sc.T ^ (1 / 2000 : ℝ) + (x ^ K) ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T := by
    linarith only [h_eq_hyp_9068, hlv, h_le_hyp_11790, h_le_hyp_2042, h_step_hyp_25666, abs_sum_le_lem_246]
  have h_le_hyp_15454 : (N : ℝ) * M' ≤ x ^ a₄ := by exact_mod_cast hNM
  have h_le_hyp_7894 : 8 * x ≤ x ^ 4 := by
    have e1 : x ^ 4 = x ^ 3 * x := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by linarith only [hx3, hxb]) hx0.le
  have h_step_hyp_28938 : x ^ (a₄ + K + 4) = x ^ a₄ * x ^ K * x ^ 4 := by
    rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_natCast,
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hcard : (N : ℝ) * M' * ((r : ℝ) + 1) * (4 * x ^ K) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_step_hyp_47066 : 0 ≤ x ^ a₄ := Real.rpow_nonneg hx0.le _
    have h1 : (N : ℝ) * M' * ((r : ℝ) + 1) ≤ x ^ a₄ * (2 * x) :=
      mul_le_mul h_le_hyp_15454 (by linarith only [hrx, hx1]) (by linarith only [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]) h_step_hyp_47066
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith only [h_step_hyp_7176] : (0 : ℝ) ≤ 4 * x ^ K)
    have h3 : x ^ a₄ * x ^ K * (8 * x) ≤ x ^ a₄ * x ^ K * x ^ 4 :=
      mul_le_mul_of_nonneg_left h_le_hyp_7894 (mul_nonneg h_step_hyp_47066 h_step_hyp_7176.le)
    have h4 : x ^ (a₄ + K + 4) ≤ sc.T ^ (1 / 1000 : ℝ) := h_prime_mem_hyp_6 _ _ (by norm_num) (by linarith only [h_le_hyp_7126, h_le_hyp_2818, h_le_hyp_12686, h_step_hyp_44846, hK0])
    calc (N : ℝ) * M' * ((r : ℝ) + 1) * (4 * x ^ K) ≤ x ^ a₄ * (2 * x) * (4 * x ^ K) := h2
      _ = x ^ a₄ * x ^ K * (8 * x) := by ring
      _ ≤ x ^ a₄ * x ^ K * x ^ 4 := h3
      _ = x ^ (a₄ + K + 4) := h_step_hyp_28938.symm
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := h4
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := le_trans (pow_pos val_fld_2864 cG).le h_le_hyp_8786.polynomial_rings_le_lem_1844
  have hn3 : (n : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hnx 3
  have hKc : sumDef_212 ≤ |MatrixLinearNs650| * x ^ 3 :=
    h_closed_hyp_24.trans ((mul_le_mul_of_nonneg_right (le_abs_self MatrixLinearNs650) (pow_nonneg (Nat.cast_nonneg _) 3)).trans
      (mul_le_mul_of_nonneg_left hn3 (abs_nonneg _)))
  have hmax : max sumDef_212 0 ≤ |MatrixLinearNs650| * x ^ 3 := max_le hKc (mul_nonneg (abs_nonneg _) h_step_hyp_21594)
  have h_le_hyp_14786 : max sumDef_212 0 + 1 ≤ x ^ 6 := by
    have h1 := mul_le_mul_of_nonneg_right (hxK.trans hx3) h_step_hyp_21594
    have e1 : x ^ 6 = x ^ 3 * x ^ 3 := by ring
    rw [e1]
    linarith only [h1, hmax, hx3, hx1]
  have hinv : 1 / x ^ K ≤ 1 := (div_le_one h_step_hyp_7176).mpr (one_le_pow₀ hx1)
  have hD : logCardSumDef_2 h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) sumDef_212 ≤
      logCardSumDef_2 h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) (max sumDef_212 0) := by
    unfold logCardSumDef_2
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (mul_nonneg infPlaceFinPlaceDiscrDef (Nat.cast_nonneg _)))
  obtain ⟨S₁, -⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.AbelianHeightsNs16.mono
    (D' := logCardSumDef_2 h η r (fun α : Fin N × Fin M' => g α.1) (fun s => e₀ + (G' + 1) * s) (max sumDef_212 0))
    hD le_rfl le_rfl le_rfl S
  have : Nonempty (Fin N × Fin M') := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have h_has_deriv_hyp_10 : (K : ℝ) * max c₂ 0 * Real.log x ≤ G' * Real.log 2 := by
    have e1 : (K : ℝ) * max c₂ 0 / Real.log 2 * Real.log x = (K * max c₂ 0 * Real.log x) / Real.log 2 := by
      ring
    rw [e1, div_le_iff₀ h_log_lt_hyp_28] at hG'
    exact hG'
  have polynomial_rings_prop_lem_1164 : (x ^ K) ^ c₂ ≤ (2 : ℝ) ^ G' := by
    rw [Real.rpow_def_of_pos h_step_hyp_7176, Real.log_pow, ← Real.rpow_natCast (2 : ℝ) G', Real.rpow_def_of_pos two_pos]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (le_max_left c₂ 0) (mul_nonneg hK0 h_le_hyp_3590)
    linarith only [this, h_has_deriv_hyp_10]
  have h_ne_zero_hyp_1798 : ((r : ℝ) + 1) * Real.log 5 + ((cG : ℝ) + cS) * Real.log sc.T ≤ ((e₀ : ℝ) - 1) * Real.log 2 := by
    push_cast at he₀
    linarith only [he₀]
  have combinatoricsGraphDef_634 : ∀ s ≤ r, e₀ + (G' + 1) * s ≤ convexMeasureDef_286 e₀ artinGaloisDef_162 s := by
    intro s hs
    unfold convexMeasureDef_286
    split_ifs with h0
    · subst h0
      simp
    · exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (G' + 1) hs) _) h_step_hyp_7938
  have matrix_linear_prop_lem_1058 : ((r : ℝ) + 1) * Real.log 5 + (cG : ℝ) * Real.log sc.T ≤
      (((e₀ + (G' + 1) * 0 : ℕ) : ℝ) - 1) * Real.log 2 := by
    simp only [mul_zero, add_zero]
    linarith only [h_ne_zero_hyp_1798, mul_nonneg h_step_hyp_44846 h_ne_zero_hyp_1346]
  have matrix_linear_eq_lem_12148 : ∀ s ≤ r, (r : ℝ) ^ 2 * (convexMeasureDef_286 e₀ artinGaloisDef_162 s : ℝ) ≤ x ^ K := by
    intro s _
    have h1 : ((convexMeasureDef_286 e₀ artinGaloisDef_162 s : ℕ) : ℝ) ≤ artinGaloisDef_162 := by exact_mod_cast hlast s
    have h2 : (r : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hrx 2
    have h3 : (r : ℝ) ^ 2 * (convexMeasureDef_286 e₀ artinGaloisDef_162 s : ℝ) ≤ x ^ 2 * (3 * x ^ 3) :=
      mul_le_mul h2 (h1.trans h_le_hyp_8044) (Nat.cast_nonneg _) (pow_nonneg hx0.le 2)
    have h4 : x ^ 2 * (3 * x ^ 3) ≤ x ^ 6 := by
      have e1 : x ^ 6 = x * x ^ 5 := by ring
      have e2 : x ^ 2 * (3 * x ^ 3) = 3 * x ^ 5 := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right (by linarith only [hxb]) (pow_nonneg hx0.le 5)
    linarith only [h3, h4, h_le_hyp_7058]
  have h_eq_hyp_2200 : x ^ (-((K : ℝ) * c₂)) ≤ (x ^ K) ^ (-c₂) :=
    le_of_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; congr 1; ring)
  have h_step_hyp_22272 : ∀ s ≤ r, Real.log ((2 : ℝ) ^ convexMeasureDef_286 e₀ artinGaloisDef_162 s) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    intro s _
    rw [Real.log_pow]
    have h1 : ((convexMeasureDef_286 e₀ artinGaloisDef_162 s : ℕ) : ℝ) * Real.log 2 ≤ artinGaloisDef_162 * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlast s) h_log_lt_hyp_28.le
    linarith only [h1, h_log_le_hyp_636, h_le_hyp_15270]
  have h_step_hyp_21560 : ∀ s ≤ r, (r : ℝ) * Real.log 5 + cS * Real.log sc.T + cG * Real.log sc.T + Real.log 2 ≤
      Real.log ((2 : ℝ) ^ (e₀ + (G' + 1) * s)) := by
    intro s _
    rw [Real.log_pow]
    have h1 : (e₀ : ℝ) ≤ ((e₀ + (G' + 1) * s : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 h_log_lt_hyp_28.le
    linarith only [h_ne_zero_hyp_1798, h2, h_log_le_hyp_138]
  have h_le_hyp_1854 : (cG : ℝ) ≤ n := by linarith only [h_le_hyp_4664, h_step_hyp_44846]
  have h_le_hyp_8268 : (cS : ℝ) ≤ n := by linarith only [h_le_hyp_4664, h_le_hyp_12686]
  have h_le_hyp_15186 : 0 ≤ (n : ℝ) * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) h_mem_hyp_2608.le
  have h_step_hyp_1872 : 2 * (sc.n : ℝ) * Real.log sc.Y + cG * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    rw [hsn]
    have h1 := mul_le_mul_of_nonneg_left hTY h_le_hyp_12686
    have h2 := mul_le_mul_of_nonneg_right h_le_hyp_1854 h_mem_hyp_2608.le
    linarith only [h1, h2]
  have h_step_hyp_23100 : 3 * (n : ℝ) * Real.log sc.Y ≤ 3 * x ^ K := by
    have := h_le_hyp_8786.log_le_fld_74
    rw [hsn] at this
    linarith only [this]
  have h_eq_hyp_1380 : (r : ℝ) * Real.log 5 + cS * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    have h1 : (r : ℝ) * Real.log 5 ≤ n * Real.log sc.Y :=
      mul_le_mul hrn (h_mem_hyp_1610.trans hTY) h_log_le_hyp_138 (Nat.cast_nonneg _)
    have h2 : (cS : ℝ) * Real.log sc.T ≤ n * Real.log sc.Y := mul_le_mul h_le_hyp_8268 hTY h_ne_zero_hyp_1346 (Nat.cast_nonneg _)
    linarith only [h1, h2, h_le_hyp_15186]
  have hs1 : ((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T ≤ 3 * n * Real.log sc.Y := by
    rw [hsn]
    have h1 := mul_le_mul_of_nonneg_left hTY h_step_hyp_44846
    have h2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) + cS ≤ 2 * n by linarith only [h_le_hyp_4664, h_le_hyp_12686]) h_mem_hyp_2608.le
    linarith only [h1, h2]
  have hrs : r ≤ sc.n := by rw [hsn]; exact hr
  obtain ⟨S', -⟩ := hG (x ^ K) hΘ w sc h η r (Fin N × Fin M') (fun α => g α.1)
    (fun s => e₀ + (G' + 1) * s) (convexMeasureDef_286 e₀ artinGaloisDef_162) G' (max sumDef_212 0) (n : ℝ) (sc.T ^ (-(3 / 5 : ℝ)))
    (x ^ (-((K : ℝ) * c₂))) (3 * (n : ℝ) * Real.log sc.Y) (sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T) 0
    ((r : ℝ) * Real.log 5 + cS * Real.log sc.T) hrs (fun ℓ k hk => h_step_hyp_43736 ℓ.1 k hk) (fun ℓ k => hg ℓ.1 k) combinatoricsGraphDef_634
    (by simp [convexMeasureDef_286]) polynomial_rings_prop_lem_1164
    (by
      intro s _
      show e₀ + (G' + 1) * s + G' + 1 ≤ e₀ + (G' + 1) * (s + 1)
      exact le_of_eq (by ring))
    matrix_linear_prop_lem_1058 matrix_linear_eq_lem_12148 (hnx.trans h_le_hyp_1240) (le_max_right _ _) (by linarith only [h_le_hyp_14786, h_le_hyp_7058]) h_eq_hyp_2200 (Real.rpow_pos_of_pos val_fld_2864 _).le h_le_hyp_1830 h_step_hyp_22272 h_step_hyp_21560
    h_step_hyp_1872 h_step_hyp_23100 (by linarith only []) le_rfl hU
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) h_log_le_hyp_138) (mul_nonneg h_step_hyp_44846 h_ne_zero_hyp_1346)) h_eq_hyp_1380
    (hSup r hrs _ _ hs1 hUT) h_le_hyp_8786
    (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      linarith only [hcard])
    S₁
  refine ⟨artinGaloisDef_162, max sumDef_212 0 + 1 / x ^ K, (x ^ K) ^ 3, 2 * sc.T ^ (-(3 / 5 : ℝ)) + sc.T⁻¹, (x ^ K) ^ (-(1 : ℝ)),
    h_le_hyp_650, h_le_hyp_4128, add_nonneg (le_max_right _ _) (div_nonneg zero_le_one h_step_hyp_7176.le), by linarith only [hinv], by linarith only [hinv, h_le_hyp_14786],
    pow_nonneg h_step_hyp_7176.le 3, ?_, add_nonneg (mul_nonneg zero_le_two (Real.rpow_pos_of_pos val_fld_2864 _).le)
      (inv_nonneg.mpr val_fld_2864.le), h_step_hyp_43854, Real.rpow_nonneg h_step_hyp_7176.le _, ?_, ⟨S'⟩⟩
  · rw [← pow_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [h_eq_zero_hyp_52])
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hAK])

end ArtinDedekindLSeries.ConvexMeasureNs1532
