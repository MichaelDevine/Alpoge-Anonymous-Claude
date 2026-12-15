module
public import Proofs.ConvexMeasure.ConvexMeasureNs1532LogLe
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureLePart2
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesCoreArithmetic2724

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs1532
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

namespace WittSubspaceNs1160

theorem convex_measure_prop_lem_1304 {c c' ce : ℕ} {B x h : ℝ} {s : CoreArithmeticNs3364} (hs : CoreArithmeticNs1066 c B x s h) (hx : 1 ≤ x) (hcc : c' ≤ c)
    (hh : 1 ≤ h) (h0 : 0 < (s.T ^ ce)⁻¹) (h1 : (s.T ^ ce)⁻¹ ≤ 1 / s.T)
    (h2 : s.τ ≤ ((s.T ^ ce)⁻¹ / s.T) ^ 4) (h3 : (s.G / (s.T ^ ce)⁻¹) ^ 20 ≤ s.ω.Λ)
    (h_step_hyp_60502 : s.T * h⁻¹ ≤ s.τ) :
    LogStruct46 ce c' B x (s.coreArithmeticDef_412 (s.T ^ ce)⁻¹ h0 h1 h2 h3) h := by
  have val_fld_5822 : (1 : ℝ) ≤ s.T := by linarith [s.artin_galois_le_lem_1846]
  have val_fld_2938 : (1 : ℝ) ≤ s.G := by linarith [s.artin_galois_le_lem_1846, s.polynomial_rings_le_lem_1844]
  have h_mem_hyp_2814 : (1 : ℝ) ≤ h * s.T := one_le_mul_of_one_le_of_one_le hh val_fld_5822
  have h_mem_hyp_1064 : s.T ^ c' ≤ s.T ^ c := pow_le_pow_right₀ val_fld_5822 hcc
  have h_lt_hyp_1728 : 0 < s.T ^ c' := by positivity
  exact
    { artin_galois_le_lem_1846 := (pow_le_pow_right₀ hx hcc).trans hs.artin_galois_le_lem_1846
      inj_le_lem_42 := hs.inj_le_lem_42
      prop_fld_1580 := hs.prop_fld_1580
      prop_fld_1688 := h_mem_hyp_1064.trans hs.prop_fld_1688
      convex_measure_le_lem_1784 := (pow_le_pow_right₀ h_mem_hyp_2814 hcc).trans hs.convex_measure_le_lem_1784
      prop_fld_1558 := (pow_le_pow_right₀ h_mem_hyp_2814 hcc).trans hs.prop_fld_1558
      prop_fld_1294 := hs.prop_fld_1294
      thin := fun P hP => by
        obtain ⟨ha, hb⟩ := hs.thin P hP
        refine ⟨ha, hb.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
        have hinv := inv_anti₀ h_lt_hyp_1728 h_mem_hyp_1064
        show (1 : ℝ) + (s.T ^ c)⁻¹ ≤ 1 + (s.T ^ c')⁻¹
        linarith
      artin_galois_le_lem_1012 := hs.artin_galois_le_lem_1012
      log_le_fld_68 := hs.log_le_fld_68
      prop_fld_2206 := (pow_le_pow_right₀ h_mem_hyp_2814 hcc).trans hs.prop_fld_2206
      prop_fld_1084 := (pow_le_pow_right₀ val_fld_2938 hcc).trans hs.prop_fld_1084
      polynomial_rings_iff_lem_178 := rfl
      prop_fld_2040 := h_step_hyp_60502 }

end WittSubspaceNs1160

theorem convex_measure_prop_lem_156 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_53090 : ℕ, ∀ ce : ℕ, h_step_hyp_53090 ≤ ce → ∃ cS c₁ : ℕ,
    ∀ (cont_deriv_norm_eq_lem_4 IsSumEqPred54 K : ℕ), IsSumEqPred54 ≤ ce → ∀ (ϑ h₀ a AlgClosureLoc2 : ℝ), 0 < ϑ → (K * IsSumEqPred54 + 1 : ℝ) ≤ h₀ →
    ∀ IsZmodLePred10 : ℕ, c₁ * (ce + cont_deriv_norm_eq_lem_4 + IsSumEqPred54 + cS + K + ⌈a⌉₊ + ⌈AlgClosureLoc2⌉₊ + ⌈h₀⌉₊ + 1) ≤ IsZmodLePred10 →
    ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∀ (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h : ℝ), ConvexMeasureNs30 IsZmodLePred10 B x sc h → ∀ k₀ : ℤ, 0 ≤ k₀ → |(k₀ : ℝ) * η| ≤ 1 →
    ∃ sc' : CoreArithmeticNs3364, sc'.n = n ∧ sc'.T = sc.T ∧ sc'.Y = sc.Y ∧ sc'.e = (sc.T ^ ce)⁻¹ ∧ ConvexMeasureNs1482.IsTendstoEqPred20 sc' ∧
      (∀ c : ℕ, c ≤ cont_deriv_norm_eq_lem_4 → LogStruct46 ce c B x sc' (h * Real.exp (-(k₀ * η)))) ∧
      x ^ IsZmodLePred10 ≤ sc.T ∧ 0 < Real.log sc.Y ∧ Real.log sc.T ≤ Real.log sc.Y ∧ Real.log sc.Y ≤ B * Real.log x ∧
      (∀ c : ℕ, c ≤ IsSumEqPred54 → ∀ Θ : ℝ, (n : ℝ) ^ 4 ≤ Θ → Θ ≤ x ^ K → ∀ M : ℕ, (M : ℝ) ≤ x ^ AlgClosureLoc2 →
        ConvexMeasureNs1330 c Θ sc' (h * Real.exp (-(k₀ * η))) η M) ∧
      IsLogLePred54 w sc' (h * Real.exp (-(k₀ * η))) η cS ∧
      ∀ (q : ℕ) [NeZero q] (p : ℕ → ℝ → ℝ≥0), ConvexMeasureNs1910 n p → ∀ J : w.ConvexMeasureNs1206 sc q p,
        ∃ J' : w.ConvexMeasureNs1206 sc' q p, J'.Y = J.Y := by
  obtain ⟨h_step_hyp_40480, hS⟩ := log_exp_le_lem_186 hH
  refine ⟨max h_step_hyp_40480 20, fun ce hce => ?_⟩
  have h_le_hyp_10412 : h_step_hyp_40480 ≤ ce := le_trans (le_max_left _ _) hce
  have h_le_hyp_3372 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  obtain ⟨cS, h_mem_hyp_1054⟩ := hS ce h_le_hyp_10412
  refine ⟨cS, 2000, fun cont_deriv_norm_eq_lem_4 IsSumEqPred54 K h_step_hyp_39136 ϑ h₀ a AlgClosureLoc2 val_fld_2606 hh₀ IsZmodLePred10 h_eq_hyp_6320 B => ?_⟩
  obtain ⟨h_step_hyp_49074, h_step_hyp_13212⟩ : ∃ t : ℝ, t = min ϑ (1 / 20) := ⟨_, rfl⟩
  have h_lt_hyp_2234 : 0 < h_step_hyp_49074 := by rw [h_step_hyp_13212]; exact lt_min val_fld_2606 (by norm_num)
  have h_le_hyp_14908 : h_step_hyp_49074 ≤ ϑ := by rw [h_step_hyp_13212]; exact min_le_left _ _
  have h_le_hyp_6756 : h_step_hyp_49074 ≤ 1 / 20 := by rw [h_step_hyp_13212]; exact min_le_right _ _
  have ev : ∀ᶠ x : ℝ in Filter.atTop, (10 : ℝ) ^ 5000 ≤ x ∧ (|B| + 1) * Real.log x ≤ x ^ h_step_hyp_49074 := by
    refine (Filter.eventually_ge_atTop _).and ?_
    have hB : 0 < |B| + 1 := by positivity
    have ho := (isLittleO_log_rpow_atTop h_lt_hyp_2234).def (c := 1 / (|B| + 1)) (by positivity)
    filter_upwards [ho, Filter.eventually_ge_atTop 1] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1),
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hx
    calc (|B| + 1) * Real.log x ≤ (|B| + 1) * (1 / (|B| + 1) * x ^ h_step_hyp_49074) := by gcongr
      _ = x ^ h_step_hyp_49074 := by field_simp
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 ev
  refine ⟨x₀, fun x hx η h_le_hyp_6070 h_step_hyp_33804 n hn1 hn2 w sc h hs k₀ hk₀ h_step_hyp_20524 => ?_⟩
  obtain ⟨h_step_hyp_28552, h_step_hyp_50330⟩ := hx₀ x hx
  have h_step_hyp_37320 : ∀ _u : Unit, (10 : ℝ) ^ 5000 ≤ x := fun _ => h_step_hyp_28552
  have h_le_hyp_28 : 50 ≤ x := le_trans (le_trans (by norm_num : (50 : ℝ) ≤ 10 ^ 2)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_step_hyp_28552
  clear h_step_hyp_28552
  have hx1 : 1 ≤ x := le_trans (by norm_num) h_le_hyp_28
  have hxpos : 0 < x := lt_of_lt_of_le one_pos hx1
  obtain ⟨c0, rfl⟩ : ∃ c0, IsZmodLePred10 = c0 + 1 := ⟨IsZmodLePred10 - 1, by omega⟩
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have h_step_hyp_16180 : x ^ (c0 + 1) ≤ sc.T := hs.artin_galois_le_lem_1846
  have h_step_hyp_48890 : ∀ j : ℕ, j ≤ c0 + 1 → x ^ j ≤ sc.T := fun j hj => (pow_le_pow_right₀ hx1 hj).trans h_step_hyp_16180
  have h_le_hyp_13832 : x ≤ sc.T := by simpa using h_step_hyp_48890 1 (by omega)
  have hxr : ∀ r : ℝ, r ≤ ((c0 + 1 : ℕ) : ℝ) / 1000 → x ^ r ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro r hr
    have h1 : (x ^ (c0 + 1)) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h_step_hyp_16180 (by norm_num)
    have h2 : (x ^ (c0 + 1)) ^ (1 / 1000 : ℝ) = x ^ (((c0 + 1 : ℕ) : ℝ) / 1000) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; ring_nf
    have h3 : x ^ r ≤ x ^ (((c0 + 1 : ℕ) : ℝ) / 1000) := Real.rpow_le_rpow_of_exponent_le hx1 hr
    linarith
  have hh : sc.T ^ (c0 + 1) ≤ h := hs.prop_fld_1688
  have h_mem_hyp_2814 : sc.T ≤ h := le_trans (le_self_pow₀ val_fld_5822 (by omega)) hh
  have h_step_hyp_26740 : 1 ≤ h := le_trans val_fld_5822 h_mem_hyp_2814
  have h_lt_hyp_1032 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) h_le_hyp_6070
  have h_le_hyp_8918 : 0 ≤ (k₀ : ℝ) * η := mul_nonneg (by exact_mod_cast hk₀) h_lt_hyp_1032.le
  have h_le_hyp_1018 : (k₀ : ℝ) * η ≤ 1 := (le_abs_self _).trans h_step_hyp_20524
  have h_exp_le_hyp_80 : Real.exp (-(k₀ * η)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h_exp_le_hyp_14 : 1 / 3 ≤ Real.exp (-(k₀ * η)) := by
    have h1 : Real.exp (-1) ≤ Real.exp (-(k₀ * η)) := Real.exp_le_exp.2 (by linarith)
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : 1 / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) he1.le
    linarith
  have h_exp_le_hyp_148 : h / 3 ≤ h * Real.exp (-(k₀ * η)) := by
    have := mul_le_mul_of_nonneg_left h_exp_le_hyp_14 (le_trans zero_le_one h_step_hyp_26740)
    linarith
  have h_exp_hyp_106 : h * Real.exp (-(k₀ * η)) ≤ h := by
    have := mul_le_mul_of_nonneg_left h_exp_le_hyp_80 (le_trans zero_le_one h_step_hyp_26740)
    linarith
  have h_exp_le_hyp_88 : 1 ≤ h * Real.exp (-(k₀ * η)) := by linarith
  have core_arithmetic_le_lem_1142 : 1 ≤ n := by
    have h0 : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos _) hn1
    exact Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at h0)
  have h_le_hyp_3954 : (1 : ℝ) ≤ n := by exact_mod_cast core_arithmetic_le_lem_1142
  have hnx : (n : ℝ) < x := lt_of_le_of_lt hn2 (by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by linarith : (1 : ℝ) < x) (by norm_num : (0.95 : ℝ) < 1))
  have hnlt : n < sc.n := by
    rw [hs.n_eq]
    have : (n : ℝ) < ⌈x⌉₊ := lt_of_lt_of_le hnx (Nat.le_ceil x)
    exact_mod_cast this
  have hnle : n ≤ sc.n := hnlt.le
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra coeff_ne_zero_of_val_lem
    rw [Finset.not_nonempty_iff_eq_empty] at coeff_ne_zero_of_val_lem
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [coeff_ne_zero_of_val_lem, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h_step_hyp_8564 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.prop_fld_2172 P hP
  have h_le_hyp_84 := (sc.computable_exists_lem_38 P hP).1
  have h_step_hyp_49020 := (sc.computable_exists_lem_38 P hP).2
  have h_step_hyp_11512 : (7 : ℝ) ≤ sc.Y := by linarith
  have h_le_hyp_5510 : sc.T ≤ sc.lo := by
    have h1 : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) h_step_hyp_26740
    have h2 : h * sc.T ≤ (h * sc.T) ^ (c0 + 1) :=
      le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822) (by omega)
    linarith [hs.convex_measure_le_lem_1784]
  have h_log_le_hyp_808 : 0 < Real.log sc.Y := Real.log_pos (by linarith)
  have h_log_le_hyp_1172 : Real.log sc.T ≤ Real.log sc.Y := Real.log_le_log h_lt_hyp_1728 (by linarith)
  have h_log_hyp_534 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have h_log_le_hyp_1038 : Real.log sc.Y ≤ x ^ h_step_hyp_49074 := by
    have : B * Real.log x ≤ (|B| + 1) * Real.log x :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self B]) h_log_hyp_534
    linarith [hs.log_le_fld_68]
  have h_le_hyp_202 : x ^ h_step_hyp_49074 ≤ n := le_trans (Real.rpow_le_rpow_of_exponent_le hx1 h_le_hyp_14908) hn1
  have h_log_le_hyp_62 : Real.log sc.Y ≤ n := le_trans h_log_le_hyp_1038 h_le_hyp_202
  have core_arithmetic_eq_lem_4152 : (n : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (n : ℝ) * Real.log sc.Y ≤ x ^ (0.95 : ℝ) * x ^ h_step_hyp_49074 :=
      mul_le_mul hn2 h_log_le_hyp_1038 h_log_le_hyp_808.le (by positivity)
    have h2 : x ^ (0.95 : ℝ) * x ^ h_step_hyp_49074 ≤ x ^ (1 : ℝ) := by
      rw [← Real.rpow_add hxpos]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num at h_le_hyp_6756 ⊢; linarith)
    have h_le_hyp_2590 : (2000 : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2000 ≤ c0 + 1)
    have h3 := hxr 1 (by linarith)
    rw [Real.rpow_one] at h2 h3
    linarith
  have hD := hs.log_card_sum_le_lem hx1 h_exp_le_hyp_148 h_exp_hyp_106 n core_arithmetic_le_lem_1142 hnle
  have h0 : 0 < ((sc.artinGaloisDef_744 n core_arithmetic_le_lem_1142 hnle).IsExpLePred26.T ^ ce)⁻¹ := inv_pos.2 (pow_pos h_lt_hyp_1728 _)
  have h1 : ((sc.artinGaloisDef_744 n core_arithmetic_le_lem_1142 hnle).IsExpLePred26.T ^ ce)⁻¹ ≤ 1 / (sc.artinGaloisDef_744 n core_arithmetic_le_lem_1142 hnle).IsExpLePred26.T := by
    show (sc.T ^ ce)⁻¹ ≤ 1 / sc.T
    rw [one_div]; exact inv_anti₀ h_lt_hyp_1728 (le_self_pow₀ val_fld_5822 (by omega))
  have hee : sc.e ≤ (sc.T ^ ce)⁻¹ :=
    hs.tot_deg_le_lem_36.trans (inv_anti₀ (pow_pos h_lt_hyp_1728 _) (pow_le_pow_right₀ val_fld_5822 (by omega)))
  have h2 : (sc.artinGaloisDef_744 n core_arithmetic_le_lem_1142 hnle).IsExpLePred26.τ ≤
      (((sc.artinGaloisDef_744 n core_arithmetic_le_lem_1142 hnle).IsExpLePred26.T ^ ce)⁻¹ / (sc.artinGaloisDef_744 n core_arithmetic_le_lem_1142 hnle).IsExpLePred26.T) ^ 4 := by
    show sc.τ / 2 / 2 ≤ ((sc.T ^ ce)⁻¹ / sc.T) ^ 4
    have hτ := sc.prop_fld_2020
    have h_le_hyp_8702 := sc.core_arithmetic_lt_lem_244
    have h4 : (sc.e / sc.T) ^ 4 ≤ ((sc.T ^ ce)⁻¹ / sc.T) ^ 4 :=
      pow_le_pow_left₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le h_lt_hyp_1728.le) (div_le_div_of_nonneg_right hee h_lt_hyp_1728.le) 4
    linarith
  have h3 : ((sc.artinGaloisDef_744 n core_arithmetic_le_lem_1142 hnle).IsExpLePred26.G / ((sc.artinGaloisDef_744 n core_arithmetic_le_lem_1142 hnle).IsExpLePred26.T ^ ce)⁻¹) ^ 20 ≤
      (sc.artinGaloisDef_744 n core_arithmetic_le_lem_1142 hnle).IsExpLePred26.ω.Λ := by
    show (sc.G / (sc.T ^ ce)⁻¹) ^ 20 ≤ sc.ω.Λ
    have h_step_hyp_14776 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
    have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith
    calc (sc.G / (sc.T ^ ce)⁻¹) ^ 20 = (sc.G * sc.T ^ ce) ^ 20 := by rw [div_inv_eq_mul]
      _ ≤ (sc.G * sc.G ^ ce) ^ 20 := by gcongr
      _ = sc.G ^ (20 * (ce + 1)) := by ring
      _ ≤ sc.G ^ (c0 + 1) := pow_le_pow_right₀ val_fld_2938 (by omega)
      _ ≤ sc.ω.Λ := hs.prop_fld_1084
  have hE : ∀ c : ℕ, c ≤ c0 → LogStruct46 ce c B x ((sc.artinGaloisDef_744 n core_arithmetic_le_lem_1142 hnle).IsExpLePred26.coreArithmeticDef_412 _ h0 h1 h2 h3)
      (h * Real.exp (-(k₀ * η))) := fun c hc => WittSubspaceNs1160.convex_measure_prop_lem_1304 hD hx1 hc h_exp_le_hyp_88 h0 h1 h2 h3 (hs.core_arithmetic_le_lem_4920 h_exp_le_hyp_148)
  have h_step_hyp_17974 : ConvexMeasureNs1482.IsTendstoEqPred20 ((sc.artinGaloisDef_744 n core_arithmetic_le_lem_1142 hnle).IsExpLePred26.coreArithmeticDef_412 _ h0 h1 h2 h3) := by
    refine ⟨by exact le_trans (h_step_hyp_37320 ()) h_le_hyp_13832, core_arithmetic_eq_lem_4152, ?_⟩
    show (sc.T ^ ce)⁻¹ ≤ sc.T ^ (-20 : ℝ)
    rw [Real.rpow_neg h_lt_hyp_1728.le]; norm_cast
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 h_le_hyp_3372)
  refine ⟨(sc.artinGaloisDef_744 n core_arithmetic_le_lem_1142 hnle).IsExpLePred26.coreArithmeticDef_412 _ h0 h1 h2 h3, rfl, rfl, rfl, rfl, h_step_hyp_17974,
    fun c hc => hE c (by omega), h_step_hyp_16180, h_log_le_hyp_808, h_log_le_hyp_1172, hs.log_le_fld_68, ?_, ?_, ?_⟩
  · intro c hc Θ h_le_hyp_10286 h_le_hyp_2356 M hM
    have h_closed_hyp_24 := hE c (by omega)
    have h_le_hyp_3946 : (n : ℝ) ≤ Θ := le_trans (le_self_pow₀ h_le_hyp_3954 (by norm_num) : (n : ℝ) ≤ (n : ℝ) ^ 4) h_le_hyp_10286
    have h_eq_hyp_4984 : 0 < Θ := by linarith
    have h_le_hyp_5926 : ((K * IsSumEqPred54 : ℕ) : ℝ) + 1 ≤ h₀ := by push_cast; linarith
    have h_le_hyp_7392 : K * IsSumEqPred54 ≤ ⌈h₀⌉₊ := by
      have : ((K * IsSumEqPred54 : ℕ) : ℝ) ≤ ⌈h₀⌉₊ := by linarith [Nat.le_ceil h₀]
      exact_mod_cast this
    have hKc : K * c ≤ K * IsSumEqPred54 := Nat.mul_le_mul_left K hc
    have h_le_hyp_11258 : K * c ≤ c0 + 1 := by omega
    have h_le_hyp_15226 : ((K * c : ℕ) : ℝ) ≤ h₀ := by
      have : ((K * c : ℕ) : ℝ) ≤ ((K * IsSumEqPred54 : ℕ) : ℝ) := by exact_mod_cast hKc
      linarith
    refine
      { polynomial_rings_exists_lem_300 := h_step_hyp_17974
        tot_deg_le_lem_36 := ?_
        prop_fld_1580 := h_closed_hyp_24.prop_fld_1580
        convex_measure_le_lem_1784 := h_closed_hyp_24.convex_measure_le_lem_1784
        prop_fld_1558 := h_closed_hyp_24.prop_fld_1558
        prop_fld_1294 := h_closed_hyp_24.prop_fld_1294
        thin := h_closed_hyp_24.thin
        artin_galois_le_lem_1012 := h_closed_hyp_24.artin_galois_le_lem_1012
        prop_fld_2206 := h_closed_hyp_24.prop_fld_2206
        prop_fld_1010 := ?_
        polynomial_rings_le_lem_1844 := h_closed_hyp_24.prop_fld_1688
        prop_fld_500 := ?_
        val_fld_6058 := h_lt_hyp_1032
        prop_fld_1322 := ?_
        log_le_lem_1572 := ?_
        log_le_fld_64 := ?_
        log_le_fld_74 := ?_
        prop_fld_2004 := ?_
        prop_fld_1654 := h_closed_hyp_24.prop_fld_1084 }
    · show (sc.T ^ ce)⁻¹ ≤ (sc.T ^ c)⁻¹
      exact inv_anti₀ (pow_pos h_lt_hyp_1728 _) (pow_le_pow_right₀ val_fld_5822 (by omega))
    · show Θ ^ c ≤ sc.T
      calc Θ ^ c ≤ (x ^ K) ^ c := pow_le_pow_left₀ h_eq_hyp_4984.le h_le_hyp_2356 c
        _ = x ^ (K * c) := by rw [← pow_mul]
        _ ≤ sc.T := h_step_hyp_48890 _ h_le_hyp_11258
    · show (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)
      refine le_trans hM (hxr AlgClosureLoc2 ?_)
      have h1 : AlgClosureLoc2 ≤ ⌈AlgClosureLoc2⌉₊ := Nat.le_ceil AlgClosureLoc2
      have h2 : ((1000 * ⌈AlgClosureLoc2⌉₊ : ℕ) : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1000 * ⌈AlgClosureLoc2⌉₊ ≤ c0 + 1)
      push_cast at h2 ⊢
      linarith
    · show η ≤ Θ ^ (-(c : ℝ))
      calc η ≤ x ^ (-h₀) := h_step_hyp_33804
        _ ≤ x ^ (-((K * c : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = (x ^ K) ^ (-(c : ℝ)) := by
          rw [← Real.rpow_natCast x K, ← Real.rpow_mul hxpos.le]; push_cast; ring_nf
        _ ≤ Θ ^ (-(c : ℝ)) := Real.rpow_le_rpow_of_nonpos h_eq_hyp_4984 h_le_hyp_2356 (by simp)
    · show Real.log sc.T ≤ Θ
      linarith
    · show Real.log sc.Y ≤ Θ
      linarith
    · show (n : ℝ) * Real.log sc.Y ≤ Θ
      have h1 := mul_le_mul_of_nonneg_left h_log_le_hyp_62 (by positivity : (0 : ℝ) ≤ n)
      have h2 : (n : ℝ) * n ≤ (n : ℝ) ^ 4 := by
        calc (n : ℝ) * n = (n : ℝ) ^ 2 := by ring
          _ ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ h_le_hyp_3954 (by norm_num)
      linarith
    · show sc.T ^ (-(1 / 2 : ℝ)) ≤ η
      have ha : a ≤ ⌈a⌉₊ := Nat.le_ceil a
      have matrix_linear_eq_lem_2406 : ((2 * ⌈a⌉₊ : ℕ) : ℝ) ≤ ((c0 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * ⌈a⌉₊ ≤ c0 + 1)
      push_cast at matrix_linear_eq_lem_2406
      calc sc.T ^ (-(1 / 2 : ℝ)) ≤ (x ^ (c0 + 1)) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h_step_hyp_16180 (by norm_num)
        _ = x ^ (-(((c0 + 1 : ℕ) : ℝ) / 2)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; ring_nf
        _ ≤ x ^ (-a) := Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
        _ ≤ η := h_le_hyp_6070
  · intro m hm lo U hlo hU
    have h_eq_hyp_2268 := hE cS (by omega)
    have h_le_hyp_14662 : 1 ≤ h₀ := by
      have : (0 : ℝ) ≤ (K : ℝ) * IsSumEqPred54 := by positivity
      linarith
    have h_le_hyp_1548 : η ≤ 1 / 50 := by
      calc η ≤ x ^ (-h₀) := h_step_hyp_33804
        _ ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
        _ = x⁻¹ := Real.rpow_neg_one x
        _ ≤ 1 / 50 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_le_hyp_28
    have h_le_hyp_4022 : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
    have val_fld_5668 : Real.log 1.8 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8); linarith
    have hw0 : (0 : ℤ) ≤ logDef_38 η := Int.ceil_nonneg (div_nonneg h_le_hyp_4022.le h_lt_hyp_1032.le)
    have h_exp_lt_hyp_8 : (logDef_38 η : ℝ) < Real.log 1.8 / η + 1 := Int.ceil_lt_add_one _
    have h_eq_hyp_6672 : (logDef_38 η : ℝ) * η ≤ Real.log 1.8 + η := by
      have := mul_le_mul_of_nonneg_right h_exp_lt_hyp_8.le h_lt_hyp_1032.le
      rw [add_mul, div_mul_cancel₀ _ h_lt_hyp_1032.ne', one_mul] at this
      exact this
    have h_le_hyp_2162 : Real.exp ((logDef_38 η : ℝ) * η) ≤ 4 := by
      have h2 : η ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      calc Real.exp ((logDef_38 η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log 2) := Real.exp_le_exp.2 (by linarith)
        _ = 1.8 * 2 := by rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
        _ ≤ 4 := by norm_num
    have h_le_hyp_9610 : η⁻¹ ≤ x ^ a := by
      have := inv_anti₀ (Real.rpow_pos_of_pos hxpos _) h_le_hyp_6070
      rwa [Real.rpow_neg hxpos.le, inv_inv] at this
    have h_mem_hyp_3222 : (logDef_38 η : ℝ) ≤ sc.T := by
      have h1 : x ^ a ≤ x ^ ⌈a⌉₊ := by
        rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx1 (Nat.le_ceil a)
      have h2 : x ^ ⌈a⌉₊ + 1 ≤ x ^ (⌈a⌉₊ + 1) := by
        have hp := one_le_pow₀ (M₀ := ℝ) hx1 (n := ⌈a⌉₊)
        have hp2 : x ^ ⌈a⌉₊ * 2 ≤ x ^ ⌈a⌉₊ * x :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        rw [pow_succ]; linarith
      have h3 := h_step_hyp_48890 (⌈a⌉₊ + 1) (by omega)
      have h4 : Real.log 1.8 / η ≤ η⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.2 h_lt_hyp_1032.le) val_fld_5668
      linarith
    refine h_mem_hyp_1054 cS le_rfl B x w _ _ η m 0 (logDef_38 η) lo U h_eq_hyp_2268 h_step_hyp_17974 h_lt_hyp_1032 h_le_hyp_1548 hw0 ?_ ?_ ?_ ?_ ?_ hm hlo hU
    · simpa using h_le_hyp_2162
    · simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; exact val_fld_5822
    · simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact hD.prop_fld_1580
    · show Real.exp ((logDef_38 η : ℝ) * η) ≤ sc.T
      linarith
    · push_cast; simp only [sub_zero]; exact h_mem_hyp_3222
  · intro q _ p hp J
    obtain ⟨ConvexMeasureNs1344, hJ1⟩ := J.core_arithmetic_eq_lem_21372 w n core_arithmetic_le_lem_1142 hnlt hp (by linarith)
    obtain ⟨CoreArithmeticNs820, hJ2⟩ := CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w ConvexMeasureNs1344 (sc' := (sc.artinGaloisDef_744 n core_arithmetic_le_lem_1142 hnle).IsExpLePred26.coreArithmeticDef_412 _ h0 h1 h2 h3)
      rfl rfl rfl rfl le_rfl hee le_rfl le_rfl ConvexMeasureNs1344.hat
    exact ⟨CoreArithmeticNs820, hJ2.trans hJ1⟩

end ArtinDedekindLSeries.ConvexMeasureNs1532
