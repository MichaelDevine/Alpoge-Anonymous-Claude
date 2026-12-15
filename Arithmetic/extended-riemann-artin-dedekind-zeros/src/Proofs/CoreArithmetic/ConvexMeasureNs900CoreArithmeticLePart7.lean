module
public import Proofs.CoreArithmetic.ConvexMeasureNs900CoreArithmetic1774

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900

namespace CoreArithmeticNs3846

theorem core_arithmetic_le_lem_3398 {x : ℝ} (hx : 0 ≤ x) (u : ℝ) (k : ℕ) : (x ^ u) ^ k = x ^ (u * k) := by
  rw [Real.rpow_mul hx, Real.rpow_natCast]

theorem mono {x : ℝ} (hx : 1 ≤ x) {p q : ℝ} (h : p ≤ q) : x ^ p ≤ x ^ q :=
  Real.rpow_le_rpow_of_exponent_le hx h

theorem tensor_liouville_le_lem_8 {x A B p q : ℝ} (hx : 1 ≤ x) (h_ne_zero_hyp_1368 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : A ≤ x ^ p)
    (hB : B ≤ x ^ q) : A * B ≤ x ^ (p + q) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_add hx0]
  exact mul_le_mul hA hB hB0 (le_trans h_ne_zero_hyp_1368 hA)

theorem matrix_det_eq_zero_lem_2 {x c p : ℝ} (hx : 1 ≤ x) (hc : c ≤ x) : c * x ^ p ≤ x ^ (p + 1) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_add hx0, Real.rpow_one]
  have := Real.rpow_nonneg hx0.le p
  nlinarith

theorem core_arithmetic_le_lem_2010 {y : ℝ} (hy : 1 ≤ y) : ((⌈y⌉₊ : ℕ) : ℝ) ≤ 2 * y := by
  have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ y by linarith)
  linarith

theorem core_arithmetic_le_lem_24 {y : ℝ} (hy : 0 < y) : 1 ≤ ⌈y⌉₊ :=
  Nat.succ_le_of_lt (Nat.ceil_pos.mpr hy)

theorem log_exists_lem_32 {x p : ℝ} (hx : 2 ≤ x) (hp : 0 ≤ p) : ((⌈x ^ p⌉₊ : ℕ) : ℝ) ≤ x ^ (p + 1) :=
  le_trans (core_arithmetic_le_lem_2010 (Real.one_le_rpow (by linarith) hp)) (matrix_det_eq_zero_lem_2 (by linarith) hx)

end CoreArithmeticNs3846

open CoreArithmeticNs3846

theorem log_le_lem_1054 : ∀ K ϑ : ℝ, 0 < ϑ → ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    K * Real.log x ^ 6 ≤ x ^ ϑ ∧ K ≤ Real.log x ∧ K * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x := by
  intro K ϑ val_fld_2606
  have core_arithmetic_eq_lem_23628 := isLittleO_log_rpow_rpow_atTop ((6 : ℕ) : ℝ) val_fld_2606
  have h3 := isLittleO_log_rpow_rpow_atTop ((3 : ℕ) : ℝ) (show (0 : ℝ) < 0.05 by norm_num)
  simp only [Real.rpow_natCast] at core_arithmetic_eq_lem_23628 h3
  have hc : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  have core_arithmetic_eq_lem_18972 := core_arithmetic_eq_lem_23628.bound hc
  have matrix_linear_eq_lem_9940 := h3.bound hc
  have eL := Real.tendsto_log_atTop.eventually_ge_atTop K
  have e1 := Filter.eventually_ge_atTop (1 : ℝ)
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.mp (((core_arithmetic_eq_lem_18972.and matrix_linear_eq_lem_9940).and eL).and e1)
  refine ⟨x₁, fun x hx => ?_⟩
  obtain ⟨⟨⟨val_fld_2500, polynomial_rings_eq_lem_3516⟩, bL⟩, mvpoly_poly_eq_lem_1986⟩ := hx₁ x hx
  have hx0 : 0 < x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg mvpoly_poly_eq_lem_1986
  have hK : |K| / (|K| + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl 6),
    abs_of_nonneg (Real.rpow_nonneg hx0.le ϑ)] at val_fld_2500
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl 3),
    abs_of_nonneg (Real.rpow_nonneg hx0.le (0.05 : ℝ))] at polynomial_rings_eq_lem_3516
  have key : ∀ (v w : ℝ), 0 ≤ v → 0 ≤ w → v ≤ 1 / (|K| + 1) * w → K * v ≤ w := by
    intro v w core_arithmetic_eq_lem_15176 hw hvw
    calc K * v ≤ |K| * v := mul_le_mul_of_nonneg_right (le_abs_self K) core_arithmetic_eq_lem_15176
      _ ≤ |K| * (1 / (|K| + 1) * w) := mul_le_mul_of_nonneg_left hvw (abs_nonneg K)
      _ = |K| / (|K| + 1) * w := by ring
      _ ≤ 1 * w := mul_le_mul_of_nonneg_right hK hw
      _ = w := one_mul w
  refine ⟨key _ _ (pow_nonneg hl 6) (Real.rpow_nonneg hx0.le ϑ) val_fld_2500, bL, ?_⟩
  have h5 := key _ _ (pow_nonneg hl 3) (Real.rpow_nonneg hx0.le _) polynomial_rings_eq_lem_3516
  calc K * x ^ (0.95 : ℝ) * Real.log x ^ 3 = x ^ (0.95 : ℝ) * (K * Real.log x ^ 3) := by ring
    _ ≤ x ^ (0.95 : ℝ) * x ^ (0.05 : ℝ) := mul_le_mul_of_nonneg_left h5 (Real.rpow_nonneg hx0.le _)
    _ = x := by rw [← Real.rpow_add hx0]; norm_num

theorem core_arithmetic_le_lem_656 {x T s k : ℝ} {mvpolyPolyDef_574 : ℕ} (hT : x ^ mvpolyPolyDef_574 ≤ T) (hx : 1 ≤ x) (hs : 0 < s) (hk : k ≤ mvpolyPolyDef_574 * s) :
    x ^ k ≤ T ^ s := by
  have hx0 : 0 ≤ x := by linarith
  calc x ^ k ≤ x ^ ((mvpolyPolyDef_574 : ℝ) * s) := Real.rpow_le_rpow_of_exponent_le hx hk
    _ = (x ^ mvpolyPolyDef_574) ^ s := by rw [Real.rpow_mul hx0, Real.rpow_natCast]
    _ ≤ T ^ s := Real.rpow_le_rpow (pow_nonneg hx0 _) hT hs.le

namespace CoreArithmeticNs3846

theorem polynomialRingsDef_1234 {C A₁ u k : ℝ} (val_fld_5610 : 1 ≤ C) (hA : 20 ≤ A₁) (h_ne_zero_hyp_1914 : 6 ≤ u) (det_ne_zero_fld : C + 2 * A₁ + 30 ≤ k) :
    1 ≤ u ∧ u ≤ u * k ∧ u * k ≤ u * k * k ∧ u * k * k ≤ u * k * k * (30 * k) ∧
    u * k * k * (30 * k) ≤ 200 * C * u * k ^ 3 + 2 * A₁ + 20 ∧
    u * 25 + 1 + (A₁ * 2 + 1) ≤ u * k ∧ u * k * k * C ≤ u * k * k * (30 * k) ∧
    u * k * k * (25 * C) + 1 ≤ u * k * k * (30 * k) ∧
    u * k * k * C + (u * k * k * (25 * C) + 1) ≤ u * k * k * (30 * k) * C ∧
    u * k * k * (30 * k) * C * 2 + 1 ≤ 200 * C * u * k ^ 3 + 2 * A₁ + 20 ∧
    u + 1 + (u * 25 + 1) + (A₁ * 2 + 1) + (u * k * k * (25 * C) + 1) + 1 ≤ u * k * k * (30 * k) ∧
    0 ≤ u * k * k ∧ 0 ≤ u * k * k * (25 * C) ∧ 0 ≤ u * k * k * (30 * k) * C * 2 := by
  have h_le_hyp_5422 : 71 ≤ k := by linarith
  have hu0 : 0 ≤ u := by linarith
  have core_arithmetic_exists_lem_758 : 0 ≤ k := by linarith
  have core_arithmetic_eq_lem_1694 : 71 * k ≤ k * k := mul_le_mul_of_nonneg_right h_le_hyp_5422 core_arithmetic_exists_lem_758
  have prop_fld_1940 : 71 * k ^ 2 ≤ k * k ^ 2 := mul_le_mul_of_nonneg_right h_le_hyp_5422 (sq_nonneg k)
  have h_le_hyp_7428 : 0 ≤ k ^ 3 := pow_nonneg core_arithmetic_exists_lem_758 3
  have h1 : u * (C + 2 * A₁ + 30) ≤ u * k := mul_le_mul_of_nonneg_left det_ne_zero_fld hu0
  have h2 : 6 * A₁ ≤ u * A₁ := mul_le_mul_of_nonneg_right h_ne_zero_hyp_1914 (by linarith)
  have h3 : 0 ≤ u * C := mul_nonneg hu0 (by linarith)
  have h_le_hyp_7606 : 0 ≤ u * k := mul_nonneg hu0 core_arithmetic_exists_lem_758
  have h4 : u * k * 1 ≤ u * k * k := mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_7606
  have hP : 0 ≤ u * k * k := mul_nonneg h_le_hyp_7606 core_arithmetic_exists_lem_758
  have h5 : u * k * k * 1 ≤ u * k * k * (30 * k) := mul_le_mul_of_nonneg_left (by linarith) hP
  have h12 : 0 ≤ u * k ^ 3 := mul_nonneg hu0 h_le_hyp_7428
  have core_arithmetic_eq_lem_23628 : 1 * (u * k ^ 3) ≤ C * (u * k ^ 3) := mul_le_mul_of_nonneg_right val_fld_5610 h12
  have h7 : u * k * k * C ≤ u * k * k * k := mul_le_mul_of_nonneg_left (by linarith) hP
  have h_dvd_hyp_98 : u * 71 ≤ u * k ^ 3 := mul_le_mul_of_nonneg_left (by linarith) hu0
  have h_eq_hyp_32 : 6 * k ^ 3 ≤ u * k ^ 3 := mul_le_mul_of_nonneg_right h_ne_zero_hyp_1914 h_le_hyp_7428
  have h_step_hyp_48100 : 1 * 1 ≤ u * k * k * C := by
    have := mul_le_mul (show 1 ≤ u * k * k by linarith) val_fld_5610 zero_le_one hP
    linarith
  have h_step_hyp_13094 : u * k * k * C * 27 ≤ u * k * k * C * (30 * k) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have val_fld_5594 : 0 ≤ u * k * k * C := by linarith
  have h_le_hyp_6722 : 0 ≤ u * k * k * (25 * C) := mul_nonneg hP (by linarith)
  have hE : 0 ≤ u * k * k * (30 * k) * C := mul_nonneg (mul_nonneg hP (by linarith)) (by linarith)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, hP, h_le_hyp_6722, by linarith⟩

theorem small {C cp ϑ A₁ a x η : ℝ} {n m L side r : ℕ} (H : LogLogStruct C cp ϑ A₁ a x η n m L side)
    (h_step_hyp_47734 : r = ⌊cp * m / 2⌋₊) (h_le_hyp_5784 : 1000 ≤ x) (h_log_hyp_524 : 2 * ((combinatoricsGraphDef_634 C : ℝ) + 7) + 2 ≤ Real.log x)
    (deriv_coeff_nat_deg_le_lem_6 : (2 * ((combinatoricsGraphDef_634 C : ℝ) + 7) + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x) :
    (side : ℝ) ≤ x ∧ (n : ℝ) + 1 ≤ x ∧ 2 * r ≤ n ∧ ((combinatoricsGraphDef_634 C : ℝ) + 7) * n ≤ side / 2 ∧
      ((m : ℝ) + 1) / (r + 1) ≤ 4 / cp := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have h_eq_hyp_1426 : (0 : ℝ) ≤ combinatoricsGraphDef_634 C := Nat.cast_nonneg _
  have val_fld_1682 : 1 ≤ Real.log x := by linarith
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 1 * 1 ≤ Real.log x * Real.log x := mul_le_mul val_fld_1682 val_fld_1682 zero_le_one (by linarith)
  have h_log_le_hyp_540 : Real.log x * 1 ≤ Real.log x * Real.log x ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h_le_hyp_14852 : 1 ≤ Real.log x ^ 3 := by linarith
  have polynomial_rings_eq_lem_1442 : 0 ≤ x ^ (0.95 : ℝ) := Real.rpow_nonneg hx0.le _
  have polynomial_rings_eq_lem_774 : 1 ≤ x ^ (0.95 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hQ : 0 ≤ x ^ (0.95 : ℝ) * Real.log x ^ 3 := mul_nonneg polynomial_rings_eq_lem_1442 (by linarith)
  have h_exp_le_hyp_150 : 2 * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤ x := by
    have h' : 2 * x ^ (0.95 : ℝ) * Real.log x ^ 3 ≤
        (2 * ((combinatoricsGraphDef_634 C : ℝ) + 7) + 2) * x ^ (0.95 : ℝ) * Real.log x ^ 3 := by
      rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) hQ
    linarith
  have norm_le_lem_540 : 2 * x ^ (0.95 : ℝ) ≤ x := by
    have h' := mul_le_mul_of_nonneg_left h_le_hyp_14852 (show 0 ≤ 2 * x ^ (0.95 : ℝ) by linarith)
    linarith
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 ϑ) H.prop_fld_2204
  have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (mul_pos H.val_fld_2978 hn_pos) H.m_ge
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos)
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast H.combinatorics_graph_le_lem_680
  have h_le_hyp_8054 : cp ≤ 1 := by
    by_contra h
    push_neg at h
    have := mul_lt_mul_of_pos_right h hn_pos
    linarith [H.m_ge]
  have hr : (r : ℝ) ≤ cp * m / 2 := by
    rw [h_step_hyp_47734]
    exact Nat.floor_le (div_nonneg (mul_nonneg H.val_fld_2978.le (Nat.cast_nonneg m)) (by norm_num))
  have hr' : cp * m / 2 < (r : ℝ) + 1 := by rw [h_step_hyp_47734]; exact Nat.lt_floor_add_one _
  have h_le_hyp_2434 : cp * m ≤ 1 * m := mul_le_mul_of_nonneg_right h_le_hyp_8054 (Nat.cast_nonneg m)
  have h_le_hyp_7764 : (2 * r : ℝ) ≤ n := by linarith
  refine ⟨?_, by linarith [H.inj_le_lem_42], by exact_mod_cast h_le_hyp_7764, ?_, ?_⟩
  · have h' := mul_le_mul_of_nonneg_right
      (show 2 * (n : ℝ) ≤ 2 * x ^ (0.95 : ℝ) by linarith [H.inj_le_lem_42]) (show 0 ≤ Real.log x ^ 3 by linarith)
    linarith [H.tensor_liouville_le_lem_26]
  · have h' := mul_le_mul_of_nonneg_left
      (show 2 * ((combinatoricsGraphDef_634 C : ℝ) + 7) ≤ Real.log x ^ 3 by linarith) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    linarith [H.log_le_fld_30]
  · rw [div_le_div_iff₀ (by positivity) H.val_fld_2978]
    linarith [mul_le_mul_of_nonneg_right hm1 H.val_fld_2978.le, hr']

set_option maxHeartbeats 800000 in
theorem core_arithmetic_le_lem_104 {C A₁ a x : ℝ} {L r N₀ κ N' N'' : ℕ} {h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 : ℝ} (val_fld_5610 : 1 ≤ C) (hA : 20 ≤ A₁)
    (h_le_hyp_5784 : 1000 ≤ x) (hL : (L : ℝ) ≤ x ^ a) (hrx : (r : ℝ) + 1 ≤ x) (hN₀ : N₀ = polynomial_rings_ne_zero_lem_12 a x)
    (hκ : κ = ackermannBound A₁ x) (hN' : N' = polynomial_rings_le_lem_8 C A₁ a x) (h_ne_zero_hyp_1820 : N'' = polynomial_rings_not_lem_24 C A₁ a x) (h_exp_card_le_hyp_4 : h_step_hyp_44734 = coreArithmeticDef_2952 a x)
    (h_step_hyp_33140 : h_step_hyp_59700 = coreArithmeticDef_2648 C A₁ a x) (h_step_hyp_4396 : h_step_hyp_10988 = coreArithmeticDef_1682 C A₁ a x) (h_step_hyp_60542 : h_step_hyp_47818 = coreArithmeticDef_2244 C A₁ a x) :
    x ≤ h_step_hyp_44734 ∧ h_step_hyp_44734 ≤ h_step_hyp_59700 ∧ h_step_hyp_59700 ≤ h_step_hyp_10988 ∧ h_step_hyp_10988 ≤ h_step_hyp_47818 ∧ h_step_hyp_47818 ≤ x ^ absAbsDef_14 C A₁ a ∧ ((N₀ * κ : ℕ) : ℝ) ≤ h_step_hyp_59700 ∧
      h_step_hyp_10988 ^ C ≤ h_step_hyp_47818 ∧ 1 ≤ κ ∧ 1 ≤ N' ∧ 1 ≤ N'' ∧ (N' : ℝ) ≤ h_step_hyp_47818 ∧ (N'' : ℝ) ≤ x ^ absAbsDef_14 C A₁ a ∧
      ((L * (r + 1) * N₀ * κ * N' * (r + 1) : ℕ) : ℝ) ≤ h_step_hyp_47818 := by
  have hx1 : 1 ≤ x := by linarith
  have hx2 : 2 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨u, h_step_hyp_60740⟩ : ∃ u, polynomial_rings_le_lem_12 a = u := ⟨_, rfl⟩
  obtain ⟨k, h_step_hyp_43280⟩ : ∃ k : ℝ, (IsCoreArithmeticLePred110 C A₁ : ℝ) = k := ⟨_, rfl⟩
  have h_ne_zero_hyp_1914 : 6 ≤ u := by rw [← h_step_hyp_60740]; unfold polynomial_rings_le_lem_12; linarith [le_max_right a 4]
  have hau : a ≤ u := by rw [← h_step_hyp_60740]; unfold polynomial_rings_le_lem_12; linarith [le_max_left a 4]
  have det_ne_zero_fld : C + 2 * A₁ + 30 ≤ k := by
    rw [← h_step_hyp_43280]; unfold IsCoreArithmeticLePred110; push_cast; linarith [Nat.le_ceil C, Nat.le_ceil A₁]
  obtain ⟨CoreArithmeticNs3744, E2, PolynomialRingsNs606, CoreArithmeticNs2568, ArtinGaloisNs896, E6, E7, E8, WittSubspaceStruct238, h_eq_hyp_1310, h_step_hyp_29254, hP0, h_le_hyp_6722, h_step_hyp_4904⟩ := polynomialRingsDef_1234 val_fld_5610 hA h_ne_zero_hyp_1914 det_ne_zero_fld
  have h_supp_mem_hyp_66 : absAbsDef_14 C A₁ a = 200 * C * u * k ^ 3 + 2 * A₁ + 20 := by unfold absAbsDef_14; rw [h_step_hyp_60740, h_step_hyp_43280]
  have e1 : h_step_hyp_44734 = x ^ u := by rw [h_exp_card_le_hyp_4, ← h_step_hyp_60740]; rfl
  have e2 : h_step_hyp_59700 = x ^ (u * k) := by
    rw [h_step_hyp_33140]; unfold coreArithmeticDef_2648 coreArithmeticDef_2952; rw [core_arithmetic_le_lem_3398 hx0.le, h_step_hyp_60740, h_step_hyp_43280]
  have matrix_linear_eq_lem_9940 : h_step_hyp_10988 = x ^ (u * k * k) := by
    rw [h_step_hyp_4396]; unfold coreArithmeticDef_1682 coreArithmeticDef_2648 coreArithmeticDef_2952; rw [core_arithmetic_le_lem_3398 hx0.le, core_arithmetic_le_lem_3398 hx0.le, h_step_hyp_60740, h_step_hyp_43280]
  have matrix_linear_eq_lem_662 : h_step_hyp_47818 = x ^ (u * k * k * (30 * k)) := by
    rw [h_step_hyp_60542]; unfold coreArithmeticDef_2244 coreArithmeticDef_1682 coreArithmeticDef_2648 coreArithmeticDef_2952
    rw [core_arithmetic_le_lem_3398 hx0.le, core_arithmetic_le_lem_3398 hx0.le, core_arithmetic_le_lem_3398 hx0.le]
    simp only [Nat.cast_mul, Nat.cast_ofNat, h_step_hyp_60740, h_step_hyp_43280]
  have h_step_hyp_37916 : N₀ = ⌈x ^ (u * 25)⌉₊ := by
    rw [hN₀]; unfold polynomial_rings_ne_zero_lem_12 coreArithmeticDef_2952; rw [core_arithmetic_le_lem_3398 hx0.le]; simp only [Nat.cast_ofNat, h_step_hyp_60740]
  have h_step_hyp_62068 : κ = ⌈x ^ (A₁ * 2)⌉₊ := by
    rw [hκ]; unfold ackermannBound; rw [Real.rpow_neg hx0.le, inv_inv, core_arithmetic_le_lem_3398 hx0.le]
    simp only [Nat.cast_ofNat]
  have h_step_hyp_9904 : N' = ⌈x ^ (u * k * k * (25 * C))⌉₊ := by
    rw [hN']; unfold polynomial_rings_le_lem_8 coreArithmeticDef_1682 coreArithmeticDef_2648 coreArithmeticDef_2952
    rw [core_arithmetic_le_lem_3398 hx0.le, core_arithmetic_le_lem_3398 hx0.le, ← Real.rpow_mul hx0.le, h_step_hyp_60740, h_step_hyp_43280]
  have h_step_hyp_57990 : N'' = ⌈(10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C)) ^ 2⌉₊ := by
    rw [h_ne_zero_hyp_1820]; unfold polynomial_rings_not_lem_24
    rw [← hN', ← h_step_hyp_4396, ← h_step_hyp_60542, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
  have h_le_hyp_964 : (N₀ : ℝ) ≤ x ^ (u * 25 + 1) := by rw [h_step_hyp_37916]; exact log_exists_lem_32 hx2 (by linarith)
  have h_step_hyp_34100 : (κ : ℝ) ≤ x ^ (A₁ * 2 + 1) := by rw [h_step_hyp_62068]; exact log_exists_lem_32 hx2 (by linarith)
  have h_le_hyp_6968 : (N' : ℝ) ≤ x ^ (u * k * k * (25 * C) + 1) := by rw [h_step_hyp_9904]; exact log_exists_lem_32 hx2 h_le_hyp_6722
  have h_ne_zero_hyp_1368 := Real.rpow_pos_of_pos hx0 (u * k * k * C)
  have hB0 := Real.rpow_pos_of_pos hx0 (u * k * k * (30 * k) * C)
  have h_le_hyp_9364 : 0 ≤ x ^ (u * k * k * C) * N' := mul_nonneg h_ne_zero_hyp_1368.le (Nat.cast_nonneg _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
      _ ≤ x ^ u := mono hx1 CoreArithmeticNs3744
  · rw [e1, e2]; exact mono hx1 E2
  · rw [e2, matrix_linear_eq_lem_9940]; exact mono hx1 PolynomialRingsNs606
  · rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]; exact mono hx1 CoreArithmeticNs2568
  · rw [matrix_linear_eq_lem_662, h_supp_mem_hyp_66]; exact mono hx1 ArtinGaloisNs896
  · push_cast; rw [e2]
    exact le_trans (tensor_liouville_le_lem_8 hx1 (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_le_hyp_964 h_step_hyp_34100) (mono hx1 E6)
  · rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, ← Real.rpow_mul hx0.le]; exact mono hx1 E7
  · rw [h_step_hyp_62068]; exact core_arithmetic_le_lem_24 (Real.rpow_pos_of_pos hx0 _)
  · rw [h_step_hyp_9904]; exact core_arithmetic_le_lem_24 (Real.rpow_pos_of_pos hx0 _)
  · rw [h_step_hyp_57990]; exact core_arithmetic_le_lem_24 (pow_pos (by linarith) 2)
  · rw [matrix_linear_eq_lem_662]; exact le_trans h_le_hyp_6968 (mono hx1 E8)
  · have hAN : x ^ (u * k * k * C) * N' ≤ x ^ (u * k * k * (30 * k) * C) :=
      le_trans (tensor_liouville_le_lem_8 hx1 h_ne_zero_hyp_1368.le (Nat.cast_nonneg _) le_rfl h_le_hyp_6968) (mono hx1 WittSubspaceStruct238)
    have hB : 10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C) ≤
        11 * x ^ (u * k * k * (30 * k) * C) := by linarith
    have hsq := pow_le_pow_left₀ (by linarith) hB 2
    have h_eq_hyp_5156 : (11 * x ^ (u * k * k * (30 * k) * C)) ^ 2 =
        121 * x ^ (u * k * k * (30 * k) * C * 2) := by
      rw [mul_pow, core_arithmetic_le_lem_3398 hx0.le]; norm_num
    have val_fld_2826 : 1 ≤ x ^ (u * k * k * (30 * k) * C * 2) := Real.one_le_rpow hx1 h_step_hyp_4904
    have hc := Nat.ceil_lt_add_one
      (sq_nonneg (10 * (x ^ (u * k * k * C) * N') + x ^ (u * k * k * (30 * k) * C)))
    have h_step_hyp_12196 := matrix_det_eq_zero_lem_2 (c := 122) (p := u * k * k * (30 * k) * C * 2) hx1 (by linarith)
    rw [h_step_hyp_57990, h_supp_mem_hyp_66]
    exact le_trans (by linarith) (le_trans h_step_hyp_12196 (mono hx1 h_eq_hyp_1310))
  · push_cast
    rw [matrix_linear_eq_lem_662]
    have h_step_hyp_10218 : (L : ℝ) ≤ x ^ u := le_trans hL (mono hx1 hau)
    have hr1 : (r : ℝ) + 1 ≤ x ^ (1 : ℝ) := by rw [Real.rpow_one]; exact hrx
    have s1 := tensor_liouville_le_lem_8 hx1 (Nat.cast_nonneg _) (by positivity) h_step_hyp_10218 hr1
    have s2 := tensor_liouville_le_lem_8 hx1 (by positivity) (Nat.cast_nonneg _) s1 h_le_hyp_964
    have witt_subspace_eq_lem_2272 := tensor_liouville_le_lem_8 hx1 (by positivity) (Nat.cast_nonneg _) s2 h_step_hyp_34100
    have witt_subspace_eq_lem_3180 := tensor_liouville_le_lem_8 hx1 (by positivity) (Nat.cast_nonneg _) witt_subspace_eq_lem_2272 h_le_hyp_6968
    have witt_subspace_le_lem_560 := tensor_liouville_le_lem_8 hx1 (by positivity) (by positivity) witt_subspace_eq_lem_3180 hr1
    exact le_trans witt_subspace_le_lem_560 (mono hx1 h_step_hyp_29254)

end CoreArithmeticNs3846

theorem core_arithmetic_le_lem_3976 : ∀ (C cp ϑ A₁ a : ℝ), ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x →
    ∀ (η : ℝ) (n m L side : ℕ), LogLogStruct C cp ϑ A₁ a x η n m L side →
    ∀ (MatrixLinearNs730 A : ℝ) (r : ℕ) (k₀ : ℤ) (N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ : ℕ) (h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 : ℝ),
    LinearRecurrenceStruct24 C cp A₁ a x η n m side MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 →
      x ≤ h_step_hyp_44734 ∧ h_step_hyp_44734 ≤ h_step_hyp_59700 ∧ h_step_hyp_59700 ≤ h_step_hyp_10988 ∧ h_step_hyp_10988 ≤ h_step_hyp_47818 ∧ h_step_hyp_47818 ≤ x ^ absAbsDef_14 C A₁ a ∧ ((N₀ * κ : ℕ) : ℝ) ≤ h_step_hyp_59700 ∧
      h_step_hyp_10988 ^ C ≤ h_step_hyp_47818 ∧ 1 ≤ κ ∧ 1 ≤ N' ∧ 1 ≤ N'' ∧ (N' : ℝ) ≤ h_step_hyp_47818 ∧ (N'' : ℝ) ≤ x ^ absAbsDef_14 C A₁ a ∧
      ((L * (r + 1) * N₀ * κ * N' * (r + 1) : ℕ) : ℝ) ≤ h_step_hyp_47818 ∧ (side : ℝ) ≤ x ∧ (n : ℝ) + 1 ≤ x ∧
      2 * r ≤ n ∧ ((combinatoricsGraphDef_634 C : ℝ) + 7) * n ≤ side / 2 ∧ ((m : ℝ) + 1) / (r + 1) ≤ 4 / cp ∧ C ≤ x ∧
      4 * C / cp ≤ x := by
  intro C cp ϑ A₁ a
  obtain ⟨abelianHeightsDef_238, hxL⟩ := log_le_lem_1054 (2 * ((combinatoricsGraphDef_634 C : ℝ) + 7) + 2) 1 one_pos
  refine ⟨max (max 1000 C) (max (4 * C / cp) abelianHeightsDef_238), ?_⟩
  intro x hx η n m L side H MatrixLinearNs730 A r k₀ N₀ κ N' N'' eq' e₁ e₁' eq₂ e₃ h_step_hyp_44734 h_step_hyp_59700 h_step_hyp_10988 h_step_hyp_47818 W
  have h_le_hyp_5784 : 1000 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have polynomialRingsDef_228 : C ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_le_hyp_1218 : 4 * C / cp ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  obtain ⟨-, h_log_hyp_524, deriv_coeff_nat_deg_le_lem_6⟩ := hxL x (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx)
  obtain ⟨h_step_hyp_31020, polynomial_rings_eq_lem_410, h_ne_zero_hyp_58, h_step_hyp_54114, artinGaloisDef_1108⟩ := CoreArithmeticNs3846.small H W.r_eq h_le_hyp_5784 h_log_hyp_524 deriv_coeff_nat_deg_le_lem_6
  have hrx : (r : ℝ) + 1 ≤ x := by
    have h2 : ((2 * r : ℕ) : ℝ) ≤ n := by exact_mod_cast h_ne_zero_hyp_58
    push_cast at h2
    linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  obtain ⟨g1, val_fld_5336, val_fld_3040, h_step_hyp_55866, h_step_hyp_59494, h_step_hyp_37946, h_step_hyp_970, h_step_hyp_15206, h_step_hyp_56010, h_step_hyp_21110, h_step_hyp_26640, h_step_hyp_42418, h_step_hyp_57350⟩ :=
    CoreArithmeticNs3846.core_arithmetic_le_lem_104 H.prop_fld_1250 H.prop_fld_120 h_le_hyp_5784 H.prop_fld_1106 hrx W.prod_mem_fld W.prop_fld_498 W.val_fld_5302 W.val_fld_3612 W.val_fld_1622 W.val_fld_104
      W.val_fld_3068 W.val_fld_1338
  exact ⟨g1, val_fld_5336, val_fld_3040, h_step_hyp_55866, h_step_hyp_59494, h_step_hyp_37946, h_step_hyp_970, h_step_hyp_15206, h_step_hyp_56010, h_step_hyp_21110, h_step_hyp_26640, h_step_hyp_42418, h_step_hyp_57350, h_step_hyp_31020, polynomial_rings_eq_lem_410, h_ne_zero_hyp_58, h_step_hyp_54114,
    artinGaloisDef_1108, polynomialRingsDef_228, h_le_hyp_1218⟩

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800.ConvexMeasureNs900
