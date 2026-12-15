module
public import Proofs.ArtinGalois.ArtinGaloisNs724ArtinGaloisStruct606
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13
public import Proofs.CoreArithmetic.FieldSumEqZero
public import Proofs.ArtinGalois.QuantitativeMonoPart2
public import Proofs.ArtinGalois.FieldArtinGaloisGalois

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs1508.ArtinGaloisNs2476
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs66

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem core_arithmetic_exists_lem_20 (E : SchemesCurvesNs564 L) :
    (100 : ℝ) ≤ E.Z ∧ (5 : ℝ) ≤ (E.P : ℝ) ∧ (E.P : ℝ) ≤ E.Z ∧ 1 ≤ Fintype.card E.w.D ∧
      (Fintype.card E.w.D : ℝ) ≤ E.Z ∧ E.w.artinGaloisDef_1328 ^ 4 ≤ E.Z := by
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_step_hyp_29356 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.core_arithmetic_le_lem_6742
  have core_arithmetic_eq_lem_3242 : 1 ≤ Fintype.card E.w.D := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.card_le_lem_8 E.w
  have h_card_le_hyp_408 : (Fintype.card E.w.D : ℝ) ≤ E.w.artinGaloisDef_1328 := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.finrank_card_le_lem_22 E.w
  have h_ne_hyp_148 : (1 : ℝ) ≤ E.w.artinGaloisDef_1328 := le_trans (by exact_mod_cast core_arithmetic_eq_lem_3242) h_card_le_hyp_408
  have h_le_hyp_13716 := E.artin_galois_le_lem_1856
  refine ⟨IsConvexMeasureExistsPred82, h_step_hyp_29356, ?_, core_arithmetic_eq_lem_3242, ?_, ?_⟩
  · exact le_trans (le_self_pow₀ (by linarith) (by omega)) E.pow_le
  · exact h_card_le_hyp_408.trans (le_trans (le_self_pow₀ h_ne_hyp_148 (by norm_num)) h_le_hyp_13716)
  · exact le_trans (pow_le_pow_right₀ h_ne_hyp_148 (by norm_num)) h_le_hyp_13716

theorem exp_eventually_lem_18 (E : SchemesCurvesNs564 L) (hcR : 1 ≤ E.matrixDef_284) :
    1 ≤ E.g.β ∧ E.sc.T ≤ E.g.β * E.sc.T ∧ E.g.β ≤ E.g.β * E.sc.T ∧ E.g.β * E.sc.T ≤ E.sc.lo ∧
      (E.g.β * E.sc.T) ^ E.matrixDef_284 ≤ E.sc.lo ∧ E.g.β⁻¹ ≤ E.sc.τ ∧ E.sc.Y ≤ 2 * E.sc.lo := by
  obtain ⟨⟨⟨-, h_mem_hyp_2884⟩, -, -, h_step_hyp_55652, h_le_hyp_10306, -, -, -, h_eq_hyp_9586⟩, -⟩ := E.exp_eventually_lem_18
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_le_hyp_2972 : 1 ≤ E.g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_55652
  have h_le_hyp_5008 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  refine ⟨h_le_hyp_2972, le_mul_of_one_le_left (by linarith) h_le_hyp_2972, le_mul_of_one_le_right (by linarith) val_fld_5822,
    le_trans (le_self_pow₀ h_le_hyp_5008 (by omega)) h_le_hyp_10306, h_le_hyp_10306, h_mem_hyp_2884, h_eq_hyp_9586⟩

theorem artin_galois_le_lem_2362 (E : SchemesCurvesNs564 L) (hcR : 1 ≤ E.matrixDef_284) :
    1 ≤ E.υ ∧ (E.υ : ℝ) ≤ E.Z / 5 + 1 ∧ E.sc.lo ≤ (E.P : ℝ) ^ E.υ ∧ 100 ≤ E.sc.lo := by
  obtain ⟨IsConvexMeasureExistsPred82, h_step_hyp_29356, -, -, -, -⟩ := core_arithmetic_exists_lem_20 E
  obtain ⟨-, h_step_hyp_14712, -, h_step_hyp_18962, -, -, -⟩ := exp_eventually_lem_18 E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have h_le_hyp_13692 : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have h_le_hyp_3672 : 100 ≤ E.sc.lo := by linarith
  have h_le_hyp_7424 : E.sc.lo ≤ E.sc.lo ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  have h_le_hyp_13758 : E.sc.lo ^ 2 ≤ ((E.P : ℕ) : ℝ) ^ E.υ := E.prop_fld_1228
  have h_supp_sum_mem_hyp_8 : ((E.P : ℕ) : ℝ) ^ E.υ ≤ (E.P : ℕ) * E.sc.lo ^ 2 := E.prop_fld_170
  have h_le_hyp_9380 : 1 ≤ E.υ := by
    rcases Nat.eq_zero_or_pos E.υ with h | h
    · exfalso
      rw [h, pow_zero] at h_le_hyp_13758
      nlinarith
    · exact h
  have h_log_le_hyp_1050 : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have := Real.exp_one_lt_d9
    linarith
  have h_log_hyp_118 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ Real.log (E.P : ℝ) + 2 * Real.sqrt E.Z := by
    have h1 : Real.log ((E.P : ℝ) ^ E.υ) ≤ Real.log ((E.P : ℝ) * E.sc.lo ^ 2) :=
      Real.log_le_log (pow_pos hP0 _) h_supp_sum_mem_hyp_8
    rw [Real.log_pow, Real.log_mul hP0.ne' (by positivity), Real.log_pow] at h1
    have := E.log_sqrt_le_fld_2
    push_cast at h1
    linarith
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ E.Z)
  have h_ne_zero_hyp_1336 : 10 ≤ Real.sqrt E.Z := by
    rw [show (10 : ℝ) = Real.sqrt 100 by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt IsConvexMeasureExistsPred82
  refine ⟨h_le_hyp_9380, ?_, h_le_hyp_7424.trans h_le_hyp_13758, h_le_hyp_3672⟩
  have h_le_hyp_13968 : (0 : ℝ) ≤ (E.υ : ℝ) - 1 := by
    have : (1 : ℝ) ≤ E.υ := by exact_mod_cast h_le_hyp_9380
    linarith
  have h2 : ((E.υ : ℝ) - 1) * 1 ≤ ((E.υ : ℝ) - 1) * Real.log (E.P : ℝ) :=
    mul_le_mul_of_nonneg_left h_log_le_hyp_1050 h_le_hyp_13968
  have h3 : 2 * Real.sqrt E.Z ≤ E.Z / 5 := by nlinarith
  nlinarith

theorem artin_galois_le_lem_1012 (E : SchemesCurvesNs564 L) (hcR : 1 ≤ E.matrixDef_284) :
    E.sc.lo ≤ E.sc.Y ∧ E.sc.Y ≤ (E.P : ℝ) ^ (E.υ + 1) := by
  obtain ⟨-, h_step_hyp_29356, -, -, -, -⟩ := core_arithmetic_exists_lem_20 E
  obtain ⟨-, -, -, -, -, -, h_eq_hyp_9586⟩ := exp_eventually_lem_18 E hcR
  obtain ⟨-, -, h_le_hyp_84, -⟩ := artin_galois_le_lem_2362 E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P', hP'⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.artin_galois_eq_of_sum_lem_26
      rw [h, Finset.sum_empty] at this
      exact zero_ne_one this
    exact (E.sc.computable_exists_lem_38 P' hP').1.trans (E.sc.computable_exists_lem_38 P' hP').2
  · rw [pow_succ]
    have h2 : ((E.P : ℝ)) ^ E.υ * 2 ≤ (E.P : ℝ) ^ E.υ * (E.P : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_pos hP0 _).le
    linarith

theorem artin_galois_le_lem_842 (E : SchemesCurvesNs564 L) : E.Z ≤ (E.P : ℝ) ^ ⌈E.Z⌉₊ := by
  obtain ⟨-, h_step_hyp_29356, -, -, -, -⟩ := core_arithmetic_exists_lem_20 E
  have h1 : E.Z ≤ (⌈E.Z⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (⌈E.Z⌉₊ : ℝ) ≤ (2 : ℝ) ^ ⌈E.Z⌉₊ := by exact_mod_cast (Nat.lt_two_pow_self).le
  exact h1.trans (h2.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _))

theorem mvpolyPolyIdealDef_196 (E : SchemesCurvesNs564 L) (hcR : 1 ≤ E.matrixDef_284) {m r : ℕ} (h_mem_hyp_2948 : (m : ℝ) ≤ E.Z) (h_lin_indep_hyp_70 : (r : ℝ) ≤ E.Z ^ 3) :
    4 * E.υ * r + 2 * E.υ + (E.υ + 1) * m + ⌈E.Z ^ 2⌉₊ + 1 ≤ ⌈E.Z ^ 5⌉₊ ∧
      3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ ≤ ⌈E.Z ^ 2⌉₊ := by
  obtain ⟨IsConvexMeasureExistsPred82, -, -, -, -, -⟩ := core_arithmetic_exists_lem_20 E
  obtain ⟨-, h_step_hyp_8332, -, -⟩ := artin_galois_le_lem_2362 E hcR
  have h_le_hyp_10402 : E.Z ^ 5 ≤ (⌈E.Z ^ 5⌉₊ : ℝ) := Nat.le_ceil _
  have h_le_hyp_2950 : E.Z ^ 2 ≤ (⌈E.Z ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have h_lt_hyp_444 : (⌈E.Z ^ 2⌉₊ : ℝ) < E.Z ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_lt_hyp_218 : (⌈E.Z⌉₊ : ℝ) < E.Z + 1 := Nat.ceil_lt_add_one (by linarith)
  have h_le_hyp_9998 : (0 : ℝ) ≤ E.υ := by positivity
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h_le_hyp_11182 : (E.υ : ℝ) * r ≤ (E.Z / 5 + 1) * E.Z ^ 3 := mul_le_mul h_step_hyp_8332 h_lin_indep_hyp_70 hr0 (by positivity)
  have h_le_hyp_13032 : ((E.υ : ℝ) + 1) * m ≤ (E.Z / 5 + 2) * E.Z := mul_le_mul (by linarith) h_mem_hyp_2948 hm0 (by positivity)
  have h_le_hyp_14548 : (0 : ℝ) ≤ E.Z ^ 3 := by positivity
  have h_le_hyp_11548 : E.Z ^ 5 = E.Z ^ 3 * E.Z * E.Z := by ring
  have hZ2 : E.Z ^ 2 * 100 ≤ E.Z ^ 3 := by nlinarith
  have h_step_hyp_1252 : E.Z ^ 3 * 100 ≤ E.Z ^ 3 * E.Z := mul_le_mul_of_nonneg_left IsConvexMeasureExistsPred82 h_le_hyp_14548
  have h_le_hyp_7052 : E.Z ^ 3 * E.Z * 100 ≤ E.Z ^ 3 * E.Z * E.Z :=
    mul_le_mul_of_nonneg_left IsConvexMeasureExistsPred82 (by positivity)
  refine ⟨?_, ?_⟩
  · have : (4 * E.υ * r + 2 * E.υ + (E.υ + 1) * m + ⌈E.Z ^ 2⌉₊ + 1 : ℝ) ≤ ⌈E.Z ^ 5⌉₊ := by
      nlinarith
    exact_mod_cast this
  · have : (3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ : ℝ) ≤ ⌈E.Z ^ 2⌉₊ := by
      nlinarith
    exact_mod_cast this

theorem log_card_le_lem_114 (E : SchemesCurvesNs564 L) {a : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ E.Z ^ 3 + 2) {k q : ℕ}
    (hk : (k : ℝ) ≤ 3 * E.Z ^ 5) (polynomial_rings_eq_lem_1442 : 0 < q) (hq : (q : ℝ) ≤ (E.P : ℝ) ^ k) :
    a * (Fintype.card E.w.D : ℝ) * Real.log q ≤ E.Z ^ 12 := by
  obtain ⟨IsConvexMeasureExistsPred82, h_step_hyp_29356, h_le_hyp_2190, -, h_step_hyp_33460, -⟩ := core_arithmetic_exists_lem_20 E
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast polynomial_rings_eq_lem_1442
  have h_log_hyp_70 : Real.log q ≤ k * Real.log (E.P : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by linarith) hq
  have h_log_le_hyp_12 : Real.log (E.P : ℝ) ≤ E.Z := (Real.log_le_sub_one_of_pos hP0).trans (by linarith)
  have h_log_le_hyp_616 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by linarith)
  have h_log_le_hyp_608 : 0 ≤ Real.log q := Real.log_nonneg polynomial_rings_eq_lem_774
  have hk' : (k : ℝ) * Real.log (E.P : ℝ) ≤ 3 * E.Z ^ 5 * E.Z :=
    mul_le_mul hk h_log_le_hyp_12 h_log_le_hyp_616 (by positivity)
  have h_le_hyp_14548 : 2 ≤ E.Z ^ 3 := le_trans (by norm_num) (le_trans IsConvexMeasureExistsPred82 (le_self_pow₀ (by linarith) (by norm_num)))
  calc a * (Fintype.card E.w.D : ℝ) * Real.log q ≤ (2 * E.Z ^ 3) * E.Z * (3 * E.Z ^ 5 * E.Z) := by
        gcongr
        · linarith
        · linarith
    _ = 6 * E.Z ^ 10 := by ring
    _ ≤ E.Z ^ 2 * E.Z ^ 10 := by gcongr; nlinarith
    _ = E.Z ^ 12 := by ring

theorem artin_galois_le_lem_810 (E : SchemesCurvesNs564 L) : 125 * E.Z ^ 4 ≤ (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) := by
  obtain ⟨IsConvexMeasureExistsPred82, h_step_hyp_29356, -, -, -, -⟩ := core_arithmetic_exists_lem_20 E
  have h1 := artin_galois_le_lem_842 E
  calc 125 * E.Z ^ 4 ≤ (E.P : ℝ) ^ 3 * ((E.P : ℝ) ^ ⌈E.Z⌉₊) ^ 4 := by
        gcongr
        · calc (125 : ℝ) = 5 ^ 3 := by norm_num
            _ ≤ (E.P : ℝ) ^ 3 := by gcongr
    _ = (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) := by ring

theorem card_le_lem_806 (E : SchemesCurvesNs564 L) (hcR : 1 ≤ E.matrixDef_284) {m r : ℕ} (h_mem_hyp_2948 : (m : ℝ) ≤ E.Z)
    (h_lin_indep_hyp_70 : (r : ℝ) ≤ E.Z ^ 3) {Q : ℝ} (hQ : (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ ≤ Q) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x ≤ E.sc.Y) :
    4 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * x ^ m / Q ≤ E.sc.τ / 8 := by
  obtain ⟨IsConvexMeasureExistsPred82, h_step_hyp_29356, -, -, h_step_hyp_33460, -⟩ := core_arithmetic_exists_lem_20 E
  obtain ⟨h_le_hyp_2972, h_step_hyp_14712, h_le_hyp_3412, h_step_hyp_18962, -, h_mem_hyp_2884, -⟩ := exp_eventually_lem_18 E hcR
  obtain ⟨-, -, h_le_hyp_84, -⟩ := artin_galois_le_lem_2362 E hcR
  obtain ⟨-, hY⟩ := artin_galois_le_lem_1012 E hcR
  obtain ⟨-, hN2⟩ := mvpolyPolyIdealDef_196 E hcR h_mem_hyp_2948 h_lin_indep_hyp_70
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have h_ne_zero_hyp_604 : 0 < Q := lt_of_lt_of_le (pow_pos hP0 _) hQ
  have h_ne_zero_hyp_1696 : 0 < E.g.β := by linarith
  have hA : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) ≤ 125 * E.Z ^ 4 := by
    have h1 : ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ (2 * E.Z ^ 3) * E.Z := by
      have h_le_hyp_14548 : 1 ≤ E.Z ^ 3 := by nlinarith
      gcongr
      linarith
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 4]
  have hxm : x ^ m ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hx0 (hx.trans hY) m
  have h_lt_hyp_12 : E.g.β ≤ (E.P : ℝ) ^ E.υ := h_le_hyp_3412.trans (h_step_hyp_18962.trans h_le_hyp_84)
  have key : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m * E.g.β ≤ Q := by
    calc 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m * E.g.β
        ≤ (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊) * (E.P : ℝ) ^ ((E.υ + 1) * m) * (E.P : ℝ) ^ E.υ := by
          gcongr
          exact hA.trans (artin_galois_le_lem_810 E)
      _ = (E.P : ℝ) ^ (3 + 4 * ⌈E.Z⌉₊ + (E.υ + 1) * m + E.υ) := by ring
      _ ≤ (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ := pow_le_pow_right₀ hP1 hN2
      _ ≤ Q := hQ
  rw [div_le_iff₀ h_ne_zero_hyp_604]
  have h2 : 32 * (((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ)) * x ^ m ≤ E.g.β⁻¹ * Q := by
    rw [le_inv_mul_iff₀ h_ne_zero_hyp_1696]
    linarith
  have h3 : E.g.β⁻¹ * Q ≤ E.sc.τ * Q := mul_le_mul_of_nonneg_right h_mem_hyp_2884 h_ne_zero_hyp_604.le
  nlinarith

theorem artin_galois_le_lem_1502 (E : SchemesCurvesNs564 L) (hcR : 1 ≤ E.matrixDef_284) {c m r : ℕ} (hc : c ≤ E.matrixDef_284) (h_mem_hyp_2948 : (m : ℝ) ≤ E.Z)
    (h_lin_indep_hyp_70 : (r : ℝ) ≤ E.Z ^ 3) {Q : ℝ} (hQ : (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ ≤ Q) :
    E.sc.Y ^ m * (E.g.β * E.sc.T) ^ c ≤ Q := by
  obtain ⟨IsConvexMeasureExistsPred82, h_step_hyp_29356, -, -, -, -⟩ := core_arithmetic_exists_lem_20 E
  obtain ⟨h_le_hyp_2972, -, -, -, h_le_hyp_10306, -, -⟩ := exp_eventually_lem_18 E hcR
  obtain ⟨-, -, h_le_hyp_84, h_le_hyp_3672⟩ := artin_galois_le_lem_2362 E hcR
  obtain ⟨h_le_hyp_11400, hY⟩ := artin_galois_le_lem_1012 E hcR
  obtain ⟨-, hN2⟩ := mvpolyPolyIdealDef_196 E hcR h_mem_hyp_2948 h_lin_indep_hyp_70
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_le_hyp_5008 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  calc E.sc.Y ^ m * (E.g.β * E.sc.T) ^ c ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) * (E.P : ℝ) ^ E.υ := by
        gcongr
        · rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hY m
        · exact (pow_le_pow_right₀ h_le_hyp_5008 hc).trans (h_le_hyp_10306.trans h_le_hyp_84)
    _ = (E.P : ℝ) ^ ((E.υ + 1) * m + E.υ) := by ring
    _ ≤ (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ := pow_le_pow_right₀ hP1 (by omega)
    _ ≤ Q := hQ

theorem card_le_lem_178 (E : SchemesCurvesNs564 L) (hcR : 1 ≤ E.matrixDef_284) {c r : ℕ} (hc : c ≤ E.matrixDef_284) (h_lin_indep_hyp_70 : (r : ℝ) ≤ E.Z ^ 3)
    (hT : E.Z ^ 12 ≤ E.sc.T) :
    E.sc.T ^ c ≤ (E.P : ℝ) ^ E.υ ∧
      8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) / (E.P : ℝ) ^ E.υ ≤ E.sc.τ ∧
      E.w.artinGaloisDef_1328 ^ 4 * (E.P : ℝ) ≤ (E.P : ℝ) ^ E.υ := by
  obtain ⟨IsConvexMeasureExistsPred82, h_step_hyp_29356, h_le_hyp_2190, -, h_step_hyp_33460, h_le_hyp_9668⟩ := core_arithmetic_exists_lem_20 E
  obtain ⟨h_le_hyp_2972, h_step_hyp_14712, h_le_hyp_3412, h_step_hyp_18962, h_le_hyp_10306, h_mem_hyp_2884, -⟩ := exp_eventually_lem_18 E hcR
  obtain ⟨-, -, h_le_hyp_84, h_le_hyp_3672⟩ := artin_galois_le_lem_2362 E hcR
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_le_hyp_5008 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_le_hyp_13758 : E.sc.lo ^ 2 ≤ ((E.P : ℕ) : ℝ) ^ E.υ := E.prop_fld_1228
  have hZ2 : E.Z * E.Z ≤ E.Z ^ 12 := by
    rw [← pow_two]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · calc E.sc.T ^ c ≤ (E.g.β * E.sc.T) ^ c := by gcongr
      _ ≤ (E.g.β * E.sc.T) ^ E.matrixDef_284 := pow_le_pow_right₀ h_le_hyp_5008 hc
      _ ≤ (E.P : ℝ) ^ E.υ := h_le_hyp_10306.trans h_le_hyp_84
  · have hu0 : 0 < (E.P : ℝ) ^ E.υ := pow_pos hP0 _
    have h_ne_zero_hyp_1696 : 0 < E.g.β := by linarith
    have hA : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
      have h_le_hyp_14548 : 1 ≤ E.Z ^ 3 := by nlinarith
      have h1 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ 8 * (2 * E.Z ^ 3) * E.Z := by
        gcongr
        linarith
      have h2 : 8 * (2 * E.Z ^ 3) * E.Z ≤ E.Z ^ 12 := by
        have : E.Z ^ 12 = E.Z ^ 4 * E.Z ^ 8 := by ring
        have h_dvd_hyp_98 : 16 ≤ E.Z ^ 8 := by nlinarith [pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ E.Z) (by norm_num : 1 ≤ 8)]
        nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 4]
      linarith
    rw [div_le_iff₀ hu0]
    have h1 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * E.g.β ≤ (E.P : ℝ) ^ E.υ := by
      calc 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) * E.g.β ≤ (E.g.β * E.sc.T) * (E.g.β * E.sc.T) := by
            nlinarith
        _ = (E.g.β * E.sc.T) ^ 2 := by ring
        _ ≤ E.sc.lo ^ 2 := by gcongr
        _ ≤ _ := h_le_hyp_13758
    have h2 : 8 * ((r : ℝ) + 1) * (Fintype.card E.w.D : ℝ) ≤ E.g.β⁻¹ * (E.P : ℝ) ^ E.υ := by
      rw [le_inv_mul_iff₀ h_ne_zero_hyp_1696]; linarith
    have h3 : E.g.β⁻¹ * (E.P : ℝ) ^ E.υ ≤ E.sc.τ * (E.P : ℝ) ^ E.υ := mul_le_mul_of_nonneg_right h_mem_hyp_2884 hu0.le
    linarith
  · have h1 : E.w.artinGaloisDef_1328 ^ 4 * (E.P : ℝ) ≤ E.Z * E.Z := mul_le_mul h_le_hyp_9668 h_le_hyp_2190 hP0.le (by linarith)
    linarith

end ArtinDedekindLSeries.ArtinGaloisNs1508.ArtinGaloisNs2476

end
