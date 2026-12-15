import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part3

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

private theorem core_arithmetic_le_lem_302 {u L : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 1 ≤ 2 * L * u ^ 40) :
    10 ^ 9 ≤ L * u ^ 30 := by
  by_contra h
  push Not at h
  have small : u ^ 10 ≤ (1 / 1000) ^ 10 := pow_le_pow_left₀ hu0.le hu 10
  have split : L * u ^ 40 = L * u ^ 30 * u ^ 10 := by ring
  have pos : 0 < u ^ 10 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h.le pos.le]

private theorem core_arithmetic_le_lem_2224 {u : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) : u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 ≤ u := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have h3 : u ^ 3 ≤ (1 / 1000) ^ 3 := pow_le_pow_left₀ hu0.le hu 3
  have core_arithmetic_eq_lem_23628 : u ^ 6 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have h_step_hyp_48100 : u ^ 10 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le u1 (by norm_num)
  have sum : u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10 ≤ 1 := by linarith
  have split : u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11 = u * (u ^ 3 + 4 * u ^ 6 + 4 * u ^ 10) := by ring
  rw [split]
  nlinarith [mul_le_mul_of_nonneg_left sum hu0.le]

private theorem core_arithmetic_le_lem_666 {u M D X ν : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hM : 0 ≤ M) (hD0 : 0 ≤ D)
    (hD : D ≤ (1 + u ^ 4) * M) (h_lt_hyp_1802 : 0 < ν - 1) (ratio : X - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1)) :
    X * (D / (ν - 1)) ≤ (1 + u) * M := by
  have h1 : X / (ν - 1) ≤ 1 + 4 * u ^ 7 := by rw [div_le_iff₀ h_lt_hyp_1802]; linarith
  have h4 := mul_le_mul_of_nonneg_left (core_arithmetic_le_lem_2224 hu0 hu) hM
  calc X * (D / (ν - 1)) = D * (X / (ν - 1)) := by ring
    _ ≤ D * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_left h1 hD0
    _ ≤ (1 + u ^ 4) * M * (1 + 4 * u ^ 7) := mul_le_mul_of_nonneg_right hD (by positivity)
    _ = M + M * (u ^ 4 + 4 * u ^ 7 + 4 * u ^ 11) := by ring
    _ ≤ (1 + u) * M := by linarith

private theorem core_arithmetic_le_lem_1510 {u L M X e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L) (hX : X ≤ 3 * L * u)
    (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10) (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (4 * e) ≤ u / 2 * M := by
  have h_eq_hyp_2792 : u ^ 6 ≤ (1 / 1000) ^ 6 := pow_le_pow_left₀ hu0.le hu 6
  have h2 := mul_le_mul_of_nonneg_left h_eq_hyp_2792 (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 2)
  calc X * (4 * e) ≤ 3 * L * u * (4 * (3 * L * u ^ 10)) :=
        mul_le_mul hX (by linarith) (by positivity) (by positivity)
    _ = 36 * (L ^ 2 * u ^ 5 * u ^ 6) := by ring
    _ ≤ u / 2 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 2 * M := h3

private theorem core_arithmetic_le_lem_3258 {u L M X ν K e : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (h_lt_hyp_206 : 0 < ν)
    (hX : X ≤ 2 * ν) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (he0 : 0 ≤ e) (he : e ≤ 3 * L * u ^ 10)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (K * e ^ 2 / ν) ≤ u / 4 * M := by
  have h1 : X / ν ≤ 2 := by rw [div_le_iff₀ h_lt_hyp_206]; linarith
  have h2 : e ^ 2 ≤ (3 * L * u ^ 10) ^ 2 := pow_le_pow_left₀ he0 he 2
  have h3 : K * e ^ 2 ≤ 18 * L ^ 2 * u ^ 6 :=
    calc K * e ^ 2 ≤ K * (3 * L * u ^ 10) ^ 2 := mul_le_mul_of_nonneg_left h2 hK0
      _ = 9 * L ^ 2 * u ^ 6 * (K * u ^ 14) := by ring
      _ ≤ 9 * L ^ 2 * u ^ 6 * 2 := mul_le_mul_of_nonneg_left hK (by positivity)
      _ = 18 * L ^ 2 * u ^ 6 := by ring
  have h5 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4)
  have core_arithmetic_eq_lem_23628 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ L ^ 2 * u ^ 5)
  have h0 : 0 ≤ L ^ 2 * u ^ 5 := by positivity
  calc X * (K * e ^ 2 / ν) = X / ν * (K * e ^ 2) := by ring
    _ ≤ 2 * (18 * L ^ 2 * u ^ 6) := mul_le_mul h1 h3 (by positivity) (by norm_num)
    _ = 36 * (L ^ 2 * u ^ 5 * u) := by ring
    _ ≤ u / 4 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M := h5

private theorem core_arithmetic_le_lem_4608 {u L M X K : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 0 ≤ L)
    (hX : X ≤ 3 * L * u) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) (matrix_linear_mem_of_mvpoly_poly_lem_134 : 864 ≤ L * u ^ 18)
    (hM : L ^ 2 * u ^ 4 / 2 ≤ M) : X * (9 * (K + 2)) ≤ u / 4 * M := by
  have pos : 0 < u ^ 14 := by positivity
  refine le_of_mul_le_mul_right ?_ pos
  have h_le_hyp_10200 : u ^ 14 ≤ 1 := pow_le_one₀ hu0.le (hu.trans (by norm_num))
  have h3 := mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ u / 4 * u ^ 14)
  have h4 : 864 * (L * u) ≤ L * u ^ 18 * (L * u) := mul_le_mul_of_nonneg_right matrix_linear_mem_of_mvpoly_poly_lem_134 (by positivity)
  calc X * (9 * (K + 2)) * u ^ 14 = 9 * X * (K * u ^ 14 + 2 * u ^ 14) := by ring
    _ ≤ 9 * (3 * L * u) * 4 := mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ ≤ u / 4 * u ^ 14 * (L ^ 2 * u ^ 4 / 2) := by linarith
    _ ≤ u / 4 * M * u ^ 14 := by linarith

private theorem core_arithmetic_le_lem_2002 {u L w ν e K D : ℝ} (hu0 : 0 < u) (hu : u ≤ 1 / 1000) (hL : 1 ≤ 2 * L * u ^ 40)
    (hw : u ^ 4 / 2 ≤ w) (hD0 : 0 ≤ D) (hD : D ≤ (1 + u ^ 4) * (L ^ 2 * w)) (h_le_hyp_8874 : L * u ^ 2 / 2 ≤ ν)
    (h_le_hyp_10708 : ν ≤ 2 * L * u) (he0 : 0 ≤ e) (he : e ≤ 2 * L * u ^ 10 + 6) (hK0 : 0 ≤ K) (hK : K * u ^ 14 ≤ 2) :
    10 ≤ ν ∧ e ≤ ν / 5 ∧
      (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) ≤ (1 + 3 * u) * (L ^ 2 * w) := by
  have u1 : u ≤ 1 := hu.trans (by norm_num)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 := core_arithmetic_le_lem_302 hu0 hu hL
  have h_eq_hyp_7516 : 0 ≤ L := by
    by_contra h
    have : L * u ^ 30 < 0 := mul_neg_of_neg_of_pos (not_le.mp h) (by positivity)
    linarith
  have lower (k : ℕ) (hk : k ≤ 30) : 10 ^ 9 ≤ L * u ^ k :=
    matrix_linear_mem_of_mvpoly_poly_lem_134.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu0.le u1 hk) h_eq_hyp_7516)
  have shift (k m : ℕ) : L * u ^ (k + m) ≤ L * u ^ k * (1 / 1000) ^ m := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu m) (by positivity)
  have p1 := lower 1 (by norm_num)
  have p2 := lower 2 (by norm_num)
  have h_eq_hyp_2622 := lower 9 (by norm_num)
  have h_eq_hyp_1038 := lower 10 (by norm_num)
  have h_eq_hyp_8696 := lower 18 (by norm_num)
  have s2 := shift 2 8
  have h_eq_hyp_860 := shift 9 1
  have s1 := shift 1 9
  norm_num at s2 h_eq_hyp_860 s1
  have matrix_linear_eq_lem_9940 : e ≤ 3 * L * u ^ 10 := by linarith
  have e1 : e + 14 ≤ ν := by linarith
  have hν : 10 ≤ ν := by linarith
  refine ⟨hν, by linarith, ?_⟩
  have M0 : L ^ 2 * u ^ 4 / 2 ≤ L ^ 2 * w := by
    have := mul_le_mul_of_nonneg_left hw (sq_nonneg L)
    linarith
  have h_le_hyp_9374 : 0 ≤ L ^ 2 * w := le_trans (by positivity) M0
  have IsArtinGaloisEventuallyPred10 : 0 ≤ u * (L ^ 2 * w) := mul_nonneg hu0.le h_le_hyp_9374
  have PolynomialRingsNs1130 : ν + e + 14 ≤ 3 * L * u := by linarith
  have ratio : ν + e + 14 - (ν - 1) ≤ 4 * u ^ 7 * (ν - 1) := by
    have h1 := mul_le_mul_of_nonneg_left h_le_hyp_8874 (by positivity : (0 : ℝ) ≤ 4 * u ^ 7)
    have h_le_hyp_13770 : u ^ 7 ≤ 1 := pow_le_one₀ hu0.le u1
    have h2 : 4 * u ^ 7 * (L * u ^ 2 / 2) = 2 * (L * u ^ 9) := by ring
    linarith
  have termA := core_arithmetic_le_lem_666 hu0 hu h_le_hyp_9374 hD0 hD (by linarith) ratio
  have termB := core_arithmetic_le_lem_1510 hu0 hu h_eq_hyp_7516 PolynomialRingsNs1130 he0 matrix_linear_eq_lem_9940 M0
  have termC := core_arithmetic_le_lem_3258 (ν := ν) (X := ν + e + 14) hu0 hu (by linarith) (by linarith) hK0 hK he0 matrix_linear_eq_lem_9940 M0
  have termD := core_arithmetic_le_lem_4608 (X := ν + e + 14) hu0 hu h_eq_hyp_7516 PolynomialRingsNs1130 hK0 hK (by linarith) M0
  have split : (ν + e + 14) * (D / (ν - 1) + 4 * e + K * e ^ 2 / ν + 9 * (K + 2)) =
      (ν + e + 14) * (D / (ν - 1)) + (ν + e + 14) * (4 * e) + (ν + e + 14) * (K * e ^ 2 / ν) +
        (ν + e + 14) * (9 * (K + 2)) := by ring
  rw [split]
  linarith

private theorem core_arithmetic_le_lem_4128 {η : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) : 3 * η / 4 ≤ absDef_16 η * (1 + η / 2) ∧ absDef_16 η ≤ η := by
  have a0 : 0 < 1 + η / 2 := by linarith
  have matrix_linear_eq_lem_4104 : 0 < 1 - η / 4 := by linarith
  have q0 : 0 < (1 + η / 2) / (1 - η / 4) := div_pos a0 matrix_linear_eq_lem_4104
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos q0
    rw [inv_div] at h
    have split : 1 - (1 - η / 4) / (1 + η / 2) = 3 * η / 4 / (1 + η / 2) := by field_simp; ring
    rw [split, div_le_iff₀ a0] at h
    exact h
  · have h := Real.log_le_sub_one_of_pos q0
    have h2 : (1 + η / 2) / (1 - η / 4) ≤ 1 + η := by rw [div_le_iff₀ matrix_linear_eq_lem_4104]; nlinarith
    unfold absDef_16
    linarith

private theorem core_arithmetic_le_lem_66 {η l : ℝ} (h0 : 0 < η) (h1 : η < 1 / 4) (hl : 0 ≤ l) :
    coreArithmeticDef_1446 η l ≤ (1 + η) * (lo η l ^ 2 * absDef_16 η) := by
  have matrix_linear_eq_lem_4104 : 0 < 1 - η / 4 := by linarith
  have hw := (core_arithmetic_le_lem_4128 h0 h1).1
  refine le_of_mul_le_mul_right ?_ matrix_linear_eq_lem_4104
  have h_eq_hyp_7516 : 0 ≤ lo η l := by unfold lo; positivity
  have h2 := mul_le_mul_of_nonneg_left hw (sq_nonneg (lo η l))
  have h3 : 0 ≤ lo η l ^ 2 * absDef_16 η * (η / 4 - η ^ 2 / 4) := by
    have polynomial_rings_lt_lem_158 : 0 ≤ absDef_16 η := by nlinarith
    have : 0 ≤ η / 4 - η ^ 2 / 4 := by nlinarith
    positivity
  calc coreArithmeticDef_1446 η l * (1 - η / 4) = lo η l ^ 2 * (3 * η / 4) := by unfold coreArithmeticDef_1446 lo polynomial_rings_prop_lem_12; ring
    _ ≤ lo η l ^ 2 * (absDef_16 η * (1 + η / 2)) := h2
    _ ≤ (1 + η) * (lo η l ^ 2 * absDef_16 η) * (1 - η / 4) := by nlinarith

theorem core_arithmetic_lt_lem_562 : IsCoreArithmeticLePred166 := by
  intro p n j t η l ε exp_eventually_lem_18 hj ε0 h_eq_hyp_8616
  have t0 : 0 < t := lt_of_lt_of_le (by norm_num) exp_eventually_lem_18.matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨s, hs⟩ : ∃ s, s = √t := ⟨_, rfl⟩
  have s2 : s ^ 2 = t := by rw [hs]; exact Real.sq_sqrt t0.le
  have h_le_hyp_3860 : 1000 ≤ s := by rw [hs, Real.le_sqrt (by norm_num) t0.le]; linarith [exp_eventually_lem_18.matrix_linear_mem_of_mvpoly_poly_lem_134]
  have s0 : 0 < s := by linarith
  obtain ⟨u, hu⟩ : ∃ u, u = s⁻¹ := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; positivity
  have us : u * s = 1 := by rw [hu]; exact inv_mul_cancel₀ s0.ne'
  have h_le_hyp_7818 : u ≤ 1 / 1000 := by nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_3860 u0.le]
  have hη : η = u ^ 4 := by rw [exp_eventually_lem_18.width, ← s2, hu]; ring
  have val_fld_3528 := exp_eventually_lem_18.par.val_fld_3528
  have h_norm_le_hyp_56 := exp_eventually_lem_18.par.val_fld_1200
  have hl : 0 ≤ l := by linarith [exp_eventually_lem_18.par.sqrtNormIntegralDef]
  have h_eq_hyp_7516 : 0 ≤ lo η l := by unfold lo; nlinarith
  have L2 : l / 2 ≤ lo η l := by unfold lo; nlinarith
  have core_arithmetic_eq_lem_17954 : t ^ 20 * u ^ 40 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
  have hL : 1 ≤ 2 * lo η l * u ^ 40 := by
    have := mul_le_mul_of_nonneg_right exp_eventually_lem_18.pow (by positivity : (0 : ℝ) ≤ u ^ 40)
    nlinarith [mul_le_mul_of_nonneg_right L2 (by positivity : (0 : ℝ) ≤ u ^ 40)]
  obtain ⟨hw1, core_arithmetic_exists_lem_718⟩ := core_arithmetic_le_lem_4128 val_fld_3528 h_norm_le_hyp_56
  have hw : u ^ 4 / 2 ≤ absDef_16 η := by rw [← hη]; nlinarith
  have hD := core_arithmetic_le_lem_66 val_fld_3528 h_norm_le_hyp_56 hl
  have matrix_linear_eq_lem_662 : 1 + η = 1 + u ^ 4 := by rw [hη]
  rw [matrix_linear_eq_lem_662] at hD
  have hD0 : 0 ≤ coreArithmeticDef_1446 η l := by
    have e : coreArithmeticDef_1446 η l = lo η l * (l * (3 * η / 4)) := by unfold coreArithmeticDef_1446 lo polynomial_rings_prop_lem_12; ring
    rw [e]
    positivity
  have polynomial_rings_lt_lem_158 : 0 ≤ absDef_16 η := le_trans (by positivity) hw
  have tendstoDef_18 : (j : ℝ) + 1 ≤ t := by
    have : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    push_cast at this
    linarith [exp_eventually_lem_18.order]
  have polynomial_rings_exists_lem_550 : u ^ 2 / 2 ≤ √((2 * j + 1) * absDef_16 η) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have : absDef_16 η ≤ (2 * j + 1) * absDef_16 η := le_mul_of_one_le_left polynomial_rings_lt_lem_158 (by linarith)
    nlinarith
  have mvpoly_poly_eq_zero_lem_40 : √((2 * j + 1) * absDef_16 η) ≤ 2 * u := by
    rw [Real.sqrt_le_left (by positivity)]
    have h2 : (2 * j + 1) * absDef_16 η ≤ (2 * t) * η :=
      mul_le_mul (by linarith) core_arithmetic_exists_lem_718 (by linarith) (by positivity)
    have h3 : 2 * t * η = 2 * u ^ 2 := by
      have e : s ^ 2 * u ^ 4 = u ^ 2 * (u * s) ^ 2 := by ring
      rw [hη, ← s2, mul_assoc, e, us]
      ring
    nlinarith
  have h_le_hyp_8874 : lo η l * u ^ 2 / 2 ≤ coreArithmeticDef_2300 η l j := by
    unfold coreArithmeticDef_2300; nlinarith [mul_le_mul_of_nonneg_left polynomial_rings_exists_lem_550 h_eq_hyp_7516]
  have h_le_hyp_10708 : coreArithmeticDef_2300 η l j ≤ 2 * lo η l * u := by
    unfold coreArithmeticDef_2300; nlinarith [mul_le_mul_of_nonneg_left mvpoly_poly_eq_zero_lem_40 h_eq_hyp_7516]
  have hε : ε ≤ 2 * u ^ 10 := by rw [← s2] at h_eq_hyp_8616; rw [hu]; convert h_eq_hyp_8616 using 1; ring
  have he : lo η l * ε + 6 ≤ 2 * lo η l * u ^ 10 + 6 := by nlinarith [mul_le_mul_of_nonneg_left hε h_eq_hyp_7516]
  have hK : (sum_exists_lem_32 t : ℝ) * u ^ 14 ≤ 2 := by
    have h1 : (sum_exists_lem_32 t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : t ^ 7 * u ^ 14 = 1 := by rw [← s2, ← pow_mul, ← mul_pow, mul_comm, us]; norm_num
    have h3 : u ^ 14 ≤ 1 := pow_le_one₀ u0.le (h_le_hyp_7818.trans (by norm_num))
    nlinarith [mul_le_mul_of_nonneg_right h1.le (by positivity : (0 : ℝ) ≤ u ^ 14)]
  have key := core_arithmetic_le_lem_2002 u0 h_le_hyp_7818 hL hw hD0 hD h_le_hyp_8874 h_le_hyp_10708 (by positivity) he (by positivity) hK
  refine ⟨key.1, key.2.1, ?_⟩
  have h3 : 3 / √t = 3 * u := by rw [← hs, hu]; ring
  have val_fld_3136 : 0 < coreArithmeticDef_2300 η l j - 1 := by linarith [key.1]
  have MatrixLinearNs996 : 0 ≤ coreArithmeticDef_1446 η l / (coreArithmeticDef_2300 η l j - 1) + 4 * (lo η l * ε + 6) +
      (sum_exists_lem_32 t : ℝ) * (lo η l * ε + 6) ^ 2 / coreArithmeticDef_2300 η l j + 9 * ((sum_exists_lem_32 t : ℝ) + 2) := by
    have h1 := div_nonneg hD0 val_fld_3136.le
    have h2 : 0 ≤ (sum_exists_lem_32 t : ℝ) * (lo η l * ε + 6) ^ 2 / coreArithmeticDef_2300 η l j :=
      div_nonneg (by positivity) (by linarith [key.1])
    have h4 : 0 ≤ lo η l * ε := by positivity
    have h5 : 0 ≤ (sum_exists_lem_32 t : ℝ) := by positivity
    linarith
  unfold coreArithmeticDef_262
  rw [h3, mul_assoc]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith) MatrixLinearNs996) key.2.2

end Arithmetic2.E.CoreArithmeticNs3914
