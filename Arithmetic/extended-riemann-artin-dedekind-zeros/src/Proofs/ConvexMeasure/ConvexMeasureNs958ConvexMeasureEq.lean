module

public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasureNs30
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasure1594
public import Proofs.ConvexMeasure.ConvexMeasureNs954ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs954LogLeExpPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure74
public import Proofs.ConvexMeasure.ConvexMeasureNs1482AbsLeLog
public import Proofs.ConvexMeasure.ConvexMeasureBoxNs4BoxConvexMeasureEq
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1888ConvexMeasureLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954.ConvexMeasureNs958

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 CoreArithmeticNs176

theorem convex_measure_eq_zero_lem_596 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ Δ : Type} {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : Indep Z Z') (hZ' : Loc Z')
    {y : w.A.M.F} (hy : y.integrable_integral_eq_of_tendsto_lem = 0) (hfix : ConvexMeasureConeNs2 Z y) : tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z') = 0 := by
  have val_fld_4070 : ConvexMeasureConeNs14 (0 : w.A.M.F) := fun p _ => by simp
  have h' := (convex_measure_eq_lem_7626 h (convex_measure_eq_lem_3976 hy) val_fld_4070 (by rw [convex_measure_eq_lem_2852]; exact convex_measure_eq_lem_3976 hy) hfix (closed_abs_eq_lem_2 Z).1.zero
    (closed_abs_eq_lem_2 Z').1.zero (convex_measure_eq_lem_6708 (W := w.A.toConvexMeasureNs210) hZ')).2.1
  rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438, convex_measure_eq_zero_lem_128, convex_measure_eq_zero_lem_578, add_zero] at h'
  exact h'

theorem convex_measure_eq_lem_5300 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) : ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem convex_measure_eq_lem_1962 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hb : ConvexMeasureNs1910 n b) : ConvexMeasureNs1910 n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, matrix_linear_eq_lem_2192, az⟩ := ha
  obtain ⟨mvpoly_poly_le_lem_86, ⟨B, hB⟩, poly_prop_of_coeff_lem_4, combinatoricsGraphDef_40⟩ := hb
  refine ⟨fun m => (am m).add (mvpoly_poly_le_lem_86 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (matrix_linear_eq_lem_2192 m μ) (poly_prop_of_coeff_lem_4 m μ), fun m hm => ?_⟩
  simp [az m hm, combinatoricsGraphDef_40 m hm]

theorem convex_measure_eq_lem_5006 {matrixLinearDef_1292 : CoreArithmeticNs2422} {a : ℕ → ℝ → ℝ≥0} (h : matrixLinearDef_1292.CoreArithmeticNs2604 a) (t : ℝ≥0) : matrixLinearDef_1292.CoreArithmeticNs2604 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.2 m μ hμ, mul_zero]

theorem convex_measure_prop_lem_1050 {matrixLinearDef_1292 : CoreArithmeticNs2422} {a b : ℕ → ℝ → ℝ≥0} (ha : matrixLinearDef_1292.CoreArithmeticNs2604 a) (hb : matrixLinearDef_1292.CoreArithmeticNs2604 b) :
    matrixLinearDef_1292.CoreArithmeticNs2604 (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem convex_measure_le_lem_1200 {a b : ℕ → ℝ → ℝ≥0} (h : ∀ j μ, a j μ ≤ b j μ) (j : ℕ) (μ : ℝ) :
    ((1 / 2 : ℝ≥0) • (a + b)) j μ ≤ b j μ := by
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have h1 := h j μ
  have e : (1 / 2 : ℝ≥0) * (b j μ + b j μ) = b j μ := by rw [← two_mul, ← mul_assoc]; norm_num
  calc (1 / 2 : ℝ≥0) * (a j μ + b j μ) ≤ (1 / 2 : ℝ≥0) * (b j μ + b j μ) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 le_rfl) bot_le
    _ = b j μ := e

theorem log_le_of_exp_lem_48 {T x : ℝ} (hT : 1 ≤ T)
    (exp_eventually_lem_18 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ))
    (hlo : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ x) (hhi : x ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) :
    T ^ (1 / 2000 : ℝ) ≤ Real.log x ∧ Real.log x ≤ T ^ (1 / 1000 : ℝ) := by
  have hE : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have val_fld_2864 : 0 < T := by linarith
  constructor
  · calc T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log hE hlo
  · calc Real.log x ≤ Real.log (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) := Real.log_le_log (hE.trans_le hlo) hhi
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hE.ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; ring
      _ ≤ _ := exp_eventually_lem_18

theorem log_le_lem_176 {T : ℝ} (hT : 4 ≤ T)
    (exp_eventually_lem_18 : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (h_step_hyp_43328 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q Q₂ : ℕ, 0 < Q ∧ 0 < Q₂ ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ)) ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ)) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := by linarith
  have val_fld_2826 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (by positivity)
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ val_fld_5822
  have h_le_hyp_7238 : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 := one_le_mul_of_one_le_of_one_le val_fld_2826 h_ne_zero_hyp_2010
  have h_ne_zero_hyp_1862 : (q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := by
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := by exact_mod_cast hq
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log polynomial_rings_eq_lem_1442).symm
      _ ≤ _ := Real.exp_le_exp.mpr h_step_hyp_43328
  have h2 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by
    have h4 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    calc Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 / 2 := by linarith
      _ ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T / 2 := by linarith
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by ring
  obtain ⟨Q, h_log_le_hyp_132, h_step_hyp_20778⟩ : ∃ Q : ℕ, (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 ∧
      Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 ≤ Q :=
    ⟨⌊Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2⌋₊, Nat.floor_le (by positivity), by
      have h1 := Nat.lt_floor_add_one (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2)
      linarith⟩
  obtain ⟨Q₂, h_lt_hyp_2098, h_le_hyp_14644⟩ : ∃ Q₂ : ℕ, (Q : ℝ) * T ^ 10 ≤ Q₂ ∧ (Q₂ : ℝ) < Q * T ^ 10 + 1 :=
    ⟨⌈(Q : ℝ) * T ^ 10⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hC : 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have h := mul_le_mul (mul_le_mul h_le_hyp_7238 h_ne_zero_hyp_2010 zero_le_one (by positivity)) hT (by norm_num) (by positivity)
    calc (4 : ℝ) = 1 * 1 * 4 := by norm_num
      _ ≤ _ := h
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by
    calc (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 * T ^ 10 :=
          mul_le_mul_of_nonneg_right h_log_le_hyp_132 (by positivity)
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by ring
  have h_le_hyp_1350 : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ Q := (le_mul_of_one_le_right (by positivity) h_ne_zero_hyp_2010).trans h_step_hyp_20778
  have h_step_hyp_2524 : (Q : ℝ) ≤ Q * T ^ 10 := le_mul_of_one_le_right (by positivity) h_ne_zero_hyp_2010
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) h_le_hyp_1350
  have h_step_hyp_13094 : T ^ 11 ≤ T ^ 21 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have hEpos : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have h_step_hyp_56302 : (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 :=
      mul_le_mul_of_nonneg_left h_step_hyp_13094 hEpos.le
    have : 0 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 := by positivity
    linarith
  refine ⟨Q, Q₂, by exact_mod_cast h_ne_zero_hyp_604, by exact_mod_cast (lt_of_lt_of_le h_ne_zero_hyp_604 (h_step_hyp_2524.trans h_lt_hyp_2098)), ?_, h_lt_hyp_2098,
    log_le_of_exp_lem_48 val_fld_5822 exp_eventually_lem_18 h_le_hyp_1350 h_step_hyp_56302, log_le_of_exp_lem_48 val_fld_5822 exp_eventually_lem_18 (h_le_hyp_1350.trans (h_step_hyp_2524.trans h_lt_hyp_2098)) (by linarith)⟩
  exact (mul_le_mul_of_nonneg_right h_ne_zero_hyp_1862 (by positivity)).trans h_step_hyp_20778

theorem convex_measure_le_lem_3154 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {N : ℝ} (val_fld_4070 : 0 ≤ N) (hN : N ≤ 2 * sc.T ^ (1 / 1000 : ℝ)) :
    1 / sc.T + ConvexMeasureNs1482.tendstoDef sc 2 ^ 2 / 50 + ConvexMeasureNs1482.tendstoDef sc 2 + N * (4 * ConvexMeasureNs1482.tendstoDef sc 2 + sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) ≤
      ConvexMeasureNs1482.tendstoDef sc 3 := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have matrix_linear_eq_lem_6442 : ConvexMeasureNs1482.tendstoDef sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold ConvexMeasureNs1482.tendstoDef; norm_num
  have h_eq_hyp_1590 : ConvexMeasureNs1482.tendstoDef sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by unfold ConvexMeasureNs1482.tendstoDef; norm_num
  set b := sc.T ^ (-(1 / 20 : ℝ)) with hb
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  have polynomial_rings_eq_lem_496 : 0 ≤ b := Real.rpow_nonneg val_fld_2864.le _
  have hs1 : 1 ≤ s := Real.one_le_rpow val_fld_5822 (by norm_num)
  have h_le_hyp_7750 : ConvexMeasureNs1482.tendstoDef sc 2 ≤ b := by rw [matrix_linear_eq_lem_6442]; exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_le_hyp_14096 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 2 := by rw [matrix_linear_eq_lem_6442]; exact Real.rpow_nonneg val_fld_2864.le _
  have h_le_hyp_5370 : ConvexMeasureNs1482.tendstoDef sc 2 ≤ 1 := by rw [matrix_linear_eq_lem_6442]; exact Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have h_le_hyp_12414 : 1 / sc.T ≤ b := by
    rw [hb, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hsq : ConvexMeasureNs1482.tendstoDef sc 2 ^ 2 / 50 ≤ b := by nlinarith
  have finrank_le_lem_260 : s * b = sc.T ^ (-(49 / 1000 : ℝ)) := by rw [hs, hb, ← Real.rpow_add val_fld_2864]; norm_num
  have h12 : (20 : ℝ) ≤ sc.T ^ (323 / 27000 : ℝ) := by
    have e1 : (10 : ℝ) ^ (50 : ℝ) = ((10 : ℝ) ^ (5000 : ℝ)) ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num)]; norm_num
    have e2 : (10 : ℝ) ^ (5000 : ℝ) = (10 : ℝ) ^ (5000 : ℕ) := by exact_mod_cast Real.rpow_natCast (10 : ℝ) 5000
    have matrix_linear_eq_lem_9940 : (10 : ℝ) ^ (50 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by exact_mod_cast Real.rpow_natCast (10 : ℝ) 50
    have h1 : (10 : ℝ) ^ (50 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [e1, e2]; exact Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    have h2 : sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (323 / 27000 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have h3 : (20 : ℝ) ≤ (10 : ℝ) ^ (50 : ℝ) := by rw [matrix_linear_eq_lem_9940]; norm_num
    linarith
  have hsplit : sc.T ^ (-(1 / 27 : ℝ)) = sc.T ^ (-(49 / 1000 : ℝ)) * sc.T ^ (323 / 27000 : ℝ) := by
    rw [← Real.rpow_add val_fld_2864]; norm_num
  have core_arithmetic_exists_lem_758 : 0 ≤ sc.T ^ (-(49 / 1000 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
  have hfin : 20 * (s * b) ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by
    rw [finrank_le_lem_260, h_eq_hyp_1590, hsplit]; nlinarith
  have core_arithmetic_prop_lem_2620 : 4 * ConvexMeasureNs1482.tendstoDef sc 2 + b + 1 / sc.T ≤ 6 * b := by linarith
  have h_le_hyp_4398 : N * (4 * ConvexMeasureNs1482.tendstoDef sc 2 + b + 1 / sc.T) ≤ 2 * s * (6 * b) :=
    mul_le_mul hN core_arithmetic_prop_lem_2620 (by positivity) (by positivity)
  have h_le_hyp_3456 : b ≤ s * b := le_mul_of_one_le_left polynomial_rings_eq_lem_496 hs1
  nlinarith

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954.ConvexMeasureNs958

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {matrixLinearDef_1292 : CoreArithmeticNs2422} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem zmod_le_lem_26 (H : ConvexMeasureNs30 w sc matrixLinearDef_1292 q q' p g g' top lam)
    {ζ₁ : ZmodLogZmodStruct w sc q (p + (1 - lam) • g')} {ζ₂ : ZmodLogZmodStruct w sc q' g} {ζ : ZmodLogZmodStruct w sc q (p + (1 - lam) • g)}
    (hζ₁ : ConvexMeasureNs1482.AbsZmodStruct2 ζ₁) (hζ₂ : ConvexMeasureNs1482.AbsZmodStruct2 ζ₂) (hζ : ConvexMeasureNs1482.AbsZmodStruct2 ζ)
    {Z : towerBound → ZMod q} {X' : towerBound → ZMod q'} (h_eq_hyp_4346 : MatrixLinearNs1134 fun o => (Z o, X' o)) :
    norm_integral_eq_of_measurable_lem (ζ.Y Z) ^ 2 - ConvexMeasureNs1482.tendstoDef sc 3 ≤ tensorLiouvilleDef_126 ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') (ζ.Y Z) := by
  classical
  have hT := H.polynomial_rings_exists_lem_300
  have h_le_hyp_11764 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_1524 : (4 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_mem_hyp_2086 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, h_ne_zero_hyp_604, h_lt_hyp_440, h_step_hyp_4534, h_le_hyp_12978, ⟨h_step_hyp_20778, h_log_le_hyp_132⟩, ⟨h_lt_hyp_2098, h_le_hyp_14644⟩⟩ :=
    ConvexMeasureNs958.log_le_lem_176 val_fld_1524 H.exp_eventually_lem_18 h_mem_hyp_2086 H.polynomialRingsDef_220
  haveI : NeZero Q := ⟨h_ne_zero_hyp_604.ne'⟩
  haveI : NeZero Q₂ := ⟨h_lt_hyp_440.ne'⟩
  obtain ⟨⟨h_step_hyp_56660, h_step_hyp_40630⟩, ⟨h_step_hyp_18402, h_step_hyp_7588⟩, ⟨h_step_hyp_2982, h_step_hyp_26596⟩, -, -⟩ := convex_measure_exists_lem_394 H
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := MatrixLinearNs1134.computable_eq_lem_10 (E' := X') h_eq_hyp_4346
  have hX' : MatrixLinearNs1134 X' := MatrixLinearNs1134.snd (E := Z) h_eq_hyp_4346
  have hI : Indep Z X' := MatrixLinearNs1134.mvpoly_poly_val_le_lem h_eq_hyp_4346
  have sp := H.convex_measure_eq_lem_2594.1
  have sg := H.convex_measure_eq_lem_2594.2.1
  have stop := H.convex_measure_eq_lem_2594.2.2.2
  have submoduleDef_184 := H.tiles.1
  have tg := H.tiles.2.1
  have h_eq_hyp_954 := H.tiles.2.2.2
  have matrix_linear_eq_lem_13878 := ConvexMeasureNs958.convex_measure_eq_lem_5300 sg (1 - lam)
  have combinatorics_graph_eq_lem_3166 := ConvexMeasureNs958.convex_measure_eq_lem_5006 tg (1 - lam)
  have polynomialRingsDef_692 := ConvexMeasureNs958.convex_measure_eq_lem_1962 sp matrix_linear_eq_lem_13878
  have ta := ConvexMeasureNs958.convex_measure_prop_lem_1050 submoduleDef_184 combinatorics_graph_eq_lem_3166
  have hcg : ∀ j μ, ((1 - lam) • g) j μ ≤ (1 - lam) * g' j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (H.core_arithmetic_le_lem_1050 j μ) bot_le
  have hat : ∀ j μ, (p + (1 - lam) • g) j μ ≤ top j μ := fun j μ => by
    rw [Pi.add_apply]
    exact le_trans (add_le_add le_rfl (hcg j μ)) (H.le_top j μ)
  have hpa : ∀ j μ, p j μ ≤ (p + (1 - lam) • g) j μ := fun j μ => by rw [Pi.add_apply]; exact le_self_add
  have hca : ∀ j μ, ((1 - lam) • g) j μ ≤ (p + (1 - lam) • g) j μ := fun j μ => by
    rw [Pi.add_apply]; exact le_add_self
  have matrix_linear_exists_lem_288 : ∀ j μ, p j μ ≤ top j μ := fun j μ => (hpa j μ).trans (hat j μ)
  have hct : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => (hca j μ).trans (hat j μ)
  have artin_galois_eq_lem_6522 := ConvexMeasureNs958.convex_measure_eq_lem_5300 (ConvexMeasureNs958.convex_measure_eq_lem_1962 sp polynomialRingsDef_692) (1 / 2)
  have core_arithmetic_mem_lem_262 := ConvexMeasureNs958.convex_measure_eq_lem_5006 (ConvexMeasureNs958.convex_measure_prop_lem_1050 submoduleDef_184 ta) (1 / 2)
  have hm1 : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (p + (1 - lam) • g))) j μ ≤ top j μ := fun j μ =>
    (ConvexMeasureNs958.convex_measure_le_lem_1200 hpa j μ).trans (hat j μ)
  obtain ⟨MatrixLinearNs904⟩ := (H.abelian_heights_eq_lem_2442 p sp submoduleDef_184 matrix_linear_exists_lem_288).1 Q h_step_hyp_20778 h_log_le_hyp_132
  obtain ⟨h_step_hyp_19326⟩ := (H.abelian_heights_eq_lem_2442 p sp submoduleDef_184 matrix_linear_exists_lem_288).1 Q₂ h_lt_hyp_2098 h_le_hyp_14644
  obtain ⟨CoreArithmeticNs896⟩ := (H.abelian_heights_eq_lem_2442 _ polynomialRingsDef_692 ta hat).1 Q h_step_hyp_20778 h_log_le_hyp_132
  obtain ⟨ArtinGaloisNs2104⟩ := (H.abelian_heights_eq_lem_2442 top stop h_eq_hyp_954 fun _ _ => le_rfl).1 Q h_step_hyp_20778 h_log_le_hyp_132
  obtain ⟨h_step_hyp_19356⟩ := (H.abelian_heights_eq_lem_2442 _ artin_galois_eq_lem_6522 core_arithmetic_mem_lem_262 hm1).1 Q h_step_hyp_20778 h_log_le_hyp_132
  obtain ⟨h_step_hyp_46562, h_step_hyp_6676⟩ := (H.abelian_heights_eq_lem_2442 _ artin_galois_eq_lem_6522 core_arithmetic_mem_lem_262 hm1).2.1
  have hsupp : ∀ b : ℕ → ℝ → ℝ≥0, (∀ j μ, b j μ ≤ top j μ) → ∀ m μ, b m μ ≠ 0 → 1 < μ ∧ μ < sc.lo :=
    fun b hb m μ h => ArtinGaloisNs2104.supp m μ fun h0 => h (le_antisymm ((hb m μ).trans h0.le) zero_le)
  have matrix_linear_le_lem_796 : ∀ b : ℕ → ℝ → ℝ≥0, (∀ j μ, b j μ ≤ top j μ) → ∀ m μ, b m μ ≤ 1 :=
    fun b hb m μ => (hb m μ).trans (ArtinGaloisNs2104.le_one m μ)
  have matrix_linear_le_lem_250 : sumIntegralDef sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) =
      sumIntegralDef sc.n p (p + (1 - lam) • g) + sumIntegralDef sc.n ((1 - lam) • g) (p + (1 - lam) • g) :=
    ConvexMeasureNs1482.ConvexMeasureBoxNs4.convex_measure_eq_of_integrable_lem_24 sc.n p ((1 - lam) • g) (p + (1 - lam) • g)
      (ConvexMeasureNs1482.ConvexMeasureBoxNs4.integrable_eq_of_measurable_lem_16 sp.1 polynomialRingsDef_692.1 (matrix_linear_le_lem_796 p matrix_linear_exists_lem_288) (matrix_linear_le_lem_796 _ hat) (hsupp p matrix_linear_exists_lem_288))
      (ConvexMeasureNs1482.ConvexMeasureBoxNs4.integrable_eq_of_measurable_lem_16 matrix_linear_eq_lem_13878.1 polynomialRingsDef_692.1 (matrix_linear_le_lem_796 _ hct) (matrix_linear_le_lem_796 _ hat) (hsupp _ hct))
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [h] at h1
    simp at h1
  have hw := sc.computable_exists_lem_38 P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prop_fld_2172 P hP
  have h_le_hyp_11368 : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
  have h_step_hyp_9926 : sumIntegralDef sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (log_le_of_measurable_lem_4 polynomialRingsDef_692.1 (matrix_linear_le_lem_796 _ hat) h_le_hyp_11368 fun m μ h => by
      obtain ⟨h1, h2⟩ := hsupp _ hat m μ h
      exact ⟨h1, h2.trans_le (hw.1.trans hw.2)⟩).trans hT.2.1
  have hn := abs_le.mp (hζ.finrank_abs_zmod_eq_lem Z IsConvexMeasureExistsPred82)
  have val_fld_4070 := convex_measure_eq_zero_lem_728 (ζ.Y Z)
  have hs1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow val_fld_5822 (by norm_num)
  have h_step_hyp_53286 : 1 / sc.T ≤ 1 := (div_le_one val_fld_2864).2 val_fld_5822
  have h_abs_le_hyp_192 : norm_integral_eq_of_measurable_lem (ζ.Y Z) ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by nlinarith [hn.2, h_step_hyp_9926, h_step_hyp_53286, hs1, val_fld_4070]
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (by positivity)).trans H.qq
  have h_step_hyp_62604 : (q' : ℝ) ≤ q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ val_fld_5822)).trans hq
  have h_le_hyp_12102 : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ val_fld_5822)).trans h_step_hyp_4534
  have h_le_hyp_7746 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hshift := ConvexMeasureNs1482.convex_measure_prop_of_log_zmod_lem_14 (a := p) (θ := lam) H.finrank_submodule_le_lem_18 H.exp_le_lem_62 h_step_hyp_4534 h_log_le_hyp_132 hT MatrixLinearNs904 h_le_hyp_12978 h_le_hyp_14644 h_step_hyp_19326 h_step_hyp_40630
    (β := X') hX'.1 hX'
    (by
      rw [hX'.H, ZMod.card]
      exact (Real.log_le_log h_le_hyp_7746 (h_step_hyp_62604.trans h_le_hyp_12102)).trans h_log_le_hyp_132)
    IsConvexMeasureExistsPred82 hI (fun d : ZMod q' => -((d.val : ℕ) : ℤ)) (fun d => by
      have core_arithmetic_eq_lem_15176 : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
      have habs : |((-((d.val : ℕ) : ℤ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by
        push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
      rw [habs]
      calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
            mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_15176 (by positivity)
        _ ≤ (q : ℝ) := hq)
  have h_coeff_eq_hyp_48 : mvpolyPolyDef_12 Z ((fun d : ZMod q' => -((d.val : ℕ) : ℤ)) ∘ X') = fun o => Z o - ((X' o).val : ZMod q) := by
    funext o; simp [mvpolyPolyDef_12, sub_eq_add_neg]
  rw [h_coeff_eq_hyp_48] at hshift
  have h1 := ConvexMeasureNs1482.abs_le_of_log_zmod_lem h_step_hyp_4534 h_log_le_hyp_132 hT MatrixLinearNs904 CoreArithmeticNs896 h_step_hyp_19356 h_step_hyp_6676 h_step_hyp_40630 hζ IsConvexMeasureExistsPred82
  have hsum := convex_measure_prop_of_zmod_lem_122 H hζ₁ hζ₂ h_step_hyp_40630 h_step_hyp_7588 h_step_hyp_26596 h_eq_hyp_4346
  have hF0 : tensorLiouvilleDef_126 (ζ.Y Z) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X') = 0 :=
    ConvexMeasureNs958.convex_measure_eq_zero_lem_596 hI hX'.1 (ζ.mean Z IsConvexMeasureExistsPred82) (ζ.fix Z IsConvexMeasureExistsPred82)
  have h_eq_hyp_322 : sumIntegralDef sc.n ((1 - lam) • g) (p + (1 - lam) • g) - ConvexMeasureNs1482.tendstoDef sc 2 ≤
      tensorLiouvilleDef_126 (h_step_hyp_18402.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_hyp_2982.Y X') (ζ.Y Z) :=
    convex_measure_prop_of_zmod_lem_236 H h_step_hyp_7588 h_step_hyp_26596 polynomialRingsDef_692 ta hat hζ h_eq_hyp_4346
  set l := ζ.Y Z with hl
  set F := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X' with hF
  set IsArtinGaloisLtPred22 : towerBound → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with h_step_hyp_5208
  set e := h_step_hyp_56660.Y IsArtinGaloisLtPred22 ⊞₂ lam • F with he
  set e' := h_step_hyp_56660.Y Z ⊞₂ lam • F with matrix_linear_eq_zero_lem_1192
  set f := h_step_hyp_18402.Y IsArtinGaloisLtPred22 ⊞₂ h_step_hyp_2982.Y X' with hf
  set MatrixLinearNs1438 := (ζ₁.Y IsArtinGaloisLtPred22 ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂ lam • F with hQp
  have L1 := (abs_le.mp ((PlacedTensorLiouville.CoreArithmeticNs3666.abs_le_lem_896 l MatrixLinearNs1438 (e ⊞₂ f)).trans
    (mul_le_mul_of_nonneg_left hsum val_fld_4070))).1
  have L2 := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_le_lem_3684 l e f
  have ArtinGaloisNs1838 := (abs_le.mp ((PlacedTensorLiouville.CoreArithmeticNs3666.abs_le_lem_896 l e e').trans (mul_le_mul_of_nonneg_left hshift val_fld_4070))).1
  have ConvexMeasureNs386 := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_le_lem_3684 l (h_step_hyp_56660.Y Z) (lam • F)
  have MatrixLinearNs992 : tensorLiouvilleDef_126 l (lam • F) = 0 := by rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_5064, hF0, mul_zero]
  have PolynomialRingsNs2206 : tensorLiouvilleDef_126 l f = tensorLiouvilleDef_126 f l := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_500 l f
  have CoreArithmeticNs1968 : tensorLiouvilleDef_126 l (h_step_hyp_56660.Y Z) = tensorLiouvilleDef_126 (h_step_hyp_56660.Y Z) l := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_500 _ _
  have MatrixLinearNs2856 := (abs_le.mp h1).1
  have hnum := ConvexMeasureNs958.convex_measure_le_lem_3154 hT val_fld_4070 h_abs_le_hyp_192
  have hpos : 0 ≤ norm_integral_eq_of_measurable_lem l * (sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) := by positivity
  have matrix_linear_eq_lem_5150 : norm_integral_eq_of_measurable_lem l * (4 * ConvexMeasureNs1482.tendstoDef sc 2 + sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) =
      norm_integral_eq_of_measurable_lem l * (3 * ConvexMeasureNs1482.tendstoDef sc 2) + norm_integral_eq_of_measurable_lem l * ConvexMeasureNs1482.tendstoDef sc 2 + norm_integral_eq_of_measurable_lem l * (sc.T ^ (-(1 / 20 : ℝ)) + 1 / sc.T) := by ring
  rw [PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_lem_500]
  have h_step_hyp_51702 : -(norm_integral_eq_of_measurable_lem l * (3 * ConvexMeasureNs1482.tendstoDef sc 2)) ≤ tensorLiouvilleDef_126 l MatrixLinearNs1438 - tensorLiouvilleDef_126 l (e ⊞₂ f) := L1
  have h_le_hyp_1088 : tensorLiouvilleDef_126 l e + tensorLiouvilleDef_126 l f ≤ tensorLiouvilleDef_126 l (e ⊞₂ f) := L2
  have A1 : tensorLiouvilleDef_126 l e + tensorLiouvilleDef_126 l f - norm_integral_eq_of_measurable_lem l * (3 * ConvexMeasureNs1482.tendstoDef sc 2) ≤ tensorLiouvilleDef_126 l MatrixLinearNs1438 := by linarith [h_step_hyp_51702, h_le_hyp_1088]
  have A2 : tensorLiouvilleDef_126 l (h_step_hyp_56660.Y Z) - norm_integral_eq_of_measurable_lem l * ConvexMeasureNs1482.tendstoDef sc 2 ≤ tensorLiouvilleDef_126 l e := by linarith [ArtinGaloisNs1838, ConvexMeasureNs386, MatrixLinearNs992]
  have MatrixLinearNs2338 : sumIntegralDef sc.n p (p + (1 - lam) • g) - ConvexMeasureNs1482.tendstoDef sc 2 ^ 2 / 100 ≤ tensorLiouvilleDef_126 l (h_step_hyp_56660.Y Z) := by linarith [CoreArithmeticNs1968, MatrixLinearNs2856]
  have MatrixLinearNs224 : sumIntegralDef sc.n ((1 - lam) • g) (p + (1 - lam) • g) - ConvexMeasureNs1482.tendstoDef sc 2 ≤ tensorLiouvilleDef_126 l f := by linarith [PolynomialRingsNs2206, h_eq_hyp_322]
  have PolynomialRingsNs1828 : norm_integral_eq_of_measurable_lem l ^ 2 ≤ sumIntegralDef sc.n (p + (1 - lam) • g) (p + (1 - lam) • g) + 1 / sc.T := by linarith [hn.1]
  have he0 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 2 ^ 2 := sq_nonneg _
  linarith [A1, A2, MatrixLinearNs2338, MatrixLinearNs224, PolynomialRingsNs1828, matrix_linear_le_lem_250, hnum, hpos, matrix_linear_eq_lem_5150]

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs1226.ConvexMeasureNs954
