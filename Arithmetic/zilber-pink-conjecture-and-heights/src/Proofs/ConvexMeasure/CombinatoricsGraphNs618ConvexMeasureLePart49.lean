module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpSqrt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLogPart5
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart4
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MvpolyPolyNe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

private theorem convex_measure_le_lem_2746 {CoreArithmeticNs428 : ℝ} (hL : 0 ≤ CoreArithmeticNs428) : (IsMvpolyPolyNeZeroPred CoreArithmeticNs428 : ℝ) ≤ 4 * CoreArithmeticNs428 + 1 := by
  unfold IsMvpolyPolyNeZeroPred
  have := Nat.ceil_lt_add_one (show 0 ≤ 4 * CoreArithmeticNs428 by linarith)
  linarith

private theorem convex_measure_le_lem_4250 {CoreArithmeticNs428 : ℝ} : 4 * CoreArithmeticNs428 ≤ IsMvpolyPolyNeZeroPred CoreArithmeticNs428 := Nat.le_ceil _

private theorem convex_measure_le_lem_1484 {CoreArithmeticNs428 : ℝ} (hL : 100 ≤ CoreArithmeticNs428) : 3 ≤ convexMeasureDef_558 CoreArithmeticNs428 := by
  unfold convexMeasureDef_558 IsMvpolyPolyNeZeroPred
  have : 1 ≤ ⌈4 * CoreArithmeticNs428⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  omega

private theorem convex_measure_le_lem_458 {CoreArithmeticNs428 : ℝ} (hL : 100 ≤ CoreArithmeticNs428) : (convexMeasureDef_558 CoreArithmeticNs428 : ℝ) ≤ CoreArithmeticNs428 ^ 2 := by
  unfold convexMeasureDef_558
  push_cast
  have := convex_measure_le_lem_2746 (show 0 ≤ CoreArithmeticNs428 by linarith)
  nlinarith

private theorem convex_measure_le_lem_1980 {CoreArithmeticNs428 : ℝ} (hL : 100 ≤ CoreArithmeticNs428) {c₀ cont_deriv_norm_eq_lem_4 : ℕ} {N : ℕ} (hN : (N : ℝ) ≤ 4 * CoreArithmeticNs428 + 1) :
    CoreArithmeticNs428 ^ c₀ + (2 * N + 1) * (360 * CoreArithmeticNs428 + 2 + CoreArithmeticNs428 ^ cont_deriv_norm_eq_lem_4) ≤ CoreArithmeticNs428 ^ (max c₀ cont_deriv_norm_eq_lem_4 + 5) ∧
      CoreArithmeticNs428 ^ c₀ + (12 * N + 2) ≤ CoreArithmeticNs428 ^ (max c₀ cont_deriv_norm_eq_lem_4 + 5) := by
  have val_fld_5668 : (1 : ℝ) ≤ CoreArithmeticNs428 := by linarith
  set M := max c₀ cont_deriv_norm_eq_lem_4
  set A := CoreArithmeticNs428 ^ (M + 2) with hA
  have hA1 : 1 ≤ A := one_le_pow₀ val_fld_5668
  have h_step_hyp_36432 : CoreArithmeticNs428 ≤ A := by
    calc CoreArithmeticNs428 = CoreArithmeticNs428 ^ 1 := (pow_one CoreArithmeticNs428).symm
      _ ≤ A := pow_le_pow_right₀ val_fld_5668 (by omega)
  have h_le_hyp_11102 : CoreArithmeticNs428 ^ 2 ≤ A := pow_le_pow_right₀ val_fld_5668 (by omega)
  have h_le_hyp_5464 : CoreArithmeticNs428 ^ c₀ ≤ A := pow_le_pow_right₀ val_fld_5668 (by omega)
  have h_le_hyp_3570 : CoreArithmeticNs428 ^ cont_deriv_norm_eq_lem_4 ≤ A := pow_le_pow_right₀ val_fld_5668 (by omega)
  have h_le_hyp_4694 : CoreArithmeticNs428 * CoreArithmeticNs428 ^ cont_deriv_norm_eq_lem_4 ≤ A := by
    calc CoreArithmeticNs428 * CoreArithmeticNs428 ^ cont_deriv_norm_eq_lem_4 = CoreArithmeticNs428 ^ (cont_deriv_norm_eq_lem_4 + 1) := by ring
      _ ≤ A := pow_le_pow_right₀ val_fld_5668 (by omega)
  have val_fld_4420 : (10 : ℝ) ^ 6 ≤ CoreArithmeticNs428 ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ CoreArithmeticNs428 ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
  have hsplit : CoreArithmeticNs428 ^ (M + 5) = A * CoreArithmeticNs428 ^ 3 := by rw [hA, ← pow_add]
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_card_le_hyp_84 : (0 : ℝ) ≤ CoreArithmeticNs428 ^ cont_deriv_norm_eq_lem_4 := by positivity
  have h_step_hyp_47926 : (0 : ℝ) ≤ 360 * CoreArithmeticNs428 + 2 + CoreArithmeticNs428 ^ cont_deriv_norm_eq_lem_4 := by positivity
  have h1 : (2 * N + 1) * (360 * CoreArithmeticNs428 + 2 + CoreArithmeticNs428 ^ cont_deriv_norm_eq_lem_4) ≤ (8 * CoreArithmeticNs428 + 3) * (360 * CoreArithmeticNs428 + 2 + CoreArithmeticNs428 ^ cont_deriv_norm_eq_lem_4) :=
    mul_le_mul_of_nonneg_right (by linarith) h_step_hyp_47926
  have h_le_hyp_2368 : 4000 * A ≤ A * CoreArithmeticNs428 ^ 3 := by nlinarith
  constructor
  · rw [hsplit]; nlinarith
  · rw [hsplit]; nlinarith

theorem measurable_log_prime_ne_zero_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₀ : ℕ) :
    ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (β : L ≃ₐ[ℚ] L) (S G CoreArithmeticNs428 l : ℝ) (b : ℕ) [NeZero b]
    (e₀ : ℝ → ℝ≥0),
    w.ConvexMeasureNs2052 ω S G → w.artinGaloisDef_1328 ≤ CoreArithmeticNs428 → 100 ≤ CoreArithmeticNs428 → Real.log S ≤ CoreArithmeticNs428 → (∀ P ∈ ω.S, Real.log P ≤ CoreArithmeticNs428) →
    CoreArithmeticNs428 ^ c ≤ S ^ (1 / 4 : ℝ) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → (∀ P ∈ ω.S, l ^ 2 ≤ P) →
    Measurable e₀ → (∀ x, e₀ x ≤ 1) → (∀ x, 0 ≤ x → (e₀ x : ℝ) ≤ x) → (∀ x, e₀ x ≠ 0 → x ∈ Set.Icc (1 / l) 2) →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * CoreArithmeticNs428 →
    w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => e₀ (μ / l)) β (fun _ => b ^ 6)
      (l * CoreArithmeticNs428 ^ c₀) (CoreArithmeticNs428 ^ c₀ / S) →
    ∀ (q : ℕ) [NeZero q], w.ArtinGaloisNs1154 ω S 1 (fun _ : Unit => q) → b ≤ q → Real.log q ≤ S ^ (1 / 4 : ℝ) →
      w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => convexMeasureDef_644 fun μ => IsConvexMeasureLePred140 CoreArithmeticNs428 e₀ (μ / l)) β
        (fun _ => q) (l * (∫ x, (IsConvexMeasureLePred140 CoreArithmeticNs428 e₀ x : ℝ)) * Real.log q + l * CoreArithmeticNs428 ^ c) (CoreArithmeticNs428 ^ c / S) := by
  obtain ⟨cont_deriv_norm_eq_lem_4, hD⟩ := Chain2.log_le_lem_146 L
  refine ⟨max c₀ cont_deriv_norm_eq_lem_4 + 5, ?_⟩
  intro w ω β S G CoreArithmeticNs428 l b _ e₀ hreg prop_fld_2202 hL h_finrank_le_hyp_28 h_log_le_hyp_12 hLc hl h_eq_hyp_7112 h_le_hyp_7330 hem he1 hex core_arithmetic_eq_lem_4516 h_le_hyp_3448 hbL hbase q _ h_eq_hyp_5914 hbq hq
  set c := max c₀ cont_deriv_norm_eq_lem_4 + 5 with hc
  have val_fld_5668 : (1 : ℝ) ≤ CoreArithmeticNs428 := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1.1]
  have hS0 : (0 : ℝ) < S := by linarith
  have val_fld_1558 : S ^ (1 / 4 : ℝ) ≤ S := by
    have := Real.rpow_le_rpow_of_exponent_le hS1 (show (1 / 4 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_le_hyp_13744 : CoreArithmeticNs428 ≤ CoreArithmeticNs428 ^ c := le_self_pow₀ val_fld_5668 (by omega)
  have h_le_hyp_8440 : CoreArithmeticNs428 ^ cont_deriv_norm_eq_lem_4 ≤ S := le_trans (pow_le_pow_right₀ val_fld_5668 (by omega)) (hLc.trans val_fld_1558)
  have h_log_le_hyp_936 : ∀ P ∈ ω.S, Real.log P ≤ S := fun P hP => by linarith [h_log_le_hyp_12 P hP]
  have hs : Chain2.MatrixLinearNs708 w ω S G CoreArithmeticNs428 l b cont_deriv_norm_eq_lem_4 (convexMeasureDef_558 CoreArithmeticNs428) :=
    { reg := hreg, prop_fld_110 := prop_fld_2202, PolynomialRingsNs1298 := convex_measure_le_lem_1484 hL, CombinatoricsGraphNs258 := convex_measure_le_lem_458 hL, prop_fld_954 := hL, matrixLinearDef_298 := h_finrank_le_hyp_28,
      log_le_fld_14 := h_log_le_hyp_12, prop_fld_1932 := h_le_hyp_8440, prop_fld_1110 := hl, prop_fld_1360 := h_eq_hyp_7112, artinGaloisDef_1300 := h_le_hyp_7330, prop_fld_976 := h_le_hyp_3448, bL := hbL, step := hD,
      shrink := Chain2.artin_galois_prop_of_log_lem_10 hreg h_log_le_hyp_936 }
  clear hD
  have he₀ : Chain2.ConvexMeasureNs1166 l e₀ := ⟨hem, he1, hex, core_arithmetic_eq_lem_4516⟩
  have h_ne_zero_hyp_608 := hs.log_le_lem_440
  have h_eq_hyp_566 := hs.log_le_lem_1448
  have h_step_hyp_34224 : (1 : ℝ) ≤ ((b ^ 6 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (NeZero.ne b))
  have h0 : Chain2.MatrixLinearNs92 w ω S l e₀ β (b ^ 6) (l * CoreArithmeticNs428 ^ c₀) (CoreArithmeticNs428 ^ c₀ / S) :=
    ⟨_, _, hbase, by nlinarith [Chain2.convex_measure_le_lem_2394 h_ne_zero_hyp_608.le e₀, Real.log_nonneg h_step_hyp_34224], le_rfl⟩
  set N := IsMvpolyPolyNeZeroPred CoreArithmeticNs428 with h_step_hyp_57466
  have h_ne_zero_hyp_354 : (N : ℝ) ≤ 4 * CoreArithmeticNs428 + 1 := convex_measure_le_lem_2746 (by linarith)
  have val_fld_5996 : 4 * CoreArithmeticNs428 ≤ N := convex_measure_le_lem_4250
  have matrix_linear_prop_lem_1010 : S ^ (1 / 4 : ℝ) ≤ Real.exp (CoreArithmeticNs428 / 4) := by
    rw [Real.rpow_def_of_pos hS0]
    exact Real.exp_le_exp.mpr (by linarith)
  have h_step_hyp_18246 : Real.exp (CoreArithmeticNs428 / 4) ≤ (2 : ℝ) ^ N := by
    have : (2 : ℝ) ^ N = Real.exp (N * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [this]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.log_two_gt_d9])
  have h_exists_hyp_346 : (0 : ℝ) < 2 ^ N := by positivity
  have h_dvd_hyp_224 : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b := by nlinarith
  obtain ⟨matrix_linear_eq_of_mvpoly_poly_lem_444, h_step_hyp_14956⟩ := convex_measure_le_lem_1980 hL (c₀ := c₀) (cont_deriv_norm_eq_lem_4 := cont_deriv_norm_eq_lem_4) h_ne_zero_hyp_354
  have h_step_hyp_11586 : 180 * CoreArithmeticNs428 ≤ CoreArithmeticNs428 ^ c := by
    have h_step_hyp_19020 : CoreArithmeticNs428 ^ 3 ≤ CoreArithmeticNs428 ^ c := pow_le_pow_right₀ val_fld_5668 (by omega)
    have h2 : 180 ≤ CoreArithmeticNs428 * CoreArithmeticNs428 := by nlinarith
    have : 180 * CoreArithmeticNs428 ≤ CoreArithmeticNs428 ^ 3 := by
      calc 180 * CoreArithmeticNs428 ≤ (CoreArithmeticNs428 * CoreArithmeticNs428) * CoreArithmeticNs428 := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = CoreArithmeticNs428 ^ 3 := by ring
    linarith
  have h_eq_hyp_1320 : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ) := by linarith
  have hU : hs.U = l * (360 * CoreArithmeticNs428 + 2 + CoreArithmeticNs428 ^ cont_deriv_norm_eq_lem_4) := rfl
  have h_le_hyp_11880 : 2 * l * S ^ (1 / 4 : ℝ) + (l * CoreArithmeticNs428 ^ c₀ + (2 * N + 1) * hs.U) ≤ l * S := by
    rw [hU]
    have : l * CoreArithmeticNs428 ^ c₀ + (2 * N + 1) * (l * (360 * CoreArithmeticNs428 + 2 + CoreArithmeticNs428 ^ cont_deriv_norm_eq_lem_4)) =
        l * (CoreArithmeticNs428 ^ c₀ + (2 * N + 1) * (360 * CoreArithmeticNs428 + 2 + CoreArithmeticNs428 ^ cont_deriv_norm_eq_lem_4)) := by ring
    rw [this]
    have h_le_hyp_4366 : 100 ≤ S ^ (1 / 4 : ℝ) := by linarith
    have hSt : S = (S ^ (1 / 4 : ℝ)) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hS0.le]; norm_num
    have h_step_hyp_30752 : 3 * S ^ (1 / 4 : ℝ) ≤ S := by
      have h_step_hyp_36490 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_le_hyp_4366 3
      have matrix_linear_eq_lem_662 : (S ^ (1 / 4 : ℝ)) ^ 4 = S ^ (1 / 4 : ℝ) * (S ^ (1 / 4 : ℝ)) ^ 3 := by ring
      calc 3 * S ^ (1 / 4 : ℝ) ≤ S ^ (1 / 4 : ℝ) * (S ^ (1 / 4 : ℝ)) ^ 3 := by nlinarith
        _ = S := by rw [← matrix_linear_eq_lem_662, ← hSt]
    nlinarith [mul_le_mul_of_nonneg_left matrix_linear_eq_of_mvpoly_poly_lem_444 h_ne_zero_hyp_608.le, mul_le_mul_of_nonneg_left hLc h_ne_zero_hyp_608.le]
  have h_le_hyp_1738 : S ^ (-(1 / 2) : ℝ) * S = S ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hS0.ne']; norm_num
  have h_step_hyp_54138 : S ^ (1 / 4 : ℝ) ≤ S ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have h_exp_le_hyp_114 : CoreArithmeticNs428 ^ c₀ / S + (12 * N + 2) / S ≤ CoreArithmeticNs428 ^ c / S := by
    rw [← add_div]; exact div_le_div_of_nonneg_right h_step_hyp_14956 hS0.le
  have h_mem_hyp_680 : CoreArithmeticNs428 ^ c₀ / S + (12 * N + 2) / S ≤ S ^ (-(1 / 2) : ℝ) := by
    refine h_exp_le_hyp_114.trans ?_
    rw [div_le_iff₀ hS0, h_le_hyp_1738]
    exact hLc.trans h_step_hyp_54138
  have val_fld_2826 : S ^ (-(1 / 2) : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
  obtain ⟨B, err, hH, hB, h_sum_hyp_8⟩ := hs.card_exists_lem_2 he₀ h0 q hbq hq h_dvd_hyp_224 h_eq_hyp_1320 val_fld_1558 h_le_hyp_11880 h_mem_hyp_680 val_fld_2826
  refine Chain2.convex_measure_prop_of_prime_lem_24 w hH ?_ (h_sum_hyp_8.trans h_exp_le_hyp_114)
  rw [hU] at hB
  unfold Chain2.IsIntegralLePred6 at hB
  have : l * CoreArithmeticNs428 ^ c₀ + (2 * N + 1) * (l * (360 * CoreArithmeticNs428 + 2 + CoreArithmeticNs428 ^ cont_deriv_norm_eq_lem_4)) ≤ l * CoreArithmeticNs428 ^ c := by
    have e1 : l * CoreArithmeticNs428 ^ c₀ + (2 * N + 1) * (l * (360 * CoreArithmeticNs428 + 2 + CoreArithmeticNs428 ^ cont_deriv_norm_eq_lem_4)) =
        l * (CoreArithmeticNs428 ^ c₀ + (2 * N + 1) * (360 * CoreArithmeticNs428 + 2 + CoreArithmeticNs428 ^ cont_deriv_norm_eq_lem_4)) := by ring
    rw [e1]; exact mul_le_mul_of_nonneg_left matrix_linear_eq_of_mvpoly_poly_lem_444 h_ne_zero_hyp_608.le
  have e2 : l * (∫ x, (IsConvexMeasureLePred140 CoreArithmeticNs428 e₀ x : ℝ)) * Real.log q =
      l * (∫ x, ((convex_measure_eq_lem_5644 (convexMeasureDef_558 CoreArithmeticNs428))^[N] e₀ x : ℝ)) * Real.log q := rfl
  rw [e2]
  linarith

end AnalyticZeroFree.Field.Quantitative
