module
public import Proofs.ConvexMeasure.MatrixLinearNs28DegreesZmodStruct6
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.CoreArithmetic.CoreArithmeticNs3634ConeCoreArithmeticLePart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs562

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

theorem zmod_eq_lem_802 (q q' : ℕ) [NeZero q] [NeZero q'] :
    CoreArithmeticNs118 (fun a : ZMod q × ZMod q' => a.1 - ((a.2.val : ℕ) : ZMod q)) := by
  intro c
  let e : {a : ZMod q × ZMod q' // a.1 - ((a.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, hp⟩
        subst hp
        exact Subtype.ext (Prod.ext (by simp) rfl)
      right_inv := fun x => rfl }
  rw [(Nat.card_congr e).trans Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem convex_measure_le_lem_1044 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {dA d D' : ℝ} (h_sum_le_hyp_20 : dA ≤ 2 * ConvexMeasureNs1482.tendstoDef sc 2) (core_arithmetic_exists_lem_828 : 0 ≤ d)
    (h_step_hyp_608 : 0 ≤ D') (hD' : D' ≤ sc.T ^ (1 / 100 : ℝ))
    (hd : d ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 2 +
      4 * ConvexMeasureNs1482.tendstoDef sc 3 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 2) + 4 * ConvexMeasureNs1482.tendstoDef sc 3 ^ 2) :
    dA + d ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by
  have val_fld_2864 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le (by positivity) val_fld_2864
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) val_fld_2864
  set u : ℝ := sc.T ^ (1 / 8100 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow val_fld_5822 (by norm_num)
  have hu0 : 0 < u := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 8100) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1728.le]
    congr 1
    ring
  have h2 : ConvexMeasureNs1482.tendstoDef sc 2 = (u ^ 900)⁻¹ := by
    rw [← deriv_coeff_nat_deg_le_lem_6, ← Real.rpow_neg h_lt_hyp_1728.le]
    unfold ConvexMeasureNs1482.tendstoDef
    norm_num
  have h3 : ConvexMeasureNs1482.tendstoDef sc 3 = (u ^ 300)⁻¹ := by
    rw [← deriv_coeff_nat_deg_le_lem_6, ← Real.rpow_neg h_lt_hyp_1728.le]
    unfold ConvexMeasureNs1482.tendstoDef
    norm_num
  have h4 : ConvexMeasureNs1482.tendstoDef sc 4 = (u ^ 100)⁻¹ := by
    rw [← deriv_coeff_nat_deg_le_lem_6, ← Real.rpow_neg h_lt_hyp_1728.le]
    unfold ConvexMeasureNs1482.tendstoDef
    norm_num
  have h_le_hyp_11280 : sc.T ^ (1 / 100 : ℝ) = u ^ 81 := by
    rw [← deriv_coeff_nat_deg_le_lem_6]
    norm_num
  have h_step_hyp_98 : sc.T = u ^ 8100 := by
    rw [← deriv_coeff_nat_deg_le_lem_6]
    norm_num
  have core_arithmetic_eq_lem_23628 : (6 : ℝ) ≤ u ^ 9 := by
    by_contra hlt
    push_neg at hlt
    have e1 : (u ^ 9) ^ 900 ≤ 6 ^ 900 := pow_le_pow_left₀ (by positivity) hlt.le 900
    have matrix_linear_eq_lem_9940 : (6 : ℝ) ^ 900 < 10 ^ 5000 :=
      lt_of_lt_of_le (pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num))
        (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h_step_hyp_26376 : sc.T < sc.T :=
      calc sc.T = u ^ 8100 := h_step_hyp_98
        _ = (u ^ 9) ^ 900 := by rw [← pow_mul]
        _ ≤ 6 ^ 900 := e1
        _ < 10 ^ 5000 := matrix_linear_eq_lem_9940
        _ ≤ sc.T := val_fld_2864
    exact lt_irrefl _ h_step_hyp_26376
  set a : ℝ := (u ^ 109)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have matrix_linear_eq_lem_2406 : a ^ 2 = (u ^ 218)⁻¹ := by rw [ha, inv_pow, ← pow_mul]
  have hinv : ∀ m n : ℕ, n ≤ m → (u ^ m)⁻¹ ≤ (u ^ n)⁻¹ := fun m n hnm =>
    inv_anti₀ (pow_pos hu0 n) (pow_le_pow_right₀ hu1 hnm)
  have hsq : √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 2) ≤ 2 * u ^ 81 := by
    have val_fld_5152 : D' ^ 2 ≤ (u ^ 81) ^ 2 := pow_le_pow_left₀ h_step_hyp_608 (by rwa [h_le_hyp_11280] at hD') 2
    have hs1 : sc.T ^ (1 / 100 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 2 ≤ 1 := by
      rw [h_le_hyp_11280, h2, show u ^ 900 = u ^ 81 * u ^ 819 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity),
        one_mul]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hu1)
    have h_le_hyp_144 : 1 ≤ u ^ 81 := one_le_pow₀ hu1
    calc √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 2) ≤ √((2 * u ^ 81) ^ 2) := by
          apply Real.sqrt_le_sqrt
          nlinarith
      _ = 2 * u ^ 81 := Real.sqrt_sq (by positivity)
  have t1 : sc.T ^ (1 / 100 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 2 ≤ a ^ 2 := by
    rw [h_le_hyp_11280, h2, matrix_linear_eq_lem_2406, show u ^ 900 = u ^ 81 * u ^ 819 by ring, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (by positivity), one_mul]
    exact hinv 819 218 (by norm_num)
  have t2 : 4 * ConvexMeasureNs1482.tendstoDef sc 3 * √(D' ^ 2 + sc.T ^ (1 / 100 : ℝ) * ConvexMeasureNs1482.tendstoDef sc 2) ≤ 8 * a ^ 2 := by
    have e1 : ConvexMeasureNs1482.tendstoDef sc 3 * (2 * u ^ 81) = 2 * (u ^ 219)⁻¹ := by
      rw [h3, show u ^ 300 = u ^ 219 * u ^ 81 by ring, mul_inv]
      field_simp
    have e2 : (u ^ 219)⁻¹ ≤ a ^ 2 := by
      rw [matrix_linear_eq_lem_2406]
      exact hinv 219 218 (by norm_num)
    have matrix_linear_eq_lem_9940 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by rw [h3]; positivity
    have := mul_le_mul_of_nonneg_left hsq matrix_linear_eq_lem_9940
    nlinarith
  have matrix_linear_le_lem_2088 : 4 * ConvexMeasureNs1482.tendstoDef sc 3 ^ 2 ≤ 4 * a ^ 2 := by
    have e2 : ConvexMeasureNs1482.tendstoDef sc 3 ≤ a := by rw [h3, ha]; exact hinv 300 109 (by norm_num)
    have matrix_linear_eq_lem_9940 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 3 := by rw [h3]; positivity
    nlinarith
  have h_eq_hyp_7690 : d ≤ 4 * a := by
    have : d ^ 2 ≤ (4 * a) ^ 2 := by nlinarith
    exact (pow_le_pow_iff_left₀ core_arithmetic_exists_lem_828 (by positivity) two_ne_zero).mp this
  have h_step_hyp_22484 : dA ≤ 2 * a := by
    have : ConvexMeasureNs1482.tendstoDef sc 2 ≤ a := by rw [h2, ha]; exact hinv 900 109 (by norm_num)
    linarith
  have h_step_hyp_21606 : 6 * a ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by
    rw [h4, ha, show u ^ 109 = u ^ 100 * u ^ 9 by ring, mul_inv]
    have polynomial_rings_eq_lem_496 : 0 < (u ^ 9)⁻¹ := by positivity
    have hb : 6 * (u ^ 9)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact core_arithmetic_eq_lem_23628
    have hc0 : 0 < (u ^ 100)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb hc0.le]
  linarith

theorem convex_measure_le_lem_4228 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {D N : ℝ} (hD0 : 0 ≤ D)
    (hN : N ≤ 10 * sc.T ^ (1 / 2000 : ℝ) + D)
    (hD : D ^ 2 ≤ (2 * ConvexMeasureNs1482.tendstoDef sc 4 + ConvexMeasureNs1482.tendstoDef sc 2) * N + ConvexMeasureNs1482.tendstoDef sc 3) :
    D ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
  have val_fld_2864 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le (by positivity) val_fld_2864
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) val_fld_2864
  set u : ℝ := sc.T ^ (1 / 486000 : ℝ) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow val_fld_5822 (by norm_num)
  have hu0 : 0 < u := by linarith
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 486000) = u ^ k := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul h_lt_hyp_1728.le]
    congr 1
    ring
  have h2 : ConvexMeasureNs1482.tendstoDef sc 2 = (u ^ 54000)⁻¹ := by
    rw [← deriv_coeff_nat_deg_le_lem_6, ← Real.rpow_neg h_lt_hyp_1728.le]
    unfold ConvexMeasureNs1482.tendstoDef
    norm_num
  have h3 : ConvexMeasureNs1482.tendstoDef sc 3 = (u ^ 18000)⁻¹ := by
    rw [← deriv_coeff_nat_deg_le_lem_6, ← Real.rpow_neg h_lt_hyp_1728.le]
    unfold ConvexMeasureNs1482.tendstoDef
    norm_num
  have h4 : ConvexMeasureNs1482.tendstoDef sc 4 = (u ^ 6000)⁻¹ := by
    rw [← deriv_coeff_nat_deg_le_lem_6, ← Real.rpow_neg h_lt_hyp_1728.le]
    unfold ConvexMeasureNs1482.tendstoDef
    norm_num
  have h5 : ConvexMeasureNs1482.tendstoDef sc 5 = (u ^ 2000)⁻¹ := by
    rw [← deriv_coeff_nat_deg_le_lem_6, ← Real.rpow_neg h_lt_hyp_1728.le]
    unfold ConvexMeasureNs1482.tendstoDef
    norm_num
  have h_le_hyp_14224 : sc.T ^ (1 / 2000 : ℝ) = u ^ 243 := by
    rw [← deriv_coeff_nat_deg_le_lem_6]
    norm_num
  have h_step_hyp_98 : sc.T = u ^ 486000 := by
    rw [← deriv_coeff_nat_deg_le_lem_6]
    norm_num
  have h_le_hyp_9790 : (62 : ℝ) ≤ u ^ 1757 := by
    by_contra hlt
    push_neg at hlt
    have e1 : (u ^ 1757) ^ 277 ≤ 62 ^ 277 := pow_le_pow_left₀ (by positivity) hlt.le 277
    have e2 : u ^ 486000 ≤ (u ^ 1757) ^ 277 := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hu1 (by norm_num)
    have matrix_linear_eq_lem_9940 : (62 : ℝ) ^ 277 < 10 ^ 5000 :=
      calc (62 : ℝ) ^ 277 < 100 ^ 277 := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by norm_num)
        _ = 10 ^ 554 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h_step_hyp_26376 : sc.T < sc.T :=
      calc sc.T = u ^ 486000 := h_step_hyp_98
        _ ≤ (u ^ 1757) ^ 277 := e2
        _ ≤ 62 ^ 277 := e1
        _ < 10 ^ 5000 := matrix_linear_eq_lem_9940
        _ ≤ sc.T := val_fld_2864
    exact lt_irrefl _ h_step_hyp_26376
  have hinv : ∀ m n : ℕ, n ≤ m → (u ^ m)⁻¹ ≤ (u ^ n)⁻¹ := fun m n hnm =>
    inv_anti₀ (pow_pos hu0 n) (pow_le_pow_right₀ hu1 hnm)
  set e : ℝ := (u ^ 2000)⁻¹ with he
  set f : ℝ := (u ^ 5757)⁻¹ with hf
  have he0 : 0 < e := by positivity
  have core_arithmetic_eq_zero_lem_46 : 0 < f := by positivity
  have hef : e ^ 2 = u ^ 1757 * f := by
    rw [he, hf, inv_pow, ← pow_mul]
    field_simp
  have h_le_hyp_4100 : 62 * f ≤ e ^ 2 := by rw [hef]; nlinarith
  have polynomial_rings_lt_lem_106 : 2 * ConvexMeasureNs1482.tendstoDef sc 4 + ConvexMeasureNs1482.tendstoDef sc 2 ≤ 3 * (u ^ 6000)⁻¹ := by
    rw [h4, h2]
    linarith [hinv 54000 6000 (by norm_num)]
  have h_step_hyp_48838 : 6 * (u ^ 6000)⁻¹ ≤ e := by
    rw [he, show u ^ 6000 = u ^ 2000 * u ^ 4000 by ring, mul_inv]
    have h_le_hyp_9094 : (6 : ℝ) ≤ u ^ 4000 := le_trans (by norm_num) (le_trans h_le_hyp_9790 (pow_le_pow_right₀ hu1 (by norm_num)))
    have hb : 6 * (u ^ 4000)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      exact h_le_hyp_9094
    have hc0 : 0 < (u ^ 2000)⁻¹ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hb hc0.le]
  have h_eq_hyp_56 : (u ^ 6000)⁻¹ * u ^ 243 = f := by
    rw [hf, show u ^ 6000 = u ^ 5757 * u ^ 243 by ring, mul_inv]
    field_simp
  have h3f : ConvexMeasureNs1482.tendstoDef sc 3 ≤ f := by rw [h3, hf]; exact hinv 18000 5757 (by norm_num)
  have ha0 : 0 ≤ 2 * ConvexMeasureNs1482.tendstoDef sc 4 + ConvexMeasureNs1482.tendstoDef sc 2 := by
    rw [h4, h2]; positivity
  have h_le_hyp_9010 : 0 ≤ u ^ 243 := by positivity
  by_contra hlt
  push_neg at hlt
  have hN' : (2 * ConvexMeasureNs1482.tendstoDef sc 4 + ConvexMeasureNs1482.tendstoDef sc 2) * N ≤ e / 2 * D + 30 * f := by
    have linear_recurrence_eq_lem_486 : (2 * ConvexMeasureNs1482.tendstoDef sc 4 + ConvexMeasureNs1482.tendstoDef sc 2) * N ≤
        (2 * ConvexMeasureNs1482.tendstoDef sc 4 + ConvexMeasureNs1482.tendstoDef sc 2) * (10 * u ^ 243) + (2 * ConvexMeasureNs1482.tendstoDef sc 4 + ConvexMeasureNs1482.tendstoDef sc 2) * D := by
      rw [← h_le_hyp_14224, ← mul_add]
      exact mul_le_mul_of_nonneg_left hN ha0
    have linear_recurrence_eq_lem_500 : (2 * ConvexMeasureNs1482.tendstoDef sc 4 + ConvexMeasureNs1482.tendstoDef sc 2) * (10 * u ^ 243) ≤ 30 * f := by
      rw [← h_eq_hyp_56]
      nlinarith [mul_le_mul_of_nonneg_right polynomial_rings_lt_lem_106 h_le_hyp_9010]
    have linear_recurrence_eq_lem_320 : (2 * ConvexMeasureNs1482.tendstoDef sc 4 + ConvexMeasureNs1482.tendstoDef sc 2) * D ≤ e / 2 * D := by
      apply mul_le_mul_of_nonneg_right _ hD0
      linarith
    linarith
  have key : D * (D - e / 2) ≤ 31 * f := by nlinarith
  have low : e * (e / 2) < D * (D - e / 2) := by
    have : e / 2 < D - e / 2 := by linarith
    calc e * (e / 2) < D * (e / 2) := by nlinarith
      _ ≤ D * (D - e / 2) := by nlinarith
  nlinarith

theorem convex_measure_eq_lem_1294 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} (X : towerBound → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    absDef_484 X (K • z) = K • absDef_484 X z := by
  have hc := closed_abs_eq_lem_2 (X := w.A.M.F) X
  have hp := convex_measure_le_of_closed_lem hc.1 hc.2 z
  refine CoreArithmeticNs3634.core_arithmetic_eq_of_closed_lem_2 hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_1146]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [convex_measure_eq_lem_6884, convex_measure_le_lem_1476, show absDef_484 X z = CoreArithmeticNs176.proj {y | ConvexMeasureConeNs2 X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

theorem convex_measure_le_lem_2188 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (c : ℝ≥0) (A B L v : w.A.M.F) (e : ℝ)
    (h : tensorLiouvilleDef_126 (A ⊞₂ B) v ≤ tensorLiouvilleDef_126 L v + e * norm_integral_eq_of_measurable_lem v) : tensorLiouvilleDef_126 (c • A ⊞₂ c • B) v ≤ tensorLiouvilleDef_126 (c • L) v + (c : ℝ) * e * norm_integral_eq_of_measurable_lem v := by
  rw [← CoreArithmeticNs3666.convex_measure_eq_lem_5054, CoreArithmeticNs3666.convex_measure_eq_lem_1146, CoreArithmeticNs3666.convex_measure_eq_lem_1146]
  have := mul_le_mul_of_nonneg_left h c.2
  calc (c : ℝ) * tensorLiouvilleDef_126 (A ⊞₂ B) v ≤ (c : ℝ) * (tensorLiouvilleDef_126 L v + e * norm_integral_eq_of_measurable_lem v) := this
    _ = (c : ℝ) * tensorLiouvilleDef_126 L v + (c : ℝ) * e * norm_integral_eq_of_measurable_lem v := by ring

theorem convex_measure_le_lem_262 {w : AnalyticZeroFree.CombinatoricsGraphNs232} (c : ℝ≥0) (Q L : w.A.M.F) (d : ℝ)
    (h : norm_integral_eq_of_measurable_lem L ^ 2 - d ≤ tensorLiouvilleDef_126 Q L) : norm_integral_eq_of_measurable_lem (c • L) ^ 2 - (c : ℝ) ^ 2 * d ≤ tensorLiouvilleDef_126 (c • Q) (c • L) := by
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_6884, CoreArithmeticNs3666.convex_measure_le_lem_1476]
  have := mul_le_mul_of_nonneg_left h (sq_nonneg (c : ℝ))
  calc ((c : ℝ) * norm_integral_eq_of_measurable_lem L) ^ 2 - (c : ℝ) ^ 2 * d = (c : ℝ) ^ 2 * (norm_integral_eq_of_measurable_lem L ^ 2 - d) := by ring
    _ ≤ (c : ℝ) ^ 2 * tensorLiouvilleDef_126 Q L := this
    _ = (c : ℝ) * (c : ℝ) * tensorLiouvilleDef_126 Q L := by ring

end ArtinDedekindLSeries.MatrixLinearNs28.ConvexMeasureNs562
