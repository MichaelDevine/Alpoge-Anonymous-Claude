module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs872ConvexMeasureEq
public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasureLog
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureLogPart2
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs2154ConvexMeasure376

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1868

theorem convex_measure_le_lem_1492 {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) {N : ℕ} (hN : N ≠ 0) (h : a ^ N ≤ T) :
    a ≤ T ^ (1 / (N : ℝ)) := by
  rw [← pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hT _) hN, ← Real.rpow_natCast (T ^ (1 / (N : ℝ))),
    ← Real.rpow_mul hT, one_div_mul_cancel (Nat.cast_ne_zero.2 hN), Real.rpow_one]
  exact h

theorem sqrt_le_lem_18 {n D : ℝ} (hn : 1 ≤ n) (hD : 0 ≤ D) : Real.sqrt (n * D ^ 2) ≤ n * D := by
  have h0 : 0 ≤ n * D ^ 2 * (n - 1) := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg D)) (by linarith)
  calc Real.sqrt (n * D ^ 2) ≤ Real.sqrt ((n * D) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = n * D := Real.sqrt_sq (mul_nonneg (by linarith) hD)

theorem convex_measure_le_lem_1446 {T r : ℝ} (hT : 1 ≤ T) (hr : 0 ≤ r) (hx : r + 100 ≤ T ^ (1 / 1000 : ℝ)) :
    18 * (r + 1) ^ 2 * T ^ (-(1 / 3 : ℝ)) ≤ T ^ (-(1 / 243 : ℝ)) := by
  have val_fld_2864 : 0 < T := by linarith
  have hx3 : (T ^ (1 / 1000 : ℝ)) ^ 3 = T ^ (3 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast (T ^ (1 / 1000 : ℝ)) 3, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have hle : 18 * (r + 1) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 3 := by
    have h1 : (r + 1) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc 18 * (r + 1) ^ 2 ≤ T ^ (1 / 1000 : ℝ) * (T ^ (1 / 1000 : ℝ)) ^ 2 :=
          mul_le_mul (by linarith) h1 (by positivity) (by linarith)
      _ = (T ^ (1 / 1000 : ℝ)) ^ 3 := by ring
  calc 18 * (r + 1) ^ 2 * T ^ (-(1 / 3 : ℝ)) ≤ (T ^ (1 / 1000 : ℝ)) ^ 3 * T ^ (-(1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg val_fld_2864.le _)
    _ = T ^ ((3 / 1000 : ℝ) + -(1 / 3 : ℝ)) := by rw [hx3, ← Real.rpow_add val_fld_2864]
    _ ≤ T ^ (-(1 / 243 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem convex_measure_le_lem_818 {T β ϖ : ℝ} (hT : 1 ≤ T) (hx : 100 ≤ T ^ (1 / 1000 : ℝ)) (hβ : T ≤ β) (hϖ : 2 / 5 * β ≤ ϖ) :
    3 * (4 * (2 * T ^ (-(1 / 243 : ℝ))) + 20 * T ^ (-(1 / 243 : ℝ)) + 100 / ϖ) ≤ 20 * T ^ (-(1 / 729 : ℝ)) := by
  have val_fld_2864 : 0 < T := by linarith
  have h5 : 0 ≤ T ^ (-(1 / 243 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
  have core_arithmetic_eq_lem_23628 : 0 ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_nonneg val_fld_2864.le _
  have h1 : 84 * T ^ (-(1 / 243 : ℝ)) ≤ T ^ (-(1 / 729 : ℝ)) := by
    calc 84 * T ^ (-(1 / 243 : ℝ)) ≤ T ^ (1 / 1000 : ℝ) * T ^ (-(1 / 243 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) h5
      _ = T ^ ((1 / 1000 : ℝ) + -(1 / 243 : ℝ)) := (Real.rpow_add val_fld_2864 _ _).symm
      _ ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have h_ne_zero_hyp_1776 : 0 < ϖ := by linarith
  have h2 : 3 * (100 / ϖ) ≤ 750 / T := by
    rw [← mul_div_assoc, div_le_div_iff₀ h_ne_zero_hyp_1776 val_fld_2864]
    linarith
  have h3 : 750 / T ≤ T ^ (-(1 / 729 : ℝ)) := by
    have hxx : T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ) = T ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_add val_fld_2864]
      norm_num
    calc 750 / T ≤ T ^ (2 / 1000 : ℝ) / T := by
          rw [div_le_div_iff_of_pos_right val_fld_2864, ← hxx]
          nlinarith
      _ = T ^ ((2 / 1000 : ℝ) - 1) := (Real.rpow_sub_one val_fld_2864.ne' _).symm
      _ ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  generalize 100 / ϖ = A at h2 ⊢
  generalize 750 / T = B at h2 h3
  linarith

end ArtinDedekindLSeries.Full.ConvexMeasureNs1868

namespace ArtinDedekindLSeries.Full.ConvexMeasureNs872
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52

set_option maxHeartbeats 800000 in
theorem convex_measure_prop_of_log_lem_88 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {r : ℕ}
    (hx : (r : ℝ) + 100 ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q Q' q q' : ℕ} [NeZero Q] [NeZero Q'] [NeZero q] [NeZero q']
    (h_le_hyp_14434 : (q' : ℝ) * sc.T ^ 10 ≤ Q') (h_step_hyp_4534 : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_step_hyp_25678 : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q)
    (h_log_hyp_64 : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (hab : ∀ α m μ, g' α m μ ≤ a m μ)
    (MatrixLinearNs1768 : ∀ α, w.ConvexMeasureNs1206 sc Q (g' α)) (J : w.ConvexMeasureNs1206 sc q a) (v : Node2) (core_arithmetic_eq_lem_15176 : ∀ u : ℤ, v = some u → |u| ≤ 2) :
    Le IsZmodZmodEqPred20 (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (r + 1) => Q') v 0 (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => Q) 0 MatrixLinearNs1768))
      (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (r + 1) => q') v 0 (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => q) 0 fun _ => J))
      (2 * ConvexMeasureNs1482.tendstoDef sc 5) := by
  classical
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : 0 < sc.T := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = r + 1 := by simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hcard]; linarith
  have h_log_le_hyp_76 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have h_log_le_hyp_762 : 0 ≤ Real.log (Q' : ℝ) := Real.log_natCast_nonneg Q'
  have val_fld_1524 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have hQq : (q : ℝ) * sc.T ^ 4 ≤ Q := le_trans (mul_le_mul_of_nonneg_left val_fld_1524 (Nat.cast_nonneg _)) h_step_hyp_4534
  have h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_step_hyp_16180 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hxx : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ ((1 / 1000 : ℝ) + 1 / 1000) :=
          (Real.rpow_add val_fld_2864 _ _).symm
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_hyp_2420 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 1 := Real.rpow_nonneg val_fld_2864.le _
  have he1 : ConvexMeasureNs1482.tendstoDef sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [ConvexMeasureNs1482.tendstoDef]; norm_num
  have h_le_hyp_5278 : ConvexMeasureNs1482.tendstoDef sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by rw [ConvexMeasureNs1482.tendstoDef]; norm_num
  have hc : ∀ α : Unit × Fin (r + 1), ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0 : ℝ≥0) : ℝ) ≤ r := fun α => by
    simp only [add_zero, NNReal.coe_natCast]
    exact_mod_cast Nat.sub_le _ _
  have h1 : ∀ α : Unit × Fin (r + 1), Le (ConvexMeasureNs1482.zmodZmodDef_162 Q q)
      (ConvexMeasureNs1988.smul ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0)) (MatrixLinearNs1768 α).toArtinGaloisNs814.toConvexMeasureNs1988)
      (ConvexMeasureNs1988.smul ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0)) J.toArtinGaloisNs814.toConvexMeasureNs1988) (r * ConvexMeasureNs1482.tendstoDef sc 1) := fun α =>
    PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (PolynomialRingsNs52.convex_measure_eq_lem_1682 (ConvexMeasureNs1482.convex_measure_prop_of_log_lem_46 (hab α) (MatrixLinearNs1768 α) J hQq hT h_step_hyp_55370) _)
      (mul_le_mul_of_nonneg_right (hc α) h_step_hyp_2420)
  have hpi : Le IsZmodZmodEqPred20 (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => Q) 0 MatrixLinearNs1768) (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => q) 0 fun _ => J)
      (Real.sqrt (∑ _α : Unit × Fin (r + 1), ((r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1) ^ 2)) := PolynomialRingsNs52.sqrt_sum_eq_lem h1
  have hsq : Real.sqrt (∑ _α : Unit × Fin (r + 1), ((r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1) ^ 2) ≤ (r + 1) * (r * ConvexMeasureNs1482.tendstoDef sc 1) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    exact ConvexMeasureNs1868.sqrt_le_lem_18 (by linarith) (mul_nonneg hr0 h_step_hyp_2420)
  have absDef_164 := card_prop_of_log_lem hT (Φ := Unit) (r := r) 0 hnm (Q := fun _ => Q) (fun _ => h_step_hyp_55370) MatrixLinearNs1768
    (S := (r + 1) * Real.log Q) (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard])
  have hS : Real.log (∏ _α : Unit × Fin (r + 1), (Q : ℝ)) ≤ (r + 1) * Real.log Q := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
  have diff_on_diff_exists_lem_8 : Real.log (∏ _α : Unit × Fin (r + 1), (Q' : ℝ)) + Real.log (∏ _α : Unit × Fin (r + 1), (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Real.log_pow, Real.log_pow, hcard]
    have h2 : ((r : ℝ) + 1) * (Real.log Q + Real.log Q') ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul (by linarith) h_log_hyp_64 (by linarith) (Real.rpow_nonneg val_fld_2864.le _)
    have h3 : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_add val_fld_2864]
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    linarith
  have hq : ∀ _α _β : Unit × Fin (r + 1), (3 : ℝ) ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 4 ≤ q := fun _ _ => by
    have h0 : (0 : ℝ) ≤ (q' : ℝ) * 3 ^ r * (r + 1) := by positivity
    calc (3 : ℝ) ^ r * (r + 1) * q' * sc.T ^ 4 = ((q' : ℝ) * 3 ^ r * (r + 1)) * sc.T ^ 4 := by ring
      _ ≤ ((q' : ℝ) * 3 ^ r * (r + 1)) * sc.T ^ 10 := mul_le_mul_of_nonneg_left val_fld_1524 h0
      _ ≤ q := h_step_hyp_25678
  have h_step_hyp_1538 := CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_24 (Q := fun _ => Q) (q := fun _ => q) (Q' := fun _ => Q') (q' := fun _ => q')
    hT v core_arithmetic_eq_lem_15176 0 (by simp only [NNReal.coe_zero, add_zero]; linarith) _ _ (PolynomialRingsNs52.polynomial_rings_prop_lem_1776 hpi hsq) absDef_164 hS
    (fun _ => le_trans (mul_le_mul_of_nonneg_left val_fld_1524 (Nat.cast_nonneg _)) h_le_hyp_14434) hq diff_on_diff_exists_lem_8 hnm
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h_step_hyp_1538 ?_
  have h_le_hyp_13786 : ((r : ℝ) + 1) * Real.log Q ≤ sc.T := by
    have : ((r : ℝ) + 1) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul (by linarith) h_step_hyp_55370 h_log_le_hyp_76 (Real.rpow_nonneg val_fld_2864.le _)
    linarith
  have hk : artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) (((r : ℝ) + 1) * Real.log Q) ≤ 2 * ConvexMeasureNs1482.tendstoDef sc 1 := by
    rw [he1]
    unfold artinGaloisDef_72
    have ha : (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_mul val_fld_2864.le]
      exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have hb : sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q) ≤ sc.T ^ (-(2 / 3 : ℝ)) := by
      calc sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q) ≤ sc.T ^ (-3 : ℝ) * sc.T :=
            mul_le_mul_of_nonneg_left h_le_hyp_13786 (Real.rpow_nonneg val_fld_2864.le _)
        _ = sc.T ^ ((-3 : ℝ) + 1) := by rw [Real.rpow_add val_fld_2864, Real.rpow_one]
        _ ≤ sc.T ^ (-(2 / 3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have h_step_hyp_56404 : (2 * sc.T ^ (-(1 / 3 : ℝ))) ^ 2 = 4 * sc.T ^ (-(2 / 3 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (sc.T ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul val_fld_2864.le]
      norm_num
    have h2n : 0 ≤ 2 * sc.T ^ (-(1 / 3 : ℝ)) := mul_nonneg (by norm_num) (Real.rpow_nonneg val_fld_2864.le _)
    calc Real.sqrt (3 * (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q))
        ≤ Real.sqrt ((2 * sc.T ^ (-(1 / 3 : ℝ))) ^ 2) := Real.sqrt_le_sqrt (by rw [h_step_hyp_56404]; linarith)
      _ = 2 * sc.T ^ (-(1 / 3 : ℝ)) := Real.sqrt_sq h2n
  have mvpoly_poly_supp_mem_lem_114 : Real.sqrt (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ r + 1 := by
    rw [hcard]
    calc Real.sqrt ((r : ℝ) + 1) ≤ Real.sqrt (((r : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = r + 1 := Real.sqrt_sq (by linarith)
  have a3 := ConvexMeasureNs1868.convex_measure_le_lem_1446 val_fld_5822 hr0 hx
  rw [← he1, ← h_le_hyp_5278] at a3
  simp only [NNReal.coe_zero, add_zero]
  have a1 : (r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤
      r * ConvexMeasureNs1482.tendstoDef sc 1 * (r + 1) := mul_le_mul_of_nonneg_left mvpoly_poly_supp_mem_lem_114 (mul_nonneg hr0 h_step_hyp_2420)
  have a2 : 8 * (r : ℝ) * artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) (((r : ℝ) + 1) * Real.log Q) ≤ 8 * r * (2 * ConvexMeasureNs1482.tendstoDef sc 1) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  nlinarith [mul_nonneg (mul_nonneg hr0 hr0) h_step_hyp_2420, mul_nonneg hr0 h_step_hyp_2420]

end ArtinDedekindLSeries.Full.ConvexMeasureNs872

namespace ArtinDedekindLSeries.Full
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

set_option maxHeartbeats 800000 in
theorem convex_measure_ne_zero_of_log_exp_lem : ∃ c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ r → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.absDef_114 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q Q' q q' : ℕ) [NeZero Q] [NeZero Q'] [NeZero q] [NeZero q'], (q' : ℝ) * sc.T ^ 10 ≤ Q' → (q : ℝ) * sc.T ^ 10 ≤ Q →
      (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) →
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ (J₁ : ∀ α, w.ConvexMeasureNs1206 sc Q (IsConvexMeasureLtPred32 g f r k α)) (MatrixLinearNs476 : ∀ α, w.ConvexMeasureNs1206 sc Q (IsZmodLtPred12 g f r m α))
      (J : w.ConvexMeasureNs1206 sc q (IsSumLtPred18 g f)),
      Le IsZmodZmodEqPred20 (zmodDef_282 r k m J₁ MatrixLinearNs476 Q' ϖ R) (zmodDef_10 r 0 J q' ϖ R) (20 * ConvexMeasureNs1482.tendstoDef sc 6) := by
  refine ⟨2000, ?_⟩
  intro w sc g h_step_hyp_6722 h_step_hyp_1326 hT h_step_hyp_29584 Θ r m k h_step_hyp_8284 h_step_hyp_17616 h_step_hyp_50466 h_le_hyp_2382 hΘ h_eq_hyp_7168 h_step_hyp_23982 h_step_hyp_28528 h_step_hyp_28678 ϖ i₀ h_step_hyp_1730 hϖ f _hf h_step_hyp_30522 R hR
    h_step_hyp_13726 Q Q' q q' _ _ _ _ h_le_hyp_14434 h_step_hyp_4534 h_step_hyp_3710 h_step_hyp_25678 h_log_hyp_64 h_log_hyp_70 hτ J₁ MatrixLinearNs476 J
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : 0 < sc.T := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_le_hyp_2356 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := ConvexMeasureNs1868.convex_measure_le_lem_1492 (pow_nonneg (by linarith : (0 : ℝ) ≤ Θ) 2) val_fld_2864.le (N := 1000) (by norm_num)
      (by rw [← pow_mul]; exact h_eq_hyp_7168)
    simpa using h
  have hx : (r : ℝ) + 100 ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  obtain ⟨-, hW⟩ := h_step_hyp_6722
  unfold ArtinGaloisNs1314 at hW
  obtain ⟨-, -, h_step_hyp_55652, -⟩ := hW
  have hβ : sc.T ≤ g.β := le_trans (le_self_pow₀ val_fld_5822 (by norm_num)) h_step_hyp_55652
  have h_ne_zero_hyp_1776 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i₀) g.val_fld_6058.le)
    nlinarith [g.val_fld_5168]
  have h_lt_hyp_452 : (0 : ℝ) < ϖ := by linarith [g.val_fld_5168]
  have h_lt_hyp_78 : (0 : ℝ≥0) < ϖ := NNReal.coe_pos.1 h_lt_hyp_452
  have h_eq_hyp_8782 : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := (le_div_iff₀ h_lt_hyp_452).2 (by linarith)
  have h_norm_le_hyp_102 : (q' : ℝ) ≤ Q' := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ val_fld_5822)) h_le_hyp_14434
  have h_le_hyp_388 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' := le_trans hτ (mul_le_mul_of_nonneg_left h_norm_le_hyp_102 sc.core_arithmetic_lt_lem_244.le)
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by simp; linarith
  have h_step_hyp_22396 : ∀ v : Node2, ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) ≤ 4 := fun v => by cases v <;> norm_num [mvpolyPolyDef_574]
  have h0 : ∀ v : Node2, zmodAbsDef 0 v = 0 := fun v => by cases v <;> simp [zmodAbsDef]
  have h_le_hyp_5278 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := Real.rpow_nonneg val_fld_2864.le _
  have hE : ∀ v : Node2, (∀ u : ℤ, v = some u → |u| ≤ 2) → ∀ {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0},
      (∀ α m μ, g' α m μ ≤ IsSumLtPred18 g f m μ) → ∀ MatrixLinearNs1768 : ∀ α, w.ConvexMeasureNs1206 sc Q (g' α),
      Le IsZmodZmodEqPred20 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (r + 1) => Q') v 0 (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => Q) 0 MatrixLinearNs1768)))
        (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (r + 1) => q') v (zmodAbsDef 0 v)
          (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => q) (zmodAbsDef 0 v) fun _ => J))) (4 * (2 * ConvexMeasureNs1482.tendstoDef sc 5)) := by
    intro v core_arithmetic_eq_lem_15176 g' hab MatrixLinearNs1768
    rw [h0 v]
    refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (PolynomialRingsNs52.convex_measure_eq_lem_1682 (ConvexMeasureNs872.convex_measure_prop_of_log_lem_88 hT hx h_le_hyp_14434 h_step_hyp_4534 h_step_hyp_25678 h_log_hyp_64 hab MatrixLinearNs1768 J v core_arithmetic_eq_lem_15176) _) ?_
    exact mul_le_mul_of_nonneg_right (h_step_hyp_22396 v) (by linarith)
  have hIs : ∀ v : Node2, (∀ u : ℤ, v = some u → |u| ≤ 2) → ∀ {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
      (MatrixLinearNs1768 : ∀ α, w.ConvexMeasureNs1206 sc Q (g' α)),
      PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (r + 1) => Q') v 0 (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => Q) 0 MatrixLinearNs1768)))
        ((R : ℝ) / (ϖ : ℝ)) (ConvexMeasureNs1482.tendstoDef sc 5) := by
    intro v core_arithmetic_eq_lem_15176 g' MatrixLinearNs1768
    refine CutOutInWeight.ConvexMeasureNs2154.convex_measure_prop_lem_376 (CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_26 (Q' := fun _ => Q') hT v core_arithmetic_eq_lem_15176 0 (mvpolyPolyDef_574 v) ?_ MatrixLinearNs1768 (fun _ => h_le_hyp_388)
      (fun _ => h_log_hyp_64) hnm) h_eq_hyp_8782
    have := h_step_hyp_22396 v
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have h_step_hyp_3804 : ∀ v : Node2, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : Unit × Fin (r + 1) => q') v (zmodAbsDef 0 v)
          (CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ => q) (zmodAbsDef 0 v) fun _ => J))) ((R : ℝ) / (ϖ : ℝ)) (ConvexMeasureNs1482.tendstoDef sc 5) := by
    intro v core_arithmetic_eq_lem_15176
    rw [h0 v]
    refine CutOutInWeight.ConvexMeasureNs2154.convex_measure_prop_lem_376 (CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_26 (Q' := fun _ => q') hT v core_arithmetic_eq_lem_15176 0 (mvpolyPolyDef_574 v) ?_ (fun _ => J)
      (fun _ => hτ) (fun _ => h_log_hyp_70) hnm) h_eq_hyp_8782
    have := h_step_hyp_22396 v
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ α m' μ, IsConvexMeasureLtPred32 g f r k α m' μ ≤ IsSumLtPred18 g f m' μ := fun α m' μ => by
    unfold IsConvexMeasureLtPred32; split_ifs <;> simp
  have h_step_hyp_34514 : ∀ α m' μ, IsZmodLtPred12 g f r m α m' μ ≤ IsSumLtPred18 g f m' μ := fun α m' μ => by
    unfold IsZmodLtPred12; split_ifs <;> simp
  have matrix_linear_eq_zero_lem_508 : ∀ u : ℤ, (some (-2) : Node2) = some u → |u| ≤ 2 := fun u hu => by
    obtain rfl := Option.some.inj hu; norm_num
  have hm1 : ∀ u : ℤ, (some (-1) : Node2) = some u → |u| ≤ 2 := fun u hu => by
    obtain rfl := Option.some.inj hu; norm_num
  have hinf : ∀ u : ℤ, (none : Node2) = some u → |u| ≤ 2 := fun u hu => by simp at hu
  have matrix_linear_exists_lem_288 : PolynomialRingsNs52.IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  unfold zmodDef_282 zmodDef_10 convexMeasureDef_876
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 (PolynomialRingsNs52.convex_measure_eq_lem_1682 (PolynomialRingsNs52.convex_measure_prop_of_inj_lem_18 inj_eq_lem_582 matrix_linear_exists_lem_288 (by norm_num) h_lt_hyp_78 (δ := 4 * (2 * ConvexMeasureNs1482.tendstoDef sc 5))
    (o := ConvexMeasureNs1482.tendstoDef sc 5) ?_ ?_ ?_) 3) ?_
  · intro i
    fin_cases i
    · exact hE none hinf h_step_hyp_34514 MatrixLinearNs476
    · exact hE (some (-2)) matrix_linear_eq_zero_lem_508 polynomial_rings_le_of_mvpoly_poly_lem_152 J₁
    · exact hE (some (-1)) hm1 polynomial_rings_le_of_mvpoly_poly_lem_152 J₁
  · intro i
    fin_cases i
    · exact hIs none hinf MatrixLinearNs476
    · exact hIs (some (-2)) matrix_linear_eq_zero_lem_508 J₁
    · exact hIs (some (-1)) hm1 J₁
  · intro i
    fin_cases i
    · exact h_step_hyp_3804 none hinf
    · exact h_step_hyp_3804 (some (-2)) matrix_linear_eq_zero_lem_508
    · exact h_step_hyp_3804 (some (-1)) hm1
  · have hF := ConvexMeasureNs1868.convex_measure_le_lem_818 val_fld_5822 (by linarith) hβ h_ne_zero_hyp_1776
    have h_step_hyp_31998 : ConvexMeasureNs1482.tendstoDef sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by rw [ConvexMeasureNs1482.tendstoDef]; norm_num
    have h_exp_le_hyp_26 : ConvexMeasureNs1482.tendstoDef sc 6 = sc.T ^ (-(1 / 729 : ℝ)) := by rw [ConvexMeasureNs1482.tendstoDef]; norm_num
    rw [← h_step_hyp_31998, ← h_exp_le_hyp_26] at hF
    push_cast
    linarith

end ArtinDedekindLSeries.Full

