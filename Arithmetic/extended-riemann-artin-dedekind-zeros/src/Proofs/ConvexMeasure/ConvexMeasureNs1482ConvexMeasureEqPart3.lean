module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.ConvexMeasureNs960ConvexMeasureExp
public import Proofs.ConvexMeasure.AnalyticZeroFreeAbsLeZmod
public import Proofs.CoreArithmetic.AnalyticZeroFreeLogAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs2150CombinatoricsGraphAbs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364}

theorem convex_measure_eq_of_log_lem_16 (hT : IsTendstoEqPred20 sc) {q : ℕ} [NeZero q] (h_step_hyp_43328 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ)) {a : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc q a) : ∃ ζ : ZmodLogZmodStruct w sc q a, ζ.toConvexMeasureNs1988 = J.toArtinGaloisNs814.toConvexMeasureNs1988 ∧ AbsZmodStruct2 ζ := by
  obtain ⟨-, -, h_le_hyp_14096⟩ := hT
  have h_le_hyp_13692 := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = sc.T⁻¹ := ⟨_, rfl⟩
  have matrix_linear_exists_lem_1318 : 0 < t := by rw [ht]; positivity
  have core_arithmetic_eq_lem_1284 : t ≤ 1 / 100 := by rw [ht, one_div]; exact inv_anti₀ (by norm_num) h_le_hyp_13692
  have htT : t * sc.T = 1 := by rw [ht, inv_mul_cancel₀ val_fld_2864.ne']
  have matrix_linear_le_lem_796 : 1 / sc.T = t := by rw [ht, one_div]
  have he : sc.e ≤ t ^ 20 := by
    have h : sc.T ^ (-20 : ℝ) = t ^ 20 := by
      rw [Real.rpow_neg val_fld_2864.le, ht, inv_pow, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← h]; exact h_le_hyp_14096
  have h_le_hyp_11598 : t ^ 20 ≤ t ^ 2 := pow_le_pow_of_le_one matrix_linear_exists_lem_1318.le (by linarith) (by norm_num)
  have h_eq_hyp_1574 : t ^ 19 ≤ t ^ 2 := pow_le_pow_of_le_one matrix_linear_exists_lem_1318.le (by linarith) (by norm_num)
  have h_ideal_eq_hyp_18 : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have h1 : 100 * sc.e * sc.T ≤ 100 * t ^ 20 * sc.T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) val_fld_2864.le
    have h2 : 100 * t ^ 20 * sc.T = 100 * t ^ 19 := by
      rw [show 100 * t ^ 20 * sc.T = 100 * t ^ 19 * (t * sc.T) by ring, htT, mul_one]
    rw [matrix_linear_le_lem_796]
    nlinarith
  refine ⟨{ toConvexMeasureNs1988 := J.toArtinGaloisNs814.toConvexMeasureNs1988, cell := ?_ }, rfl, ⟨fun X hX => ?_, fun X hX => ?_, fun X hX => ?_⟩⟩
  · intro Q _ hQ h_log_hyp_64 J' B X hBX
    have h_step_hyp_45218 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X) := hBX
    obtain ⟨h_ne_zero_hyp_2002, h_det_hyp_82, h_step_hyp_35438⟩ := convex_measure_iff_lem_102.1 h_step_hyp_45218
    have h_le_hyp_6386 : MatrixLinearNs1134 (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) :=
      CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (h_step_hyp_45218.matrix_linear_eq_lem_2346 (fun x : ZMod q => ((x.val : ℤ) : ZMod Q)))
    have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have h_le_hyp_3132 : (q : ℝ) / Q ≤ t ^ 10 := by
      rw [div_le_iff₀ h_ne_zero_hyp_604]
      have h_step_hyp_48100 : t ^ 10 * sc.T ^ 10 = 1 := by rw [← mul_pow, htT, one_pow]
      calc (q : ℝ) = t ^ 10 * ((q : ℝ) * sc.T ^ 10) := by rw [mul_left_comm, h_step_hyp_48100, mul_one]
        _ ≤ t ^ 10 * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
    have h_step_hyp_4534 : q ≤ Q := by
      have h1 : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
      exact_mod_cast h1.trans hQ
    have h_eq_hyp_636 : card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) o ≠ (fun b : ZMod Q => ((b.val : ℕ) : ℤ)) (B o) + core_arithmetic_iff_lem_206 X o) ≤
        (q : ℝ) / Q := by
      refine (AnalyticZeroFree.ConvexMeasureNs2150.zmod_le_lem_32 (B := fun ω => Q - q ≤ (B ω).val) fun ω h => ?_).trans ?_
      · by_contra hlt
        push_neg at hlt
        apply h
        have h_poly_hyp_12 : (X ω).val < q := ZMod.val_lt _
        have hx : ((((X ω).val : ℤ) : ZMod Q)).val = (X ω).val := by
          rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hV : (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) ω).val = (B ω).val + (X ω).val := by
          show (B ω + (((X ω).val : ℤ) : ZMod Q)).val = _
          rw [ZMod.val_add_of_lt (by rw [hx]; omega), hx]
        show (((mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) ω).val : ℕ) : ℤ) = (((B ω).val : ℕ) : ℤ) + (((X ω).val : ℕ) : ℤ)
        rw [hV]
        push_cast
        ring
      · refine (AnalyticZeroFree.ConvexMeasureNs2150.convex_measure_le_of_zmod_lem_82 h_ne_zero_hyp_2002 (Q - q)).trans ?_
        rw [Nat.sub_sub_self h_step_hyp_4534]
    have hcard : (Fintype.card (ZMod Q) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]
      calc (Q : ℝ) = Real.exp (Real.log Q) := (Real.exp_log h_ne_zero_hyp_604).symm
        _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
    have het : sc.e / sc.T ≤ t ^ 2 := by
      rw [div_eq_mul_inv, ← ht, sq]
      exact mul_le_mul_of_nonneg_right (he.trans (pow_le_of_le_one matrix_linear_exists_lem_1318.le (by linarith) (by norm_num))) matrix_linear_exists_lem_1318.le
    have h_le_hyp_3114 : sc.τ ≤ t ^ 8 := by
      refine sc.prop_fld_2020.trans ?_
      calc (sc.e / sc.T) ^ 4 ≤ (t ^ 2) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) het 4
        _ = t ^ 8 := by ring
    have h_step_hyp_48100 : t ^ 10 ≤ t ^ 8 := pow_le_pow_of_le_one matrix_linear_exists_lem_1318.le (by linarith) (by norm_num)
    have h_dvd_hyp_98 : t ^ 8 ≤ t ^ 2 := pow_le_pow_of_le_one matrix_linear_exists_lem_1318.le (by linarith) (by norm_num)
    have hx0 : 0 ≤ (q : ℝ) / Q + sc.τ := add_nonneg (by positivity) sc.core_arithmetic_lt_lem_244.le
    have h_le_hyp_6580 : (q : ℝ) / Q + sc.τ ≤ 2 * t ^ 8 := by linarith
    have polynomial_rings_eq_lem_2624 : t ^ 2 ≤ t := by nlinarith
    have h_step_hyp_15398 : (q : ℝ) / Q + sc.τ ≤ 1 / 2 := by linarith
    have hd := ConvexMeasureNs960.convex_measure_prop_of_exp_card_lem_2 w J' J h_ne_zero_hyp_2002.1 hcard h_det_hyp_82 h_step_hyp_35438.symm
      (fun b : ZMod Q => ((b.val : ℕ) : ℤ)) h_le_hyp_6386 h_step_hyp_15398 h_eq_hyp_636
    have hsx : √((q : ℝ) / Q + sc.τ) ≤ t := by
      have h_le_hyp_2710 : 2 * t ^ 8 ≤ t ^ 2 := by
        have core_arithmetic_eq_lem_23628 : t ^ 6 ≤ 1 / 100 := (pow_le_of_le_one matrix_linear_exists_lem_1318.le (by linarith) (by norm_num)).trans core_arithmetic_eq_lem_1284
        have h_le_hyp_2600 : t ^ 8 = t ^ 2 * t ^ 6 := by ring
        rw [h_le_hyp_2600]
        nlinarith [sq_nonneg t]
      rw [← Real.sqrt_sq matrix_linear_exists_lem_1318.le]
      exact Real.sqrt_le_sqrt (by linarith)
    have h_step_hyp_16180 : ((q : ℝ) / Q + sc.τ) * sc.T ≤ √((q : ℝ) / Q + sc.τ) := by
      have hs : √((q : ℝ) / Q + sc.τ) * sc.T ≤ 1 := by
        rw [← htT]; exact mul_le_mul_of_nonneg_right hsx val_fld_2864.le
      calc ((q : ℝ) / Q + sc.τ) * sc.T = √((q : ℝ) / Q + sc.τ) * (√((q : ℝ) / Q + sc.τ) * sc.T) := by
            rw [← mul_assoc, Real.mul_self_sqrt hx0]
        _ ≤ √((q : ℝ) / Q + sc.τ) * 1 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
        _ = √((q : ℝ) / Q + sc.τ) := mul_one _
    have hf := core_arithmetic_le_lem_862 hx0 (sq_nonneg t) h_step_hyp_15398 (by rw [← pow_mul]; exact h_le_hyp_6580) h_step_hyp_16180
    have hfin : dist (J'.Y (mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) (J.Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ 1 / sc.T := by
      rw [matrix_linear_le_lem_796]
      nlinarith
    exact hfin
  · exact (J.abs_le_of_zmod_lem w hX).trans h_ideal_eq_hyp_18
  · exact (J.abs_le_of_zmod_lem_8 w hX).trans h_ideal_eq_hyp_18
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, hy, hd.trans sc.tot_deg_le_lem_36⟩

end ArtinDedekindLSeries.ConvexMeasureNs1482
