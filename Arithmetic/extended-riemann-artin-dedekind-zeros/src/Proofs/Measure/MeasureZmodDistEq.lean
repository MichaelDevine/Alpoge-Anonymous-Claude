module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureZmodDistLe27
public import Proofs.Measure.MeasureZmodDistLe8
public import Proofs.General.LogLe70
public import Proofs.Measure.MeasureZmodNnrealEq5

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

theorem eq_of_log_nnreal_lem_2 (hT : auxDef_12108 sc) {q : ℕ} [NeZero q] (h_step_38262 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ)) {a : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc q a) : ∃ ζ : ZmodDistLogStruct2 w sc q a, ζ.toAuxStruct302 = J.toAuxStruct96.toAuxStruct302 ∧ ZmodNnrealStruct ζ := by
  obtain ⟨-, -, h_step_50953⟩ := hT
  have h_step_49552 := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = sc.T⁻¹ := ⟨_, rfl⟩
  have aux_sym_9449 : 0 < t := by rw [ht]; positivity
  have aux_sym_799 : t ≤ 1 / 100 := by rw [ht, one_div]; exact inv_anti₀ (by norm_num) h_step_49552
  have htT : t * sc.T = 1 := by rw [ht, inv_mul_cancel₀ aux_sym_4786.ne']
  have aux_sym_3753 : 1 / sc.T = t := by rw [ht, one_div]
  have he : sc.e ≤ t ^ 20 := by
    have h : sc.T ^ (-20 : ℝ) = t ^ 20 := by
      rw [Real.rpow_neg aux_sym_4786.le, ht, inv_pow, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [← h]; exact h_step_50953
  have h_step_41701 : t ^ 20 ≤ t ^ 2 := pow_le_pow_of_le_one aux_sym_9449.le (by linarith) (by norm_num)
  have h_step_9170 : t ^ 19 ≤ t ^ 2 := pow_le_pow_of_le_one aux_sym_9449.le (by linarith) (by norm_num)
  have h_step_14050 : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have h1 : 100 * sc.e * sc.T ≤ 100 * t ^ 20 * sc.T :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num)) aux_sym_4786.le
    have h2 : 100 * t ^ 20 * sc.T = 100 * t ^ 19 := by
      rw [show 100 * t ^ 20 * sc.T = 100 * t ^ 19 * (t * sc.T) by ring, htT, mul_one]
    rw [aux_sym_3753]
    nlinarith
  refine ⟨{ toAuxStruct302 := J.toAuxStruct96.toAuxStruct302, cell := ?_ }, rfl, ⟨fun X hX => ?_, fun X hX => ?_, fun X hX => ?_⟩⟩
  · intro Q _ hQ h_step_6634 J' B X hBX
    have h_step_39926 : AuxNs2909 (aux_sym_352 B X) := hBX
    obtain ⟨h_step_53770, h_step_45997, h_step_31241⟩ := aux_sym_3104.1 h_step_39926
    have h_step_22935 : AuxNs2909 (aux_sym_76 B (aux_sym_1850 X)) :=
      aux_sym_1069.aux_sym_9113 (h_step_39926.aux_lem_5600 (fun x : ZMod q => ((x.val : ℤ) : ZMod Q)))
    have h_step_17208 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    have h_step_11528 : (q : ℝ) / Q ≤ t ^ 10 := by
      rw [div_le_iff₀ h_step_17208]
      have h_step_42554 : t ^ 10 * sc.T ^ 10 = 1 := by rw [← mul_pow, htT, one_pow]
      calc (q : ℝ) = t ^ 10 * ((q : ℝ) * sc.T ^ 10) := by rw [mul_left_comm, h_step_42554, mul_one]
        _ ≤ t ^ 10 * Q := mul_le_mul_of_nonneg_left hQ (by positivity)
    have h_step_3981 : q ≤ Q := by
      have h1 : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
      exact_mod_cast h1.trans hQ
    have h_step_3873 : aux_sym_297 (fun o => aux_sym_1850 (aux_sym_76 B (aux_sym_1850 X)) o ≠ (fun b : ZMod Q => ((b.val : ℕ) : ℤ)) (B o) + aux_sym_1850 X o) ≤
        (q : ℝ) / Q := by
      refine (aux_sym_9833.MeasureZmodNs130.aux_le_lem_3112 (B := fun ω => Q - q ≤ (B ω).val) fun ω h => ?_).trans ?_
      · by_contra hlt
        push_neg at hlt
        apply h
        have h_step_9377 : (X ω).val < q := ZMod.val_lt _
        have hx : ((((X ω).val : ℤ) : ZMod Q)).val = (X ω).val := by
          rw [Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        have hV : (aux_sym_76 B (aux_sym_1850 X) ω).val = (B ω).val + (X ω).val := by
          show (B ω + (((X ω).val : ℤ) : ZMod Q)).val = _
          rw [ZMod.val_add_of_lt (by rw [hx]; omega), hx]
        show (((aux_sym_76 B (aux_sym_1850 X) ω).val : ℕ) : ℤ) = (((B ω).val : ℕ) : ℤ) + (((X ω).val : ℕ) : ℤ)
        rw [hV]
        push_cast
        ring
      · refine (aux_sym_9833.MeasureZmodNs130.le_of_zmod_lem_30 h_step_53770 (Q - q)).trans ?_
        rw [Nat.sub_sub_self h_step_3981]
    have hcard : (Fintype.card (ZMod Q) : ℝ) ≤ Real.exp sc.T := by
      rw [ZMod.card]
      calc (Q : ℝ) = Real.exp (Real.log Q) := (Real.exp_log h_step_17208).symm
        _ ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
    have het : sc.e / sc.T ≤ t ^ 2 := by
      rw [div_eq_mul_inv, ← ht, sq]
      exact mul_le_mul_of_nonneg_right (he.trans (pow_le_of_le_one aux_sym_9449.le (by linarith) (by norm_num))) aux_sym_9449.le
    have h_step_11485 : sc.τ ≤ t ^ 8 := by
      refine sc.fld_2523.trans ?_
      calc (sc.e / sc.T) ^ 4 ≤ (t ^ 2) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.aux_sym_1729.le aux_sym_4786.le) het 4
        _ = t ^ 8 := by ring
    have h_step_42554 : t ^ 10 ≤ t ^ 8 := pow_le_pow_of_le_one aux_sym_9449.le (by linarith) (by norm_num)
    have h_step_21241 : t ^ 8 ≤ t ^ 2 := pow_le_pow_of_le_one aux_sym_9449.le (by linarith) (by norm_num)
    have hx0 : 0 ≤ (q : ℝ) / Q + sc.τ := add_nonneg (by positivity) sc.aux_sym_3445.le
    have h_step_23563 : (q : ℝ) / Q + sc.τ ≤ 2 * t ^ 8 := by linarith
    have aux_sym_4050 : t ^ 2 ≤ t := by nlinarith
    have h_step_13602 : (q : ℝ) / Q + sc.τ ≤ 1 / 2 := by linarith
    have hd := MeasureZmodNs52.dist_le_of_zmod_exp_lem w J' J h_step_53770.1 hcard h_step_45997 h_step_31241.symm
      (fun b : ZMod Q => ((b.val : ℕ) : ℤ)) h_step_22935 h_step_13602 h_step_3873
    have hsx : √((q : ℝ) / Q + sc.τ) ≤ t := by
      have h_step_9995 : 2 * t ^ 8 ≤ t ^ 2 := by
        have aux_sym_10106 : t ^ 6 ≤ 1 / 100 := (pow_le_of_le_one aux_sym_9449.le (by linarith) (by norm_num)).trans aux_sym_799
        have h_step_9626 : t ^ 8 = t ^ 2 * t ^ 6 := by ring
        rw [h_step_9626]
        nlinarith [sq_nonneg t]
      rw [← Real.sqrt_sq aux_sym_9449.le]
      exact Real.sqrt_le_sqrt (by linarith)
    have h_step_14262 : ((q : ℝ) / Q + sc.τ) * sc.T ≤ √((q : ℝ) / Q + sc.τ) := by
      have hs : √((q : ℝ) / Q + sc.τ) * sc.T ≤ 1 := by
        rw [← htT]; exact mul_le_mul_of_nonneg_right hsx aux_sym_4786.le
      calc ((q : ℝ) / Q + sc.τ) * sc.T = √((q : ℝ) / Q + sc.τ) * (√((q : ℝ) / Q + sc.τ) * sc.T) := by
            rw [← mul_assoc, Real.mul_self_sqrt hx0]
        _ ≤ √((q : ℝ) / Q + sc.τ) * 1 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
        _ = √((q : ℝ) / Q + sc.τ) := mul_one _
    have hf := aux_le_lem_1205 hx0 (sq_nonneg t) h_step_13602 (by rw [← pow_mul]; exact h_step_23563) h_step_14262
    have hfin : dist (J'.Y (aux_sym_76 B (aux_sym_1850 X)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) (J.Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B) ≤ 1 / sc.T := by
      rw [aux_sym_3753]
      nlinarith
    exact hfin
  · exact (J.le_of_nnreal_lem_24 w hX).trans h_step_14050
  · exact (J.le_of_nnreal_lem_165 w hX).trans h_step_14050
  · obtain ⟨y, hy, hd⟩ := J.approx X hX
    exact ⟨y, hy, hd.trans sc.aux_sym_2272⟩

end aux_sym_10207.aux_sym_7357
