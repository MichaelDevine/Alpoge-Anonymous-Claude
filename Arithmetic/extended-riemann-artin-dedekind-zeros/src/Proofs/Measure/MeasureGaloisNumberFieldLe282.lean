module

public import Proofs.Measure.MeasureGaloisNumberField138

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs3919

set_option maxHeartbeats 800000 in
theorem exp_log_le_lem_91 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    0 < aux_sym_2682 R ∧ aux_sym_2682 R ≤ 1 / 4 ∧ aux_sym_2682 R ≤ aux_sym_4404 R ∧ (AuxStruct101.x * (1 + Real.exp (R.Z ^ aux_sym_1105)))⁻¹ ≤ aux_sym_4404 R ∧ aux_sym_4404 R ≤ 1 ∧
    1 ≤ R.Z ∧ 1 ≤ R.Z ^ 2 ∧ AuxStruct101.w.aux_sym_9065 * (R.Z + R.Z ^ 2 + 1) ≤ R.Z ^ 20 ∧
    2 * AuxStruct101.w.aux_sym_9065 * (R.Z + R.Z ^ 2 + 1) * Real.log (2 * (R.Z + R.Z ^ 2 + 1) / aux_sym_2682 R) ≤ 3 / 4 * (AuxStruct101.I * AuxStruct101.h) ∧
    4 * (AuxStruct101.w.aux_sym_9065 + 1) * (2 * AuxStruct101.x ^ (-12 : ℝ) * Real.sqrt (AuxStruct101.x * AuxStruct101.I) + AuxStruct101.x ^ (-12 : ℝ) + 5 * aux_sym_2682 R) ≤
      AuxStruct101.x ^ (-11 : ℝ) * Real.sqrt (AuxStruct101.x * AuxStruct101.I) * Real.log AuxStruct101.x ∧
    1 ≤ (AuxStruct101.x ^ 10).toNNReal ∧ ((AuxStruct101.x ^ 10).toNNReal : ℝ) ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_step_22687 _ aux_sym_10075 aux_sym_1105 c B => ⟨64, fun AuxStruct101 R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ AuxStruct101.x := by linarith
  have hx0 : (0 : ℝ) < AuxStruct101.x := by linarith
  have ha := R.fld_404
  have h_step_34391 := R.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ R.Z := by linarith
  have h_step_1054 : (0 : ℝ) < R.Z := by linarith
  have hI1 : (1 : ℝ) ≤ AuxStruct101.I := by exact_mod_cast R.I_pos
  have h_step_54337 : 0 ≤ aux_sym_10207.aux_sym_153 R.fld_382 R.supp := by
    unfold aux_sym_10207.aux_sym_153
    refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (R.fld_382 p).aux_sym_596
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have h_step_30164 := R.aux_sym_1081
  set θ := aux_sym_10207.aux_sym_153 R.fld_382 R.supp with hθ
  set E := Real.exp (R.Z ^ aux_sym_1105) with hE
  have aux_sym_4735 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hxa : AuxStruct101.x ^ (4 * (a + 30)) ≤ R.Z := by
    have hq : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.prime_fld_3.one_lt.le)
    have hX : 0 ≤ AuxStruct101.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    exact (le_mul_of_one_le_left hX hq).trans R.alg_hom_card_fld
  have h_step_46525 : AuxStruct101.x ^ 10 ≤ R.Z := by
    refine le_trans ?_ hxa
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have h_step_48475 : AuxStruct101.x ≤ R.Z := (le_self_pow₀ hx1 (by norm_num)).trans h_step_46525
  have h_step_51966 : 1 ≤ Real.log AuxStruct101.x := by
    have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ AuxStruct101.x by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at h
  have h_step_11288 : ∀ M : ℝ, 1 ≤ M → AuxStruct101.w.aux_sym_9065 ^ 10 ≤ M → AuxStruct101.w.aux_sym_9065 ≤ M := by
    intro M hM h_step_42554
    rcases le_or_gt AuxStruct101.w.aux_sym_9065 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans h_step_42554
  have h_step_11638 : AuxStruct101.w.aux_sym_9065 ≤ R.Z := h_step_11288 _ aux_sym_1266 R.aux_sym_5715
  have h_step_13617 : AuxStruct101.w.aux_sym_9065 ≤ Real.log AuxStruct101.x := h_step_11288 _ h_step_51966 AuxStruct101.aux_sym_4392.aux_sym_5715
  have hD : 0 < AuxStruct101.x * (1 + θ) := mul_pos hx0 (by linarith)
  have hD1 : 1 ≤ AuxStruct101.x * (1 + θ) := one_le_mul_of_one_le_of_one_le hx1 (by linarith)
  have h_step_9116 : aux_sym_4404 R = (AuxStruct101.x * (1 + θ))⁻¹ := rfl
  have hdR : aux_sym_2682 R = min (aux_sym_4404 R) (AuxStruct101.x ^ (-14 : ℝ)) := rfl
  have h_step_12659 : 0 < aux_sym_4404 R := by rw [h_step_9116]; exact inv_pos.mpr hD
  have h_step_559 : aux_sym_4404 R ≤ 1 := by rw [h_step_9116]; exact inv_le_one_of_one_le₀ hD1
  have h_step_28430 : 0 < AuxStruct101.x ^ (-14 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have h_step_37558 : 0 < AuxStruct101.x ^ (-12 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have h_step_29703 : AuxStruct101.x ^ (-14 : ℝ) ≤ AuxStruct101.x ^ (-12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have h_step_1860 : AuxStruct101.x ^ (-14 : ℝ) ≤ 1 / 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (-14 : ℝ) ≤ -1)).trans ?_
    rw [Real.rpow_neg_one, inv_le_comm₀ hx0 (by norm_num)]
    norm_num
    linarith
  have h_step_24143 : AuxStruct101.x ^ (-14 : ℝ) = (AuxStruct101.x ^ (14 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hx0.le, ← Real.rpow_natCast]
    norm_num
  have h_step_11541 : AuxStruct101.x ^ (-11 : ℝ) = AuxStruct101.x * AuxStruct101.x ^ (-12 : ℝ) := by
    rw [show (-11 : ℝ) = 1 + (-12) by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have h_step_36273 : 0 < aux_sym_2682 R := by rw [hdR]; exact lt_min h_step_12659 h_step_28430
  have h_step_54885 : aux_sym_2682 R ≤ AuxStruct101.x ^ (-14 : ℝ) := by rw [hdR]; exact min_le_right _ _
  have h_step_21609 : aux_sym_4404 R * AuxStruct101.x ^ (-14 : ℝ) ≤ aux_sym_2682 R := by
    rw [hdR]
    exact le_min (mul_le_of_le_one_right h_step_12659.le (h_step_1860.trans (by norm_num)))
      (mul_le_of_le_one_left h_step_28430.le h_step_559)
  set S := R.Z + R.Z ^ 2 + 1 with hS
  have hZ2 : R.Z ≤ R.Z ^ 2 := by nlinarith
  have hS1 : 1 ≤ S := by nlinarith
  have hS0 : 0 ≤ S := by linarith
  have aux_sym_6639 : S ≤ 3 * R.Z ^ 2 := by nlinarith
  refine ⟨h_step_36273, h_step_54885.trans h_step_1860, by rw [hdR]; exact min_le_left _ _, ?_, h_step_559, aux_sym_1266,
    one_le_pow₀ aux_sym_1266, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [h_step_9116]
    exact inv_anti₀ hD (mul_le_mul_of_nonneg_left (by linarith) hx0.le)
  ·
    have h_step_30394 : R.Z ≤ R.Z ^ 17 := le_self_pow₀ aux_sym_1266 (by norm_num)
    calc AuxStruct101.w.aux_sym_9065 * S ≤ R.Z * S := mul_le_mul_of_nonneg_right h_step_11638 hS0
      _ ≤ R.Z * (3 * R.Z ^ 2) := mul_le_mul_of_nonneg_left aux_sym_6639 h_step_1054.le
      _ = 3 * R.Z ^ 3 := by ring
      _ ≤ R.Z ^ 17 * R.Z ^ 3 := by
          have : (0 : ℝ) ≤ R.Z ^ 3 := by positivity
          nlinarith
      _ = R.Z ^ 20 := by ring
  ·
    set y := 2 * S / aux_sym_2682 R with hy
    have hy1 : 1 ≤ y := by
      rw [hy, le_div_iff₀ h_step_36273]
      linarith [h_step_54885.trans h_step_1860]
    have h_step_35616 : 0 ≤ Real.log y := Real.log_nonneg hy1
    have h_step_9341 : y ≤ 2 * S * (AuxStruct101.x ^ 14 * (AuxStruct101.x * (1 + θ))) := by
      have aux_sym_7333 : 0 ≤ 2 * S * (AuxStruct101.x ^ 14 * (AuxStruct101.x * (1 + θ))) := by
        have := hD.le
        positivity
      have key : 2 * S ≤ 2 * S * (AuxStruct101.x ^ 14 * (AuxStruct101.x * (1 + θ))) * (aux_sym_4404 R * AuxStruct101.x ^ (-14 : ℝ)) := by
        rw [h_step_9116, h_step_24143]
        apply le_of_eq
        field_simp
      rw [hy, div_le_iff₀ h_step_36273]
      exact key.trans (mul_le_mul_of_nonneg_left h_step_21609 aux_sym_7333)
    have hM : 2 * S * (AuxStruct101.x ^ 14 * (AuxStruct101.x * (1 + θ))) ≤ 12 * R.Z ^ 17 * E := by
      have h1 : AuxStruct101.x ^ 14 ≤ R.Z ^ 14 := pow_le_pow_left₀ hx0.le h_step_48475 14
      have h2 : AuxStruct101.x * (1 + θ) ≤ R.Z * (2 * E) :=
        mul_le_mul h_step_48475 (by linarith) (by linarith) h_step_1054.le
      have h3 : AuxStruct101.x ^ 14 * (AuxStruct101.x * (1 + θ)) ≤ R.Z ^ 14 * (R.Z * (2 * E)) :=
        mul_le_mul h1 h2 hD.le (by positivity)
      have h4 : 0 ≤ AuxStruct101.x ^ 14 * (AuxStruct101.x * (1 + θ)) := by have := hD.le; positivity
      calc 2 * S * (AuxStruct101.x ^ 14 * (AuxStruct101.x * (1 + θ))) ≤ 2 * (3 * R.Z ^ 2) * (R.Z ^ 14 * (R.Z * (2 * E))) :=
            mul_le_mul (by linarith) h3 h4 (by positivity)
        _ = 12 * R.Z ^ 17 * E := by ring
    have h_step_16264 : Real.log y ≤ 12 * R.Z ^ 17 + R.Z ^ aux_sym_1105 := by
      have hy0 : 0 < y := by linarith
      have hP : 0 < 12 * R.Z ^ 17 := by positivity
      calc Real.log y ≤ Real.log (12 * R.Z ^ 17 * E) := Real.log_le_log hy0 (h_step_9341.trans hM)
        _ = Real.log (12 * R.Z ^ 17) + R.Z ^ aux_sym_1105 := by
            rw [Real.log_mul hP.ne' (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ 12 * R.Z ^ 17 + R.Z ^ aux_sym_1105 := by
            linarith [Real.log_le_sub_one_of_pos hP]
    have hW : Real.log y ≤ 13 * R.Z ^ (aux_sym_1105 + 17) := by
      have h1 : R.Z ^ 17 ≤ R.Z ^ (aux_sym_1105 + 17) := pow_le_pow_right₀ aux_sym_1266 (by omega)
      have h2 : R.Z ^ aux_sym_1105 ≤ R.Z ^ (aux_sym_1105 + 17) := pow_le_pow_right₀ aux_sym_1266 (by omega)
      linarith
    have hP0 : 0 < R.Z ^ (aux_sym_1105 + 20) := by positivity
    have h_step_42063 : 104 ≤ R.Z ^ 2 := by rw [sq]; nlinarith only [h_step_34391]
    have hh : R.Z ^ (10 * (aux_sym_10075 + aux_sym_1105) + 100) ≤ AuxStruct101.h := R.fld_2191
    have aux_sym_5406 : R.Z ^ (aux_sym_1105 + 22) ≤ R.Z ^ (10 * (aux_sym_10075 + aux_sym_1105) + 100) := pow_le_pow_right₀ aux_sym_1266 (by omega)
    have aux_sym_8602 : 0 ≤ AuxStruct101.h := le_trans (by positivity) hh
    have h_step_16026 : 0 ≤ S * Real.log y := mul_nonneg hS0 h_step_35616
    calc 2 * AuxStruct101.w.aux_sym_9065 * S * Real.log y = 2 * AuxStruct101.w.aux_sym_9065 * (S * Real.log y) := by ring
      _ ≤ 2 * R.Z * (S * Real.log y) := by nlinarith only [h_step_11638, h_step_16026]
      _ ≤ 2 * R.Z * (3 * R.Z ^ 2 * (13 * R.Z ^ (aux_sym_1105 + 17))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul aux_sym_6639 hW h_step_35616 (by positivity)) (by           linarith)
      _ = 78 * R.Z ^ (aux_sym_1105 + 20) := by ring
      _ ≤ 3 / 4 * (R.Z ^ (aux_sym_1105 + 20) * R.Z ^ 2) := by nlinarith only [hP0, h_step_42063]
      _ = 3 / 4 * R.Z ^ (aux_sym_1105 + 22) := by ring
      _ ≤ 3 / 4 * AuxStruct101.h := by linarith
      _ ≤ 3 / 4 * (AuxStruct101.I * AuxStruct101.h) := by nlinarith only [hI1, aux_sym_8602]
  ·
    set s := Real.sqrt (AuxStruct101.x * AuxStruct101.I) with hs
    have hs1 : 1 ≤ s := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ s := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hx1 hI1)
    have h_step_13038 : 0 ≤ Real.log AuxStruct101.x := by linarith
    have h_step_2950 : 0 ≤ 2 * AuxStruct101.x ^ (-12 : ℝ) * s + AuxStruct101.x ^ (-12 : ℝ) + 5 * aux_sym_2682 R := by
      nlinarith only [h_step_36273, h_step_37558, hs1]
    have h_step_46061 : 2 * AuxStruct101.x ^ (-12 : ℝ) * s + AuxStruct101.x ^ (-12 : ℝ) + 5 * aux_sym_2682 R ≤ 8 * (AuxStruct101.x ^ (-12 : ℝ) * s) := by
      have h1 : aux_sym_2682 R ≤ AuxStruct101.x ^ (-12 : ℝ) := h_step_54885.trans h_step_29703
      have h2 : AuxStruct101.x ^ (-12 : ℝ) ≤ AuxStruct101.x ^ (-12 : ℝ) * s := le_mul_of_one_le_right h_step_37558.le hs1
      linarith
    have hc : AuxStruct101.w.aux_sym_9065 + 1 ≤ 2 * Real.log AuxStruct101.x := by linarith
    have aux_sym_4786 : 0 ≤ AuxStruct101.x ^ (-12 : ℝ) * s * Real.log AuxStruct101.x := by
      exact mul_nonneg (mul_nonneg h_step_37558.le (by linarith)) h_step_13038
    calc 4 * (AuxStruct101.w.aux_sym_9065 + 1) * (2 * AuxStruct101.x ^ (-12 : ℝ) * s + AuxStruct101.x ^ (-12 : ℝ) + 5 * aux_sym_2682 R)
        ≤ 4 * (2 * Real.log AuxStruct101.x) * (2 * AuxStruct101.x ^ (-12 : ℝ) * s + AuxStruct101.x ^ (-12 : ℝ) + 5 * aux_sym_2682 R) := by
          nlinarith only [hc, h_step_2950]
      _ ≤ 4 * (2 * Real.log AuxStruct101.x) * (8 * (AuxStruct101.x ^ (-12 : ℝ) * s)) :=
          mul_le_mul_of_nonneg_left h_step_46061 (by linarith)
      _ = 64 * (AuxStruct101.x ^ (-12 : ℝ) * s * Real.log AuxStruct101.x) := by ring
      _ ≤ AuxStruct101.x * (AuxStruct101.x ^ (-12 : ℝ) * s * Real.log AuxStruct101.x) := mul_le_mul_of_nonneg_right hx aux_sym_4786
      _ = AuxStruct101.x ^ (-11 : ℝ) * s * Real.log AuxStruct101.x := by rw [h_step_11541]; ring
  ·
    calc (1 : ℝ≥0) = Real.toNNReal 1 := Real.toNNReal_one.symm
      _ ≤ (AuxStruct101.x ^ 10).toNNReal := Real.toNNReal_le_toNNReal (one_le_pow₀ hx1)
  ·
    rw [Real.coe_toNNReal _ (by positivity)]
    exact h_step_46525

end AuxNs3919

end aux_sym_10207
