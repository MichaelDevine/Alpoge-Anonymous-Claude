module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Measure.MeasureGaloisNumberField244

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs1279

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem aux_decl_282 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
      aux_sym_7570 AuxStruct101.w R.sc' AuxStruct101.aux_sym_3042 AuxStruct101.q ∧ aux_sym_7570 AuxStruct101.w R.sc' AuxStruct101.aux_sym_3042 R.q' ∧
      (Fintype.card AuxStruct101.w.D : ℝ) * R.q' ≤ R.sc'.τ * AuxStruct101.q / 32 := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_step_22687 _ aux_sym_10075 aux_sym_1105 c B => ?_⟩
  have hB' : 0 ≤ max B 0 := le_max_right _ _
  have h_step_53489 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  refine ⟨(128 * max B 0 + Real.log (Q : ℝ) + 2) ^ 4 + 8, fun AuxStruct101 R hx => ?_⟩
  have hS0 : 2 ≤ 128 * max B 0 + Real.log (Q : ℝ) + 2 := by linarith
  have h_step_23563 : (8 : ℝ) ≤ AuxStruct101.x := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 128 * max B 0 + Real.log (Q : ℝ) + 2) 4]
  have hx1 : (1 : ℝ) ≤ AuxStruct101.x := by linarith
  have hx0 : (0 : ℝ) < AuxStruct101.x := by linarith
  obtain ⟨s, hs0, h_step_6837⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 4 = AuxStruct101.x := ⟨√(√AuxStruct101.x), Real.sqrt_nonneg _, by
    calc √(√AuxStruct101.x) ^ 4 = (√(√AuxStruct101.x) ^ 2) ^ 2 := by ring
      _ = AuxStruct101.x := by rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx0.le]⟩
  have hsS : 128 * max B 0 + Real.log (Q : ℝ) + 2 ≤ s := by
    by_contra hlt
    push_neg at hlt
    have := pow_lt_pow_left₀ hlt hs0 (by norm_num : (4 : ℕ) ≠ 0)
    linarith
  have spos : 0 < s := by linarith
  have h_step_44688 : 0 ≤ Real.log AuxStruct101.x := Real.log_nonneg hx1
  have aux_sym_5417 : Real.log AuxStruct101.x ≤ 4 * s := by
    have h1 : Real.log AuxStruct101.x = 4 * Real.log s := by rw [← h_step_6837, Real.log_pow]; norm_num
    have := Real.log_le_sub_one_of_pos spos
    linarith
  have hc1 : 1 ≤ c := le_trans R.fld_471 R.fld_2797
  have hT : (100 : ℝ) ≤ AuxStruct101.sc.T := AuxStruct101.sc.aux_sym_5686
  have h_step_13241 : AuxStruct101.sc.T ≤ AuxStruct101.sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hh : AuxStruct101.sc.T ≤ AuxStruct101.h := le_trans h_step_13241 AuxStruct101.aux_sym_4392.fld_2143
  have h_step_36435 : AuxStruct101.h ≤ AuxStruct101.h * AuxStruct101.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_step_50605 : AuxStruct101.h ≤ AuxStruct101.sc.lo :=
    le_trans h_step_36435 (le_trans (le_self_pow₀ (by nlinarith) (by omega)) AuxStruct101.aux_sym_4392.aux_sym_4805)
  have h_step_11548 : (1 : ℝ) ≤ AuxStruct101.sc.lo := by linarith
  have h_step_40926 : AuxStruct101.sc.lo ≤ AuxStruct101.sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := R.sc'.ω.S) (f := R.sc'.ω.w)
      (by rw [R.sc'.ω.aux_sym_7409]; norm_num)
    have hw := R.sc'.aux_sym_7862 P hP
    rw [R.fld_2492, R.Y'_eq] at hw
    linarith [hw.1, hw.2]
  have h_step_40752 : (1 : ℝ) ≤ AuxStruct101.sc.Y := by linarith
  have h_step_33655 : (0 : ℝ) < AuxStruct101.sc.Y := by linarith
  have h_step_16421 : 0 ≤ Real.log AuxStruct101.sc.Y := Real.log_nonneg h_step_40752
  have h_step_5984 : Real.log AuxStruct101.sc.Y ≤ max B 0 * (4 * s) := by
    have h1 := AuxStruct101.aux_sym_4392.log_fld_51
    have h2 : B * Real.log AuxStruct101.x ≤ max B 0 * Real.log AuxStruct101.x :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) h_step_44688
    have h3 : max B 0 * Real.log AuxStruct101.x ≤ max B 0 * (4 * s) := mul_le_mul_of_nonneg_left aux_sym_5417 hB'
    linarith
  have h_step_30660 : (5 : ℝ) ≤ Q := by exact_mod_cast R.fld_645
  have h_step_27044 : (0 : ℝ) < AuxStruct101.q := by exact_mod_cast Nat.pos_of_ne_zero AuxStruct101.fld_337.out
  have h_step_43747 : Real.exp (AuxStruct101.x ^ 2) ≤ AuxStruct101.q := by
    have := Real.exp_le_exp.mpr AuxStruct101.log_fld_26
    rwa [Real.exp_log h_step_27044] at this
  have aux_sym_1714 : (AuxStruct101.aux_sym_3042 : ℝ) ≤ AuxStruct101.x * Real.log AuxStruct101.x ^ 2 + 1 := by
    unfold aux_sym_2318.aux_sym_3042
    exact (Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg _))).le
  have h_step_2030 : (Q : ℝ) * AuxStruct101.sc.Y ^ (AuxStruct101.aux_sym_3042 + 4) ≤ AuxStruct101.q := by
    refine le_trans ?_ h_step_43747
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    have hMr : ((AuxStruct101.aux_sym_3042 + 4 : ℕ) : ℝ) ≤ s ^ 4 * (4 * s) ^ 2 + 5 := by
      have aux_sym_7560 : Real.log AuxStruct101.x ^ 2 ≤ (4 * s) ^ 2 := pow_le_pow_left₀ h_step_44688 aux_sym_5417 2
      have := mul_le_mul_of_nonneg_left aux_sym_7560 hx0.le
      push_cast
      rw [h_step_6837]
      linarith
    have aux_sym_8200 := mul_le_mul hMr h_step_5984 h_step_16421 (by positivity)
    have hx2 : AuxStruct101.x ^ 2 = s ^ 8 := by rw [← h_step_6837]; ring
    have e1 : s ^ 7 * (128 * max B 0 + Real.log (Q : ℝ) + 2) ≤ s ^ 7 * s :=
      mul_le_mul_of_nonneg_left hsS (by positivity)
    have hs1 : 1 ≤ s := by linarith
    have h7 : s ≤ s ^ 7 := le_self_pow₀ hs1 (by norm_num)
    have e2 : max B 0 * s ≤ max B 0 * s ^ 7 := mul_le_mul_of_nonneg_left h7 hB'
    have aux_sym_7858 : Real.log (Q : ℝ) * 1 ≤ Real.log (Q : ℝ) * s ^ 7 :=
      mul_le_mul_of_nonneg_left (by linarith) h_step_53489
    have hP : Real.log (Q : ℝ) + (s ^ 4 * (4 * s) ^ 2 + 5) * (max B 0 * (4 * s)) ≤ s ^ 8 := by
      nlinarith [mul_nonneg hB' hs0, pow_nonneg hs0 7]
    linarith
  have h_step_1847 : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ AuxStruct101.sc.n := by simp [AuxNs3715.q']
  have h_step_27720 : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
  have h_step_2772 : (1 : ℝ) ≤ AuxStruct101.sc.lo ^ 3 := one_le_pow₀ h_step_11548
  have h_step_22689 : (R.q' : ℝ) * AuxStruct101.sc.lo ^ 3 ≤ AuxStruct101.q := by rw [h_step_1847]; exact R.fld_1505
  have h_step_32714 : (R.q' : ℝ) ≤ AuxStruct101.q := by nlinarith
  have hd : (Fintype.card AuxStruct101.w.D : ℝ) ≤ AuxStruct101.x := by
    have hdc : (Fintype.card AuxStruct101.w.D : ℝ) ≤ AuxStruct101.w.aux_sym_9065 := AuxStruct101.w.fld_2853.aux_sym_2988
    have aux_sym_446 := AuxStruct101.aux_sym_4392.aux_sym_5715
    have h_step_13788 : Real.log AuxStruct101.x ≤ AuxStruct101.x := by linarith [Real.log_le_sub_one_of_pos hx0]
    rcases le_or_gt 1 AuxStruct101.w.aux_sym_9065 with h1 | h1
    · have : AuxStruct101.w.aux_sym_9065 ≤ AuxStruct101.w.aux_sym_9065 ^ 10 := le_self_pow₀ h1 (by norm_num)
      linarith
    · linarith
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card AuxStruct101.w.D := Nat.cast_nonneg _
  have h_step_6648 : AuxStruct101.x ^ 4 ≤ (R.q₀ : ℝ) := by
    have hE : (4 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith [R.fld_404]) (Nat.cast_nonneg _)
      linarith [R.fld_404]
    calc AuxStruct101.x ^ 4 = AuxStruct101.x ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ AuxStruct101.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 (by exact_mod_cast hE)
      _ ≤ R.q₀ := R.fld_986
  have aux_sym_1266 : (1 : ℝ) ≤ R.Z := by linarith [R.aux_sym_5516]
  have h_step_1385 : (R.q₀ : ℝ) ≤ R.Z := by
    have aux_sym_2439 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.one_lt.le
    have hg : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have hq : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ aux_sym_2439 (by omega)
    have hxp : 1 ≤ AuxStruct101.x ^ (4 * (a + 30)) :=
      Real.one_le_rpow hx1 (by linarith [R.fld_404])
    have := R.alg_hom_card_fld
    nlinarith [mul_le_mul_of_nonneg_left hxp (by linarith : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)))]
  have h_step_14040 : 1 ≤ aux_sym_10075 := by
    by_contra h0
    have h_step_51736 : aux_sym_10075 = 0 := by omega
    have := R.sc'.aux_sym_5686
    have key : ∀ n : ℕ, n = 0 → R.Z ^ n = 1 := fun n hn => by rw [hn, pow_zero]
    rw [R.fld_380, key aux_sym_10075 h_step_51736] at this
    norm_num at this
  have hZT : R.Z ≤ R.sc'.T := by rw [R.fld_380]; exact le_self_pow₀ aux_sym_1266 (by omega)
  have h_step_52855 : (Fintype.card AuxStruct101.w.D : ℝ) * Real.log AuxStruct101.q ≤ R.sc'.T := by
    have hl := AuxStruct101.aux_sym_1894
    have h_step_49658 : 0 ≤ Real.log AuxStruct101.q := le_trans (sq_nonneg _) AuxStruct101.log_fld_26
    have h1 : (Fintype.card AuxStruct101.w.D : ℝ) * Real.log AuxStruct101.q ≤ AuxStruct101.x * (2 * AuxStruct101.x ^ 2) :=
      mul_le_mul hd hl h_step_49658 hx0.le
    have h2 : AuxStruct101.x * (2 * AuxStruct101.x ^ 2) ≤ AuxStruct101.x ^ 4 :=
      calc AuxStruct101.x * (2 * AuxStruct101.x ^ 2) = 2 * AuxStruct101.x ^ 3 := by ring
        _ ≤ AuxStruct101.x * AuxStruct101.x ^ 3 := mul_le_mul_of_nonneg_right   (by linarith) (by positivity)
        _ = AuxStruct101.x ^ 4 := by ring
    linarith
  have h_step_31370 : AuxStruct101.sc.Y ^ AuxStruct101.aux_sym_3042 * AuxStruct101.sc.lo ^ 4 ≤ AuxStruct101.sc.Y ^ (AuxStruct101.aux_sym_3042 + 4) := by
    rw [pow_add]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h_step_40926 4) (by positivity)
  have h_step_14814 : AuxStruct101.sc.Y ^ AuxStruct101.aux_sym_3042 * AuxStruct101.sc.lo ≤ AuxStruct101.sc.Y ^ AuxStruct101.aux_sym_3042 * AuxStruct101.sc.lo ^ 4 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ h_step_11548 (by norm_num)) (by positivity)
  have h_step_53018 : AuxStruct101.sc.Y ^ (AuxStruct101.aux_sym_3042 + 4) ≤ (Q : ℝ) * AuxStruct101.sc.Y ^ (AuxStruct101.aux_sym_3042 + 4) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have h_step_7264 : (Q : ℝ) * (AuxStruct101.sc.Y ^ AuxStruct101.aux_sym_3042 * AuxStruct101.sc.lo ^ 4) ≤ AuxStruct101.q :=
    le_trans (mul_le_mul_of_nonneg_left h_step_31370 (by linarith)) h_step_2030
  unfold aux_sym_7570
  rw [R.Y'_eq, R.fld_2492]
  refine ⟨⟨by linarith, h_step_52855⟩, ⟨?_, ?_⟩, ?_⟩
  ·
    have hmax := R.fld_747
    have h_step_3981 : (AuxStruct101.q : ℝ) < R.q' * ((Q : ℝ) * AuxStruct101.sc.lo ^ 3) := by
      rw [h_step_1847]; calc (AuxStruct101.q : ℝ) < (Q : ℝ) ^ (R.r' + 1) * (R.q₀ : ℝ) ^ AuxStruct101.sc.n * AuxStruct101.sc.lo ^ 3 := hmax
        _ = _ := by ring
    have hlhs : AuxStruct101.sc.Y ^ AuxStruct101.aux_sym_3042 * AuxStruct101.sc.lo * ((Q : ℝ) * AuxStruct101.sc.lo ^ 3) ≤ AuxStruct101.q := by
      have : AuxStruct101.sc.Y ^ AuxStruct101.aux_sym_3042 * AuxStruct101.sc.lo * ((Q : ℝ) * AuxStruct101.sc.lo ^ 3) =
          (Q : ℝ) * (AuxStruct101.sc.Y ^ AuxStruct101.aux_sym_3042 * AuxStruct101.sc.lo ^ 4) := by ring
      rw [this]
      exact h_step_7264
    exact (lt_of_mul_lt_mul_right (lt_of_le_of_lt hlhs h_step_3981) (by positivity)).le
  · have := Real.log_le_log h_step_27720 h_step_32714
    have hl : (Fintype.card AuxStruct101.w.D : ℝ) * Real.log R.q' ≤ (Fintype.card AuxStruct101.w.D : ℝ) * Real.log AuxStruct101.q :=
      mul_le_mul_of_nonneg_left this aux_sym_6653
    linarith
  ·
    have h_step_4520 := R.fld_2320
    have h_step_30054 : R.fld_1227.β⁻¹ ≤ R.sc'.τ := h_step_4520.1.1.2
    have h_step_54865 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_3.pos
    have h_step_41952 : 0 < R.fld_1227.β := by
      refine lt_of_lt_of_le ?_ R.exp_fld_8
      have : 0 < AuxStruct101.h := by linarith
      positivity
    have h_step_25127 := R.fld_1137
    have h32 : 32 * AuxStruct101.x ^ 2 ≤ (R.q₀ : ℝ) ^ 2 := by
      have hx2 : (32 : ℝ) ≤ AuxStruct101.x ^ 2 := by
        have := mul_le_mul h_step_23563 h_step_23563 (by norm_num) hx0.le
        nlinarith
      have e1 : 32 * AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ 4 :=
        calc 32 * AuxStruct101.x ^ 2 ≤ AuxStruct101.x ^ 2 * AuxStruct101.x ^ 2 := mul_le_mul_of_nonneg_right hx2 (sq_nonneg _)
          _ = AuxStruct101.x ^ 4 := by ring
      have aux_sym_1386 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.one_lt.le
      exact le_trans e1 (le_trans h_step_6648 (le_self_pow₀ aux_sym_1386 (by norm_num)))
    have h_step_7459 : 0 ≤ AuxStruct101.h := by linarith
    have h_step_51269 : R.fld_1227.β * (32 * AuxStruct101.x) ≤ AuxStruct101.h := by
      have : AuxStruct101.h * AuxStruct101.x / (R.q₀ : ℝ) ^ 2 * (32 * AuxStruct101.x) ≤ AuxStruct101.h := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h32 h_step_7459]
      nlinarith [mul_le_mul_of_nonneg_right h_step_25127 (by linarith : (0 : ℝ) ≤ 32 * AuxStruct101.x)]
    have h_step_37317 : AuxStruct101.h ≤ AuxStruct101.sc.lo ^ 3 := le_trans h_step_50605 (le_self_pow₀ h_step_11548 (by norm_num))
    have h_step_3676 : 32 * (Fintype.card AuxStruct101.w.D : ℝ) * R.q' * R.fld_1227.β ≤ AuxStruct101.q := by
      have h1 : 32 * (Fintype.card AuxStruct101.w.D : ℝ) * R.q' * R.fld_1227.β ≤ R.q' * (R.fld_1227.β * (32 * AuxStruct101.x)) := by
        nlinarith [mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 32 * R.q' * R.fld_1227.β)]
      have h2 : (R.q' : ℝ) * (R.fld_1227.β * (32 * AuxStruct101.x)) ≤ R.q' * AuxStruct101.sc.lo ^ 3 :=
        mul_le_mul_of_nonneg_left (le_trans h_step_51269 h_step_37317) h_step_27720.le
      linarith
    have h3 : 32 * (Fintype.card AuxStruct101.w.D : ℝ) * R.q' ≤ AuxStruct101.q / R.fld_1227.β := by
      rw [le_div_iff₀ h_step_41952]; exact h_step_3676
    have h4 : AuxStruct101.q / R.fld_1227.β ≤ R.sc'.τ * AuxStruct101.q := by
      rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_right h_step_30054 h_step_27044.le
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 32)]
    linarith

end aux_sym_10207.AuxNs1279
