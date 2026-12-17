module

public import Proofs.Measure.MeasureGaloisNumberField61
public import Proofs.Measure.MeasureGaloisNumberField244

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs1279

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_9519 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
      (Fintype.card R.AuxStruct203 : ℝ) ≤ R.Z ∧ R.logCardDef_2 ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_step_22687 _ aux_sym_10075 aux_sym_1105 c B => ⟨8, fun AuxStruct101 R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ AuxStruct101.x := by linarith
  have hx0 : (0 : ℝ) < AuxStruct101.x := by linarith
  have ha := R.fld_404
  have h_step_54353 : 0 ≤ AuxStruct101.x ^ a := Real.rpow_nonneg hx0.le _
  have h_step_31342 : AuxStruct101.x ^ a ≤ AuxStruct101.x ^ (a + 3) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have aux_sym_5406 : 8 * AuxStruct101.x ^ (a + 3) ≤ AuxStruct101.x ^ (4 * (a + 30)) := by
    have h1 : AuxStruct101.x ^ (4 * (a + 30)) = AuxStruct101.x ^ (a + 3) * AuxStruct101.x ^ (3 * a + 117) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have h2 : AuxStruct101.x ^ (1 : ℝ) ≤ AuxStruct101.x ^ (3 * a + 117) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_one] at h2
    rw [h1]
    have : 0 ≤ AuxStruct101.x ^ (a + 3) := Real.rpow_nonneg hx0.le _
    nlinarith
  have aux_sym_2439 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.one_lt.le
  have h_step_40633 : (8 : ℝ) ≤ R.q₀ := by
    have hE : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    calc (8 : ℝ) ≤ AuxStruct101.x := hx
      _ = AuxStruct101.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ AuxStruct101.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 hE
      _ ≤ R.q₀ := R.fld_986
  have h_step_10053 : (2 : ℝ) ≤ Real.log R.q₀ := by
    have h_step_21241 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num) h_step_40633
    linarith
  have h_step_42876 : 0 < R.aux_sym_3124 := by
    unfold AuxNs3715.aux_sym_3124
    exact div_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) AuxStruct101.fld_2507) (by exact_mod_cast R.fld_972)
  have h_step_15280 : R.aux_sym_3124 ≤ 1 / 10 := by
    unfold AuxNs3715.aux_sym_3124
    have : AuxStruct101.η / R.M₀ ≤ AuxStruct101.η :=
      div_le_self (le_trans (Real.rpow_pos_of_pos hx0 _).le AuxStruct101.fld_2507) (by exact_mod_cast R.fld_972)
    linarith [AuxStruct101.fld_1681]
  have hpc : (R.aux_decl_444 : ℝ) ≤ 3 * R.auxDef_5804 := aux_le_lem_7306 h_step_42876 h_step_15280 (by simpa [AuxNs3715.auxDef_5804] using h_step_10053)
  have h_step_45126 : R.auxDef_5804 = Real.log R.q₀ := rfl
  have hlq : Real.log R.q₀ ≤ R.q₀ := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < R.q₀)]
  have hcard : (Fintype.card R.AuxStruct203 : ℝ) = AuxStruct101.N + AuxStruct101.I * R.aux_decl_444 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hP : (Fintype.card R.AuxStruct203 : ℝ) ≤ 4 * AuxStruct101.x ^ a * R.q₀ := by
    rw [hcard]
    have h_step_10880 : (R.aux_decl_444 : ℝ) ≤ 3 * R.q₀ := by linarith
    have h_step_17343 : (0 : ℝ) ≤ R.aux_decl_444 := Nat.cast_nonneg _
    have h1 : (AuxStruct101.N : ℝ) + AuxStruct101.I * R.aux_decl_444 ≤ AuxStruct101.x ^ a + AuxStruct101.x ^ a * (3 * R.q₀) :=
      add_le_add AuxStruct101.aux_sym_9794 (mul_le_mul AuxStruct101.aux_sym_4974 h_step_10880 h_step_17343 h_step_54353)
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_2439 h_step_54353]
  have aux_sym_5944 : AuxStruct101.x ^ (4 * (a + 30)) * R.q₀ ≤ R.Z := by
    have hg : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have hq : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ aux_sym_2439 (by omega)
    have := R.alg_hom_card_fld
    have hxp : 0 ≤ AuxStruct101.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [mul_le_mul_of_nonneg_left hq hxp]
  have h_step_49011 : (0 : ℝ) ≤ R.q₀ := by linarith
  have h_step_3016 : 0 ≤ AuxStruct101.x ^ (a + 3) := Real.rpow_nonneg hx0.le _
  have hmid : 4 * AuxStruct101.x ^ a * R.q₀ ≤ AuxStruct101.x ^ (4 * (a + 30)) * R.q₀ := by
    nlinarith [mul_le_mul_of_nonneg_right h_step_31342 h_step_49011, mul_le_mul_of_nonneg_right aux_sym_5406 h_step_49011,
      mul_nonneg h_step_3016 h_step_49011]
  have hd : (Fintype.card AuxStruct101.w.D : ℝ) ≤ AuxStruct101.x := by
    have hdc : (Fintype.card AuxStruct101.w.D : ℝ) ≤ AuxStruct101.w.aux_sym_9065 := AuxStruct101.w.fld_2853.aux_sym_2988
    have aux_sym_446 := AuxStruct101.aux_sym_4392.aux_sym_5715
    have h_step_13788 : Real.log AuxStruct101.x ≤ AuxStruct101.x := by linarith [Real.log_le_sub_one_of_pos hx0]
    rcases le_or_gt 1 AuxStruct101.w.aux_sym_9065 with h1 | h1
    · have : AuxStruct101.w.aux_sym_9065 ≤ AuxStruct101.w.aux_sym_9065 ^ 10 := le_self_pow₀ h1 (by norm_num)
      linarith
    · linarith
  refine ⟨by linarith, ?_⟩
  have hx3 : AuxStruct101.x ^ (a + 3) = AuxStruct101.x ^ a * AuxStruct101.x ^ 3 := by
    rw [Real.rpow_add hx0]; congr 1; exact_mod_cast Real.rpow_natCast AuxStruct101.x 3
  have hP0 : (0 : ℝ) ≤ Fintype.card R.AuxStruct203 := Nat.cast_nonneg _
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card AuxStruct101.w.D := Nat.cast_nonneg _
  have h_step_49658 : 0 ≤ Real.log AuxStruct101.q := le_trans (sq_nonneg _) AuxStruct101.log_fld_26
  have h4 : 0 ≤ 4 * AuxStruct101.x ^ a * R.q₀ := by positivity
  have hH : R.logCardDef_2 ≤ 4 * AuxStruct101.x ^ a * R.q₀ * AuxStruct101.x * (2 * AuxStruct101.x ^ 2) := by
    unfold AuxNs3715.logCardDef_2
    exact mul_le_mul (mul_le_mul hP hd aux_sym_6653 h4) AuxStruct101.aux_sym_1894 h_step_49658 (mul_nonneg h4 hx0.le)
  have h_step_21241 : 4 * AuxStruct101.x ^ a * R.q₀ * AuxStruct101.x * (2 * AuxStruct101.x ^ 2) = 8 * AuxStruct101.x ^ (a + 3) * R.q₀ := by
    rw [hx3]; ring
  nlinarith [mul_le_mul_of_nonneg_right aux_sym_5406 h_step_49011]

end aux_sym_10207.AuxNs1279
