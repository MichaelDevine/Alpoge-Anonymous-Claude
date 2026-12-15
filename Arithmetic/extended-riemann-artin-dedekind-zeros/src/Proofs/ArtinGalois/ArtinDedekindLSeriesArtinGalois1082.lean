module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois942
public import Proofs.ArtinGalois.ArtinGaloisNs350ArtinGaloisCard
public import Proofs.ArtinGalois.ArtinDedekindLSeriesExpIff6
public import Proofs.ArtinGalois.ArtinDedekindLSeriesLogLe910
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs1672ArtinGaloisEq
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart5
public import Proofs.ArtinGalois.QuantitativeCardLt12
public import Proofs.CoreArithmetic.CoreArithmeticNs3338CoreArithmeticLe
public import Proofs.ArtinGalois.QuantitativeZmodNePrime
public import Proofs.ArtinGalois.ArtinGaloisNs2600ArtinGaloisEq

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open ArtinGaloisNs1772.CoreArithmeticNs3338

namespace ArtinGaloisNs1772.ArtinGaloisNs2736


set_option maxHeartbeats 800000 in
theorem artin_galois_prop_lem_1082 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
    ∀ bi : Fin ArtinGaloisNs846.I × Fin R.poly_coeff_mem_of_mvpoly_lem,
      (haveI := ArtinGaloisNs846.val_fld_724; R.ℛ.matrix_linear_exists_lem_470 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S (.inr bi))) ArtinGaloisNs846.q (X (.inr bi))).integrable_integral_eq_of_tendsto_lem = 0 ∧
      ArtinGaloisNs846.w.ConvexMeasureNs14 (haveI := ArtinGaloisNs846.val_fld_724; R.ℛ.matrix_linear_exists_lem_470 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S (.inr bi))) ArtinGaloisNs846.q (X (.inr bi)))
        (ArtinGaloisNs846.x ^ ((a + 12) * (cH + 1))) (ArtinGaloisNs846.h * ArtinGaloisNs846.x ^ (-(10 * a + 70))) (ArtinGaloisNs846.x ^ (-(2 * a + 20))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := ArtinGaloisNs1672.core_arithmetic_eq_lem_24 (L := L) β₀ A a K₀ Q cH
  obtain ⟨cG, hG⟩ := ArtinGaloisNs2010.exp_le_lem_196 (L := L) β₀ A a K₀ Q cH
  obtain ⟨linearRecurrenceDef_38, matrix_eq_zero_lem_168⟩ := ArtinGaloisNs552.artin_galois_le_lem_2914 hH β₀ A a K₀ Q cH
  refine ⟨max cF (max cG linearRecurrenceDef_38), fun h_le_hyp_6298 hc convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨polynomial_rings_eq_lem_7034, h_lt_hyp_1158⟩ := hF h_le_hyp_6298 (le_trans (le_max_left _ _) hc) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨h_step_hyp_58310, h_step_hyp_8276⟩ := hG h_le_hyp_6298 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨h_le_hyp_14828, h_step_hyp_11276⟩ := matrix_eq_zero_lem_168 h_le_hyp_6298 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max (max polynomial_rings_eq_lem_7034 h_step_hyp_58310) (max h_le_hyp_14828 (100000 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1))),
    fun ArtinGaloisNs846 R hx X artinGaloisDef_1172 h_ideal_le_hyp_2 bi => ?_⟩
  have := ArtinGaloisNs846.val_fld_724
  have hxF : polynomial_rings_eq_lem_7034 ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_step_hyp_56972 : h_step_hyp_58310 ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxJ : h_le_hyp_14828 ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxd : 100000 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ ArtinGaloisNs846.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  rw [← hd] at hxd
  obtain ⟨-, -, -, h_step_hyp_36928, h_step_hyp_14174, -⟩ := h_lt_hyp_1158 ArtinGaloisNs846 R hxF
  obtain ⟨g, -, -, -, -, h_mem_hyp_1824⟩ := h_step_hyp_8276 ArtinGaloisNs846 R h_step_hyp_56972 bi
  have J := fun τ => (h_step_hyp_11276 ArtinGaloisNs846 R hxJ bi τ).some
  have h_det_hyp_82 : MatrixLinearNs1134 (X (.inr bi)) := R.artin_galois_prop_lem_736 h_ideal_le_hyp_2 (.inr bi)
  have h_le_hyp_7720 : 1 ≤ d := by rw [hd]; exact Fintype.card_pos
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast h_le_hyp_7720
  have hx1 : 1 ≤ ArtinGaloisNs846.x := by linarith
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have hdx : 8 * (d : ℝ) ≤ ArtinGaloisNs846.x := by linarith
  have ha : 0 ≤ a := R.prop_fld_306
  have hD1 : (1 : ℝ) ≤ Fintype.card ArtinGaloisNs846.w.D := by exact_mod_cast ArtinGaloisNs846.w.card_le_lem_8
  have h_card_le_hyp_312 : (Fintype.card ArtinGaloisNs846.w.D : ℝ) ≤ ArtinGaloisNs846.w.artinGaloisDef_1328 := ArtinGaloisNs846.w.finrank_card_le_lem_22
  have h_ne_hyp_148 : 1 ≤ ArtinGaloisNs846.w.artinGaloisDef_1328 := hD1.trans h_card_le_hyp_312
  have h_log_hyp_534 : Real.log ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have h_log_le_hyp_260 : ArtinGaloisNs846.w.artinGaloisDef_1328 ≤ ArtinGaloisNs846.x := by
    have h1 : ArtinGaloisNs846.w.artinGaloisDef_1328 ≤ ArtinGaloisNs846.w.artinGaloisDef_1328 ^ 10 := le_self_pow₀ h_ne_hyp_148 (by norm_num)
    have h2 := ArtinGaloisNs846.prime_val_lt_lem_2.artin_galois_le_lem_1856
    linarith
  have h_coeff_ne_zero_hyp_14 : (Fintype.card ArtinGaloisNs846.w.D : ℝ) ≤ ArtinGaloisNs846.x := h_card_le_hyp_312.trans h_log_le_hyp_260
  have h_le_hyp_9648 : 100 ≤ R.Z := R.prop_fld_1142
  have val_fld_588 : 1 ≤ R.Z := by linarith
  have hh : R.Z ^ 100 ≤ ArtinGaloisNs846.h := (pow_le_pow_right₀ val_fld_588 (by omega)).trans R.prop_fld_1728
  have h_step_hyp_26740 : 1 ≤ ArtinGaloisNs846.h := (one_le_pow₀ val_fld_588).trans hh
  have hc1 : 1 ≤ c := R.prop_fld_356.trans R.prop_fld_2240
  have h_le_hyp_13692 : 100 ≤ ArtinGaloisNs846.sc.T := ArtinGaloisNs846.sc.artin_galois_le_lem_1846
  have h_le_hyp_4734 : 1 ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 (by linarith)
  have h_step_hyp_54106 : ArtinGaloisNs846.h * ArtinGaloisNs846.sc.T ≤ ArtinGaloisNs846.sc.G := (le_self_pow₀ h_le_hyp_4734 (by omega)).trans ArtinGaloisNs846.prime_val_lt_lem_2.prop_fld_2206
  have h_log_le_hyp_534 : ArtinGaloisNs846.h * ArtinGaloisNs846.sc.T ≤ ArtinGaloisNs846.sc.lo := (le_self_pow₀ h_le_hyp_4734 (by omega)).trans ArtinGaloisNs846.prime_val_lt_lem_2.convex_measure_le_lem_1784
  have h_le_hyp_7142 : 1 ≤ ArtinGaloisNs846.sc.ω.Λ := (one_le_pow₀ h_le_hyp_4734).trans ArtinGaloisNs846.prime_val_lt_lem_2.prop_fld_1558
  have h_le_hyp_8398 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.one_lt.le
  have hxp : 1 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have h_step_hyp_8958 : ArtinGaloisNs846.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ h_le_hyp_8398
    calc ArtinGaloisNs846.x ^ (4 * (a + 30)) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * ArtinGaloisNs846.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_left (by linarith) h1
      _ ≤ R.Z := R.card_le_fld_14
  have h_step_hyp_54742 : ArtinGaloisNs846.x ≤ R.Z := by
    have : ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := by
      conv_lhs => rw [← Real.rpow_one ArtinGaloisNs846.x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  have h_le_hyp_6776 : 0 ≤ 4 * (a + 30) := by linarith
  have h_eq_hyp_1636 : ArtinGaloisNs846.x ^ (10 * a + 70) ≤ R.Z ^ 3 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (core_arithmetic_le_lem_3148 hx1 h_le_hyp_6776 h_step_hyp_8958 3)
  have h_step_hyp_29356 : ArtinGaloisNs846.x ^ (20 * (a + 12)) ≤ R.Z ^ 5 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (core_arithmetic_le_lem_3148 hx1 h_le_hyp_6776 h_step_hyp_8958 5)
  have hP2 : ArtinGaloisNs846.x ^ (8 * a + 240) ≤ R.Z ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (core_arithmetic_le_lem_3148 hx1 h_le_hyp_6776 h_step_hyp_8958 2)
  have h_step_hyp_29050 : ArtinGaloisNs846.x ^ ((a + 12) * cH) ≤ R.q₀ :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans R.prop_fld_724
  have h_le_hyp_15416 : (R.q₀ : ℝ) ≤ R.Z := by
    have h1 : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      le_self_pow₀ h_le_hyp_8398 (by have := Fintype.card_pos (α := L ≃ₐ[ℚ] L); omega)
    calc (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := h1
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * ArtinGaloisNs846.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_right (by positivity) hxp
      _ ≤ R.Z := R.card_le_fld_14
  have h_le_hyp_10916 : ArtinGaloisNs846.x ^ ((a + 12) * cH) ≤ R.Z := h_step_hyp_29050.trans h_le_hyp_15416
  have h_le_hyp_7686 : 1 ≤ ArtinGaloisNs846.x ^ ((a + 12) * cH) :=
    Real.one_le_rpow hx1 (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have h_step_hyp_49958 : 100 ≤ R.sc'.T := R.sc'.artin_galois_le_lem_1846
  have h_step_hyp_24714 : 0 < R.sc'.T := by linarith
  have h_card_hyp_30 : 1 ≤ convexMeasureDef_830 := by
    rcases Nat.eq_zero_or_pos convexMeasureDef_830 with h0 | h0
    · have key : ∀ k : ℕ, k = 0 → R.Z ^ k = 1 := fun k hk => by rw [hk, pow_zero]
      have h := R.sc'.artin_galois_le_lem_1846
      have h2 : R.sc'.T = 1 := R.prop_fld_284.trans (key convexMeasureDef_830 h0)
      linarith
    · exact h0
  have h_le_hyp_14410 : R.Z ≤ R.sc'.T := by rw [R.prop_fld_284]; exact le_self_pow₀ val_fld_588 (by omega)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = R.sc'.T⁻¹ := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have h_sum_hyp_338 : s * R.sc'.T = 1 := by rw [hs]; exact inv_mul_cancel₀ h_step_hyp_24714.ne'
  have hs1 : s ≤ 1 / 100 := by rw [hs, one_div]; exact inv_anti₀ (by norm_num) h_step_hyp_49958
  have h_le_hyp_5684 : R.sc'.e ≤ s := by rw [hs, ← one_div]; exact R.sc'.tot_deg_le_lem_36
  have h_mem_hyp_4058 : R.sc'.τ ≤ s ^ 8 := by
    have h1 : R.sc'.e / R.sc'.T ≤ s ^ 2 := by
      rw [div_eq_mul_inv, ← hs, sq]; exact mul_le_mul_of_nonneg_right h_le_hyp_5684 hs0.le
    have h2 : 0 ≤ R.sc'.e / R.sc'.T := div_nonneg R.sc'.polynomial_rings_lt_lem_40.le h_step_hyp_24714.le
    calc R.sc'.τ ≤ (R.sc'.e / R.sc'.T) ^ 4 := R.sc'.prop_fld_2020
      _ ≤ (s ^ 2) ^ 4 := pow_le_pow_left₀ h2 h1 4
      _ = s ^ 8 := by rw [← pow_mul]
  have h_step_hyp_30140 : AnalyticZeroFree.coreArithmeticDef_620 (2 * R.sc'.τ) R.sc'.T ≤ 4 * s ^ 2 :=
    core_arithmetic_le_lem_3616 R.sc'.core_arithmetic_lt_lem_244.le hs0 hs1 h_sum_hyp_338 h_mem_hyp_4058
  have h_le_hyp_4928 : R.sc'.e ≤ s ^ 4 := by
    rw [R.e'_eq, hs, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) R.prop_fld_838)
  have h_ideal_eq_hyp_18 : R.sc'.e * R.sc'.T ^ 2 ≤ s ^ 2 := by
    have h : s ^ 4 * R.sc'.T ^ 2 = s ^ 2 := by
      calc s ^ 4 * R.sc'.T ^ 2 = s ^ 2 * (s * R.sc'.T) ^ 2 := by ring
        _ = s ^ 2 := by rw [h_sum_hyp_338]; ring
    rw [← h]; exact mul_le_mul_of_nonneg_right h_le_hyp_4928 (by positivity)
  have det_eq_lem_132 : s ^ 2 ≤ ArtinGaloisNs846.x ^ (-(8 * a + 240)) := by
    rw [Real.rpow_neg hx0.le, hs, inv_pow]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) (hP2.trans (pow_le_pow_left₀ (by linarith) h_le_hyp_14410 2))
  have hn : ArtinGaloisNs846.sc.n ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by
    have h_log_hyp_282 : 1 ≤ Real.log ArtinGaloisNs846.x := by
      rw [Real.le_log_iff_exp_le hx0]
      have := Real.exp_one_lt_d9
      linarith
    have h1 : ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 := le_mul_of_one_le_right hx0.le (one_le_pow₀ h_log_hyp_282)
    rw [ArtinGaloisNs846.prime_val_lt_lem_2.n_eq]
    exact Nat.ceil_mono h1
  have h_le_hyp_14110 : R.sc'.lo⁻¹ ≤ R.sc'.τ := by
    have h_ne_zero_hyp_1696 : 0 < R.val_fld_2746.β := by
      refine lt_of_lt_of_le ?_ R.exp_le_fld_4
      have : 0 < (R.q₀ : ℝ) := by linarith
      positivity
    have hxq : ArtinGaloisNs846.x ≤ (R.q₀ : ℝ) ^ 2 := by
      have h1 : ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x ^ ((a + 12) * cH + 10 * (a + 8)) := by
        conv_lhs => rw [← Real.rpow_one ArtinGaloisNs846.x]
        exact Real.rpow_le_rpow_of_exponent_le hx1
          (by have := mul_nonneg (by linarith : (0 : ℝ) ≤ a + 12) (Nat.cast_nonneg (α := ℝ) cH); linarith)
      exact h1.trans (R.prop_fld_724.trans (le_self_pow₀ h_le_hyp_8398 (by norm_num)))
    have h_le_hyp_10894 : R.val_fld_2746.β ≤ R.sc'.lo := by
      rw [R.prop_fld_1988]
      have norm_le_lem_540 : 0 < (R.q₀ : ℝ) ^ 2 := by positivity
      have h1 : ArtinGaloisNs846.h * ArtinGaloisNs846.x / (R.q₀ : ℝ) ^ 2 ≤ ArtinGaloisNs846.h := by
        rw [div_le_iff₀ norm_le_lem_540]; nlinarith
      have h2 : ArtinGaloisNs846.h ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
      linarith [R.prop_fld_868]
    exact (inv_anti₀ h_ne_zero_hyp_1696 h_le_hyp_10894).trans R.val_fld_5282.1.1.2
  have h_eq_hyp_4374 : ∀ P ∈ R.sc'.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : towerBound → ZMod ((P : ℕ) ^ ArtinGaloisNs846.sc.n),
      ArtinGaloisNs846.w.ConvexMeasureNs1418 P ArtinGaloisNs846.sc.n R.sc'.τ E (ArtinGaloisNs846.w.artinGaloisDef_1058 τ (X (.inr bi))) := by
    intro P hP τ
    have : NeZero ((P : ℕ) ^ ArtinGaloisNs846.sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h_step_hyp_36616 : P ∈ ArtinGaloisNs846.w.IsMultiplicativeSpectrumPoint := ArtinGaloisNs846.prime_val_lt_lem_2.val_fld_2066.2.1 (by rw [← R.prop_fld_1090]; exact hP)
    have h_step_hyp_49020 : (P : ℝ) ≤ R.sc'.Y := (R.sc'.computable_exists_lem_38 P hP).2
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
    have h_le_hyp_11368 : 1 ≤ R.sc'.Y := hP1.trans h_step_hyp_49020
    have h_le_hyp_3136 : 1 ≤ R.sc'.lo := by rw [R.prop_fld_1988]; linarith
    have h_mem_hyp_3346 : ((P : ℝ) ^ ArtinGaloisNs846.sc.n) * R.sc'.lo ≤ ArtinGaloisNs846.q :=
      (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by linarith) h_step_hyp_49020 _).trans (pow_le_pow_right₀ h_le_hyp_11368 hn))
        (by linarith)).trans h_step_hyp_14174.1
    have h_ne_zero_hyp_1918 : 0 ≤ (P : ℝ) ^ ArtinGaloisNs846.sc.n := by positivity
    have hm : (P : ℕ) ^ ArtinGaloisNs846.sc.n ≤ ArtinGaloisNs846.q := by
      have h : ((P : ℝ) ^ ArtinGaloisNs846.sc.n) ≤ ArtinGaloisNs846.q := (le_mul_of_one_le_right h_ne_zero_hyp_1918 h_le_hyp_3136).trans h_mem_hyp_3346
      exact_mod_cast h
    obtain ⟨E, h_step_hyp_57612, h_step_hyp_29080⟩ := AnalyticZeroFree.Field.Quantitative.zmod_ne_of_prime_lem_2 ArtinGaloisNs846.w (β := τ) (σ := Unit) (q := fun _ => ArtinGaloisNs846.q)
      (X := fun _ => X (.inr bi)) (AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs2600.artin_galois_eq_lem_10488 h_det_hyp_82) h_step_hyp_36616 (n := ArtinGaloisNs846.sc.n) (fun _ => hm)
    refine ⟨E (), (convex_measure_iff_lem_316.mp h_step_hyp_57612).1 (), (h_step_hyp_29080 ()).trans ?_⟩
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < ArtinGaloisNs846.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ArtinGaloisNs846.q)
    show (((P : ℕ) ^ ArtinGaloisNs846.sc.n : ℕ) : ℝ) / (ArtinGaloisNs846.q : ℝ) ≤ R.sc'.τ
    rw [div_le_iff₀ polynomial_rings_eq_lem_1442]
    push_cast
    have h_le_hyp_15048 : 0 < R.sc'.lo := by linarith
    calc (P : ℝ) ^ ArtinGaloisNs846.sc.n = (P : ℝ) ^ ArtinGaloisNs846.sc.n * R.sc'.lo * R.sc'.lo⁻¹ := by field_simp
      _ ≤ ArtinGaloisNs846.q * R.sc'.lo⁻¹ := mul_le_mul_of_nonneg_right h_mem_hyp_3346 (inv_nonneg.2 h_le_hyp_15048.le)
      _ ≤ ArtinGaloisNs846.q * R.sc'.τ := mul_le_mul_of_nonneg_left h_le_hyp_14110 polynomial_rings_eq_lem_1442.le
      _ = R.sc'.τ * ArtinGaloisNs846.q := mul_comm _ _
  have h_le_hyp_13278 : 0 < ArtinGaloisNs846.x ^ (-(20 * (a + 12))) := Real.rpow_pos_of_pos hx0 _
  have h_le_hyp_3900 : ArtinGaloisNs846.x ^ (-(20 * (a + 12))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hx2 : ArtinGaloisNs846.x ^ (-2 : ℝ) = (ArtinGaloisNs846.x ^ 2)⁻¹ := by rw [Real.rpow_neg hx0.le, Real.rpow_two]
  have hε : ArtinGaloisNs846.x ^ (-(20 * (a + 12))) ≤ 1 / (20 * Fintype.card ArtinGaloisNs846.w.D) := by
    have h1 : ArtinGaloisNs846.x ^ (-(20 * (a + 12))) ≤ ArtinGaloisNs846.x ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [hx2] at h1
    rw [le_div_iff₀ (by positivity)]
    have h2 : 20 * (Fintype.card ArtinGaloisNs846.w.D : ℝ) ≤ ArtinGaloisNs846.x ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show (20 : ℝ) ≤ ArtinGaloisNs846.x by linarith) hx0.le
      rw [sq]; linarith
    calc ArtinGaloisNs846.x ^ (-(20 * (a + 12))) * (20 * Fintype.card ArtinGaloisNs846.w.D) ≤ (ArtinGaloisNs846.x ^ 2)⁻¹ * ArtinGaloisNs846.x ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have h_eq_hyp_6708 : ArtinGaloisNs846.x ^ ((a + 12) * ((cH : ℝ) + 1)) ≤ ArtinGaloisNs846.sc.T := by
    have h := R.prop_fld_2082
    rw [← Real.rpow_mul_natCast hx0.le] at h
    push_cast at h
    exact h
  have h_step_hyp_38272 : ArtinGaloisNs846.x ^ ((a + 12) * cH) ≤ max R.sc'.G ArtinGaloisNs846.sc.G :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [ha])).trans (h_eq_hyp_6708.trans (ArtinGaloisNs846.sc.polynomial_rings_le_lem_1844.trans (le_max_right _ _)))
  have h_step_hyp_18248 : ArtinGaloisNs846.h * ArtinGaloisNs846.x ^ (-(10 * a + 79)) ≤ max R.sc'.G ArtinGaloisNs846.sc.G := by
    have h1 : ArtinGaloisNs846.x ^ (-(10 * a + 79)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have h2 : ArtinGaloisNs846.h ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
    have h3 : ArtinGaloisNs846.h * ArtinGaloisNs846.x ^ (-(10 * a + 79)) ≤ ArtinGaloisNs846.h := mul_le_of_le_one_right (by linarith) h1
    exact h3.trans (h2.trans (h_step_hyp_54106.trans (le_max_right _ _)))
  have h_eq_hyp_8132 : (max R.sc'.G ArtinGaloisNs846.sc.G / R.sc'.e) ^ 20 ≤ R.sc'.ω.Λ := by
    rcases le_total R.sc'.G ArtinGaloisNs846.sc.G with h | h
    · rw [max_eq_right h, R.prop_fld_1090]
      have hee : ArtinGaloisNs846.sc.e ≤ R.sc'.e :=
        R.tot_deg_le_lem_36.trans (div_le_self R.sc'.polynomial_rings_lt_lem_40.le (one_le_pow₀ (by linarith)))
      have h_ne_zero_hyp_1506 : 0 ≤ ArtinGaloisNs846.sc.G := by linarith [ArtinGaloisNs846.sc.polynomial_rings_le_lem_1844]
      calc (ArtinGaloisNs846.sc.G / R.sc'.e) ^ 20 ≤ (ArtinGaloisNs846.sc.G / ArtinGaloisNs846.sc.e) ^ 20 :=
            pow_le_pow_left₀ (div_nonneg h_ne_zero_hyp_1506 R.sc'.polynomial_rings_lt_lem_40.le) (div_le_div_of_nonneg_left h_ne_zero_hyp_1506 ArtinGaloisNs846.sc.polynomial_rings_lt_lem_40 hee) 20
        _ ≤ ArtinGaloisNs846.sc.ω.Λ := ArtinGaloisNs846.sc.prop_fld_1558
    · rw [max_eq_left h]; exact R.sc'.prop_fld_1558
  have hdist := ArtinGaloisNs350.artin_galois_prop_of_card_lem_26 R.ℛ (by have := R.prop_fld_838; omega) (h_step_hyp_36928 (.inr bi)) h_step_hyp_14174 hn J
    (fun τ => (h_mem_hyp_1824 τ).1) h_le_hyp_3900 (le_max_left R.sc'.G ArtinGaloisNs846.sc.G) h_eq_hyp_8132 h_step_hyp_38272 h_step_hyp_18248 hε h_det_hyp_82 h_eq_hyp_4374
  have h_step_hyp_32558 : ∀ K : ℝ, K / (max 1 K) ^ 3 ≤ ArtinGaloisNs846.sc.ω.Λ := fun K => by
    have h1 : (1 : ℝ) ≤ max 1 K := le_max_left _ _
    have h2 : K ≤ (max 1 K) ^ 3 := (le_max_right _ _).trans (le_self_pow₀ h1 (by norm_num))
    exact (div_le_one_of_le₀ h2 (by positivity)).trans h_le_hyp_7142
  obtain ⟨hsum, -⟩ := ArtinGaloisNs846.w.convex_measure_eq_of_log_card_lem_10 (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (N := d)
    (by rw [hd, Finset.card_univ]) h_le_hyp_7720 (fun τ => (J τ).Y (X (.inr bi))) (fun _ => (1 : ℝ≥0)) ArtinGaloisNs846.sc.ω
    ArtinGaloisNs846.prime_val_lt_lem_2.val_fld_2066.2.1 (R₀ := ArtinGaloisNs846.x ^ ((a + 12) * cH)) (B₀ := ArtinGaloisNs846.h * ArtinGaloisNs846.x ^ (-(10 * a + 79)))
    (e₀ := ArtinGaloisNs846.x ^ (-(20 * (a + 12)))) (S := d * (ArtinGaloisNs846.x ^ ((a + 12) * cH) + 2))
    (fun τ _ => ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem ((J τ).coreArithmeticDef_824 _ h_det_hyp_82)) (fun τ _ => (J τ).approx _ h_det_hyp_82) (fun _ _ => le_rfl)
    h_le_hyp_7686 (mul_nonneg (by linarith) (Real.rpow_nonneg hx0.le _)) h_le_hyp_13278 h_le_hyp_3900
    (lt_of_lt_of_le one_pos (le_max_left _ _)) rfl (h_step_hyp_32558 _)
  simp only [one_smul] at hsum
  have happ := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs14.convex_measure_prop_lem_1040 ArtinGaloisNs846.w hsum hdist
  refine ⟨ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem (R.ℛ.coreArithmeticDef_824 (X (.inr bi)) (h_step_hyp_36928 (.inr bi)) h_step_hyp_14174 h_det_hyp_82),
    AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs14.mono ArtinGaloisNs846.w happ ?_ ?_ ?_⟩
  · exact core_arithmetic_eventually_lem_2 hx1 ha (Nat.cast_nonneg _) (by linarith) hdx
  · exact polynomial_rings_le_lem hx1 ha core_arithmetic_eq_lem_3242 hdx h_le_hyp_9648 hh h_step_hyp_54742 (by linarith) (h_log_le_hyp_260.trans h_step_hyp_54742) h_le_hyp_7686 h_le_hyp_10916 h_eq_hyp_1636 h_step_hyp_29356
  · exact combinatorics_graph_le_lem_848 (by linarith) ha (by linarith) (by linarith) h_coeff_ne_zero_hyp_14 (Real.sqrt_nonneg _) h_step_hyp_30140 h_ideal_eq_hyp_18 det_eq_lem_132

end ArtinGaloisNs1772.ArtinGaloisNs2736

end ArtinDedekindLSeries
