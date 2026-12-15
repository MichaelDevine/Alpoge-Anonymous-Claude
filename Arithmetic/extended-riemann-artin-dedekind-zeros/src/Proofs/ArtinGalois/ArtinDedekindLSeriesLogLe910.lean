module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois942
public import Proofs.ArtinGalois.ArtinDedekindLSeriesExpIff6
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticLe
public import Proofs.ArtinGalois.QuantitativeArtinGaloisLePart17

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1772.ArtinGaloisNs552

theorem log_le_lem_910 (C : ℝ) (hC : 0 ≤ C) :
    ∃ x₂ : ℝ, 4 ≤ x₂ ∧ ∀ x : ℝ, x₂ ≤ x → (x + 2) * (C * Real.log x) ≤ x ^ 2 := by
  refine ⟨max 4 ((4 * C) ^ 2), le_max_left _ _, fun x hx => ?_⟩
  have h_le_hyp_7894 : 4 ≤ x := (le_max_left _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0
  have diff_on_diff_exists_lem_8 : Real.log x ≤ 2 * Real.sqrt x := by
    have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith))
    rw [Real.log_sqrt hx0] at h1
    linarith
  have hsC : 4 * C ≤ Real.sqrt x := by
    calc 4 * C = Real.sqrt ((4 * C) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt x := Real.sqrt_le_sqrt ((le_max_right _ _).trans hx)
  calc (x + 2) * (C * Real.log x) ≤ (2 * x) * (C * (2 * Real.sqrt x)) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 hC)
          (mul_nonneg hC (Real.log_nonneg (by linarith))) (by linarith)
    _ = 4 * C * Real.sqrt x * x := by ring
    _ ≤ Real.sqrt x * Real.sqrt x * x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsC hs0) hx0
    _ = x ^ 2 := by rw [hss]; ring

theorem artin_galois_le_lem_2914 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ (bi : Fin ArtinGaloisNs846.I × Fin R.poly_coeff_mem_of_mvpoly_lem) (τ : L ≃ₐ[ℚ] L),
      Nonempty (haveI := ArtinGaloisNs846.val_fld_724; ArtinGaloisNs846.w.ArtinGaloisNs814 R.sc'.ω τ ArtinGaloisNs846.q ArtinGaloisNs846.sc.n (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S (.inr bi)) τ)
        (ArtinGaloisNs846.x ^ ((a + 12) * cH)) (ArtinGaloisNs846.h * ArtinGaloisNs846.x ^ (-(10 * a + 79))) (ArtinGaloisNs846.x ^ (-(20 * (a + 12)))) R.sc'.τ
        (ArtinGaloisNs846.x ^ (-(20 * (a + 12))))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := ArtinGaloisNs1772.ArtinGaloisNs2010.exp_le_lem_196 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₀ h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₂, h_step_hyp_49126, hx₂⟩ := log_le_lem_910 (max B 0) (le_max_right _ _)
  refine ⟨max x₁ x₂, fun ArtinGaloisNs846 R hx bi τ => ?_⟩
  haveI := ArtinGaloisNs846.val_fld_724
  obtain ⟨g, h_step_hyp_28632, h_step_hyp_13492, h_step_hyp_21130, hgexp, h_step_hyp_8968⟩ := hx₁ ArtinGaloisNs846 R ((le_max_left _ _).trans hx) bi
  have ha₀ : ArtinGaloisNs846.a₀ = ArtinGaloisNs846.h * ArtinGaloisNs846.x := rfl
  rw [ha₀] at h_step_hyp_28632 h_step_hyp_13492
  have hxx : x₂ ≤ ArtinGaloisNs846.x := (le_max_right _ _).trans hx
  have h_le_hyp_7894 : 4 ≤ ArtinGaloisNs846.x := h_step_hyp_49126.trans hxx
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have hx1 : 1 ≤ ArtinGaloisNs846.x := by linarith
  have ha := R.prop_fld_306
  have hS := ArtinGaloisNs846.prime_val_lt_lem_2
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ArtinGaloisNs846.x ^ (a + 12) := ⟨_, rfl⟩
  have h_step_hyp_16180 : ArtinGaloisNs846.x ≤ T := by
    rw [hT]
    calc ArtinGaloisNs846.x = ArtinGaloisNs846.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ArtinGaloisNs846.x ^ (a + 12) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hx12 : ArtinGaloisNs846.x ^ (12 : ℕ) ≤ T := by
    rw [hT, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have val_fld_5822 : 1 ≤ T := hx1.trans h_step_hyp_16180
  have h_le_hyp_13692 : 100 ≤ T := by
    have : (100 : ℝ) ≤ ArtinGaloisNs846.x ^ (12 : ℕ) :=
      calc (100 : ℝ) ≤ 4 ^ 12 := by norm_num
        _ ≤ ArtinGaloisNs846.x ^ 12 := pow_le_pow_left₀ (by norm_num) h_le_hyp_7894 12
    linarith
  have h_step_hyp_60530 : 2 * ArtinGaloisNs846.x ^ 2 ≤ T := by
    have h : (2 : ℝ) ≤ ArtinGaloisNs846.x ^ 10 :=
      calc (2 : ℝ) ≤ 4 ^ 10 := by norm_num
        _ ≤ ArtinGaloisNs846.x ^ 10 := pow_le_pow_left₀ (by norm_num) h_le_hyp_7894 10
    have : 2 * ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ (12 : ℕ) :=
      calc 2 * ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ 10 * ArtinGaloisNs846.x ^ 2 := mul_le_mul_of_nonneg_right h (by positivity)
        _ = ArtinGaloisNs846.x ^ 12 := by ring
    linarith
  have h_step_hyp_19836 : ∀ k : ℕ, ArtinGaloisNs846.x ^ ((a + 12) * (k : ℝ)) = T ^ k := fun k => by
    rw [hT, Real.rpow_mul hx0.le, Real.rpow_natCast]
  have h_le_hyp_12366 : ArtinGaloisNs846.x ^ (-(20 * (a + 12))) = (T ^ 20)⁻¹ := by
    have e : (-(20 * (a + 12)) : ℝ) = -((a + 12) * ((20 : ℕ) : ℝ)) := by push_cast; ring
    rw [e, Real.rpow_neg hx0.le, h_step_hyp_19836]
  have h_lt_hyp_1290 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.prime_fld_4.pos
  have h_le_hyp_8398 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.one_lt.le
  have h_eq_hyp_2072 : T ^ cH * ArtinGaloisNs846.x ^ (10 * (a + 8)) ≤ R.q₀ := by
    rw [← h_step_hyp_19836 cH, ← Real.rpow_add hx0]
    exact R.prop_fld_724
  have h_le_hyp_6580 : 1 ≤ ArtinGaloisNs846.x ^ (10 * (a + 8)) := Real.one_le_rpow hx1 (by linarith)
  have h_le_hyp_9128 : 1 ≤ T ^ cH := one_le_pow₀ val_fld_5822
  have h_step_hyp_6192 : T ^ cH ≤ R.q₀ := le_trans (le_mul_of_one_le_right (le_trans zero_le_one h_le_hyp_9128) h_le_hyp_6580) h_eq_hyp_2072
  have h_le_hyp_6890 : T ≤ T ^ cH := le_self_pow₀ val_fld_5822 (Nat.one_le_iff_ne_zero.mp R.prop_fld_356)
  have hxq : ArtinGaloisNs846.x ≤ R.q₀ := h_step_hyp_16180.trans (h_le_hyp_6890.trans h_step_hyp_6192)
  have h_card_le_hyp_202 : T ≤ ArtinGaloisNs846.sc.T := by
    have hp : T ^ (cH + 1) ≤ ArtinGaloisNs846.sc.T := by rw [hT]; exact R.prop_fld_2082
    exact (le_self_pow₀ val_fld_5822 (Nat.succ_ne_zero cH)).trans hp
  have h_eq_hyp_9500 := ArtinGaloisNs846.sc.artin_galois_le_lem_1846
  have hc : cH ≤ c := R.prop_fld_2240
  have h_step_hyp_26740 : 1 ≤ ArtinGaloisNs846.h := le_trans (one_le_pow₀ (by linarith)) hS.prop_fld_1688
  have val_fld_588 : 1 ≤ R.Z := by linarith [R.prop_fld_1142]
  have h_step_hyp_5646 : R.Z ≤ ArtinGaloisNs846.h := le_trans (le_self_pow₀ val_fld_588 (by omega)) R.prop_fld_1728
  have hcard : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_step_hyp_58618 : (R.q₀ : ℝ) ^ 10 ≤ R.Z :=
    calc (R.q₀ : ℝ) ^ 10 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := pow_le_pow_right₀ h_le_hyp_8398 (by omega)
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * ArtinGaloisNs846.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx1 (by linarith))
      _ ≤ R.Z := R.card_le_fld_14
  have h_step_hyp_55652 : T ^ cH ≤ g.β := by
    refine le_trans ?_ h_step_hyp_28632
    rw [le_div_iff₀ (by positivity)]
    calc T ^ cH * (R.q₀ : ℝ) ^ 3 ≤ R.q₀ * (R.q₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_right h_step_hyp_6192 (by positivity)
      _ = (R.q₀ : ℝ) ^ 4 := by ring
      _ ≤ (R.q₀ : ℝ) ^ 10 := pow_le_pow_right₀ h_le_hyp_8398 (by norm_num)
      _ ≤ R.Z := h_step_hyp_58618
      _ ≤ ArtinGaloisNs846.h := h_step_hyp_5646
      _ ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.x := le_mul_of_one_le_right (by linarith) hx1
  have h_step_hyp_57952 : g.β ≤ ArtinGaloisNs846.h := h_step_hyp_13492.trans (by
    rw [div_le_iff₀ h_lt_hyp_1290]
    exact mul_le_mul_of_nonneg_left hxq (by linarith))
  have h_mem_hyp_3552 : g.β * T ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.sc.T := mul_le_mul h_step_hyp_57952 h_card_le_hyp_202 (by linarith) (by linarith)
  have deriv_coeff_nat_deg_le_lem_6 : (g.β * T) ^ cH ≤ (ArtinGaloisNs846.h * ArtinGaloisNs846.sc.T) ^ c :=
    (pow_le_pow_left₀ (mul_nonneg g.val_fld_5168.le (by linarith)) h_mem_hyp_3552 cH).trans
      (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le h_step_hyp_26740 (by linarith)) hc)
  have h_le_hyp_8168 : T ^ cH ≤ ArtinGaloisNs846.sc.T ^ c :=
    (pow_le_pow_left₀ (by linarith) h_card_le_hyp_202 cH).trans (pow_le_pow_right₀ (by linarith) hc)
  have hinv : (ArtinGaloisNs846.sc.T ^ c)⁻¹ ≤ (T ^ cH)⁻¹ := inv_anti₀ (lt_of_lt_of_le zero_lt_one h_le_hyp_9128) h_le_hyp_8168
  have prop_fld_2202 : ArtinGaloisNs846.w.artinGaloisDef_1328 ^ 10 ≤ T := by
    have := Real.log_le_sub_one_of_pos hx0
    linarith [hS.artin_galois_le_lem_1856]
  have hY := AnalyticZeroFree.CoreArithmeticNs326.core_arithmetic_le_lem_1380 ArtinGaloisNs846.sc
  have hn : (ArtinGaloisNs846.sc.n : ℝ) < ArtinGaloisNs846.x + 1 := by rw [hS.n_eq]; exact Nat.ceil_lt_add_one hx0.le
  have h_log_le_hyp_808 : 0 ≤ Real.log ArtinGaloisNs846.sc.Y := Real.log_nonneg (by linarith [hY.2])
  have h_log_lt_hyp_58 : 0 ≤ Real.log ArtinGaloisNs846.x := Real.log_nonneg hx1
  have h_log_le_hyp_456 : Real.log ArtinGaloisNs846.sc.Y ≤ max B 0 * Real.log ArtinGaloisNs846.x :=
    hS.log_le_fld_68.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_log_lt_hyp_58)
  have hn1 : ((ArtinGaloisNs846.sc.n : ℝ) + 1) * Real.log ArtinGaloisNs846.sc.Y ≤ ArtinGaloisNs846.x ^ 2 :=
    (mul_le_mul (by linarith) h_log_le_hyp_456 h_log_le_hyp_808 (by linarith)).trans (hx₂ _ hxx)
  have h_step_hyp_63368 : (ArtinGaloisNs846.sc.n : ℝ) * Real.log ArtinGaloisNs846.sc.Y ≤ T := by
    have e : ((ArtinGaloisNs846.sc.n : ℝ) + 1) * Real.log ArtinGaloisNs846.sc.Y = ArtinGaloisNs846.sc.n * Real.log ArtinGaloisNs846.sc.Y + Real.log ArtinGaloisNs846.sc.Y := by ring
    nlinarith [sq_nonneg ArtinGaloisNs846.x]
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < ArtinGaloisNs846.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ArtinGaloisNs846.q)
  have h_step_hyp_32994 : ArtinGaloisNs846.sc.Y ^ (ArtinGaloisNs846.sc.n + 1) ≤ ArtinGaloisNs846.q := by
    rw [← Real.log_le_log_iff (pow_pos (by linarith [hY.2]) _) polynomial_rings_eq_lem_1442, Real.log_pow]
    push_cast
    linarith [ArtinGaloisNs846.log_le_fld_28]
  have h_le_hyp_13484 : (g.β * T) ^ cH ≤ ArtinGaloisNs846.sc.Y := (deriv_coeff_nat_deg_le_lem_6.trans hS.convex_measure_le_lem_1784).trans hY.1
  have h_step_hyp_10548 : ArtinGaloisNs846.sc.Y ^ ArtinGaloisNs846.sc.n * (g.β * T) ^ cH ≤ ArtinGaloisNs846.q :=
    calc ArtinGaloisNs846.sc.Y ^ ArtinGaloisNs846.sc.n * (g.β * T) ^ cH ≤ ArtinGaloisNs846.sc.Y ^ ArtinGaloisNs846.sc.n * ArtinGaloisNs846.sc.Y :=
          mul_le_mul_of_nonneg_left h_le_hyp_13484 (pow_nonneg (by linarith [hY.2]) _)
      _ = ArtinGaloisNs846.sc.Y ^ (ArtinGaloisNs846.sc.n + 1) := (pow_succ _ _).symm
      _ ≤ ArtinGaloisNs846.q := h_step_hyp_32994
  have h_exp_hyp_136 : (ArtinGaloisNs846.q : ℝ) ≤ Real.exp T :=
    calc (ArtinGaloisNs846.q : ℝ) = Real.exp (Real.log ArtinGaloisNs846.q) := (Real.exp_log polynomial_rings_eq_lem_1442).symm
      _ ≤ Real.exp T := Real.exp_le_exp.2 (ArtinGaloisNs846.log_eventually_lem_2.trans h_step_hyp_60530)
  let sc₁ := ArtinGaloisNs846.sc.IsCoreArithmeticEqPred1516 T h_step_hyp_63368 h_le_hyp_13692 h_card_le_hyp_202
  have hW : ArtinGaloisNs846.w.ArtinGaloisNs2642 cH sc₁ g sc₁.T := by
    refine ⟨⟨?_, hgexp.trans (show (2 : ℝ) ≤ T by linarith), h_step_hyp_55652, deriv_coeff_nat_deg_le_lem_6.trans hS.convex_measure_le_lem_1784, deriv_coeff_nat_deg_le_lem_6.trans hS.prop_fld_1558, hS.prop_fld_1294,
      fun P hP => ⟨(hS.thin P hP).1, (hS.thin P hP).2.trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hinv) (Nat.cast_nonneg _))⟩, hS.artin_galois_le_lem_1012⟩,
      AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs718.mono ArtinGaloisNs846.w hinv hS.val_fld_2066, prop_fld_2202⟩
    show (g.K : ℝ) ≤ T
    rw [hT]
    exact h_step_hyp_21130
  obtain ⟨ζ⟩ := R.artin_galois_ne_lem_14 τ sc₁ g hW (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S (.inr bi)) τ) ArtinGaloisNs846.q (h_step_hyp_8968 τ).1 (h_step_hyp_8968 τ).2.1 (h_step_hyp_8968 τ).2.2
    h_step_hyp_10548 h_exp_hyp_136
  have h_step_hyp_49958 : 100 ≤ R.sc'.T := R.sc'.artin_galois_le_lem_1846
  have h_step_hyp_24714 : 0 < R.sc'.T := by linarith
  have h_card_hyp_30 : 1 ≤ convexMeasureDef_830 := by
    rcases Nat.eq_zero_or_pos convexMeasureDef_830 with h0 | h0
    · have h1 : R.Z ^ convexMeasureDef_830 = 1 := by
        rw [show R.Z ^ convexMeasureDef_830 = R.Z ^ 0 from congrArg (R.Z ^ ·) h0, pow_zero]
      linarith [R.prop_fld_284]
    · exact h0
  have h_le_hyp_10282 : R.Z ≤ R.sc'.T := by
    rw [R.prop_fld_284]
    exact le_self_pow₀ val_fld_588 (by omega)
  have matrix_linear_eq_zero_lem_1192 : R.sc'.e ≤ (R.sc'.T ^ 4)⁻¹ := by
    rw [R.e'_eq]
    exact inv_anti₀ (pow_pos h_step_hyp_24714 4) (pow_le_pow_right₀ (by linarith) R.prop_fld_838)
  have hτ' : R.sc'.τ ≤ (R.sc'.T ^ 20)⁻¹ := by
    have coeff_ne_zero_of_val_lem : R.sc'.T ≠ 0 := h_step_hyp_24714.ne'
    calc R.sc'.τ ≤ (R.sc'.e / R.sc'.T) ^ 4 := R.sc'.prop_fld_2020
      _ ≤ ((R.sc'.T ^ 4)⁻¹ / R.sc'.T) ^ 4 :=
          pow_le_pow_left₀ (div_nonneg R.sc'.polynomial_rings_lt_lem_40.le h_step_hyp_24714.le) (div_le_div_of_nonneg_right matrix_linear_eq_zero_lem_1192 h_step_hyp_24714.le) 4
      _ = (R.sc'.T ^ 20)⁻¹ := by field_simp
  have h_ne_zero_hyp_2010 : T ^ 10 ≤ R.sc'.T :=
    (pow_le_pow_left₀ (by linarith) (h_le_hyp_6890.trans h_step_hyp_6192) 10).trans (h_step_hyp_58618.trans h_le_hyp_10282)
  have h_eq_hyp_6070 : T ^ (4 * 20 + 4) ≤ R.sc'.T ^ 20 :=
    calc T ^ (4 * 20 + 4) ≤ T ^ (10 * 20) := pow_le_pow_right₀ val_fld_5822 (by norm_num)
      _ = (T ^ 10) ^ 20 := pow_mul _ _ _
      _ ≤ R.sc'.T ^ 20 := pow_le_pow_left₀ (pow_nonneg (by linarith) _) h_ne_zero_hyp_2010 20
  have hτ : R.sc'.τ ≤ (T ^ (4 * 20 + 4))⁻¹ :=
    hτ'.trans (inv_anti₀ (pow_pos (by linarith) _) h_eq_hyp_6070)
  have hxe : ArtinGaloisNs846.x ^ (-(10 * a + 79)) * ArtinGaloisNs846.x ^ (10 * (a + 8)) = ArtinGaloisNs846.x := by
    rw [← Real.rpow_add hx0, show -(10 * a + 79) + 10 * (a + 8) = (1 : ℝ) by ring, Real.rpow_one]
  have hB : g.β * T ^ cH ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.x ^ (-(10 * a + 79)) :=
    calc g.β * T ^ cH ≤ (ArtinGaloisNs846.h * ArtinGaloisNs846.x / R.q₀) * T ^ cH :=
          mul_le_mul_of_nonneg_right h_step_hyp_13492 (pow_nonneg (by linarith) _)
      _ ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.x ^ (-(10 * a + 79)) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ h_lt_hyp_1290]
          calc ArtinGaloisNs846.h * ArtinGaloisNs846.x * T ^ cH
              = ArtinGaloisNs846.h * (ArtinGaloisNs846.x ^ (-(10 * a + 79)) * (T ^ cH * ArtinGaloisNs846.x ^ (10 * (a + 8)))) := by
                rw [show ArtinGaloisNs846.x ^ (-(10 * a + 79)) * (T ^ cH * ArtinGaloisNs846.x ^ (10 * (a + 8))) =
                  T ^ cH * (ArtinGaloisNs846.x ^ (-(10 * a + 79)) * ArtinGaloisNs846.x ^ (10 * (a + 8))) by ring, hxe]
                ring
            _ ≤ ArtinGaloisNs846.h * (ArtinGaloisNs846.x ^ (-(10 * a + 79)) * R.q₀) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left h_eq_hyp_2072 (Real.rpow_nonneg hx0.le _)) (by linarith)
            _ = ArtinGaloisNs846.h * ArtinGaloisNs846.x ^ (-(10 * a + 79)) * R.q₀ := by ring
  rw [R.prop_fld_1090]
  obtain ⟨ζ', -⟩ := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs814.mono ArtinGaloisNs846.w ζ (h_step_hyp_19836 cH).ge hB h_le_hyp_12366.ge hτ h_le_hyp_12366.ge
  exact ⟨ζ'⟩

end ArtinGaloisNs1772.ArtinGaloisNs552

end ArtinDedekindLSeries
