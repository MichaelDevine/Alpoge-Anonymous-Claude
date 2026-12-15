module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.ArtinGaloisNs498Measurable4
public import Proofs.ArtinGalois.ArtinGaloisNs498LogLe312
public import Proofs.ArtinGalois.ArtinGaloisNs3036LinIndepEq
public import Proofs.ArtinGalois.ArtinGaloisNs1672ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1672LogCardLePart2
public import Proofs.ArtinGalois.ArtinGaloisNs1672LogCardLe

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem ArtinGaloisNs1672.artin_galois_eq_zero_lem_634 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
      (R.IsZmodZmodExistsPred8 X).integrable_integral_eq_of_tendsto_lem = 0 ∧ (R.CoreArithmeticNs1604 X artinGaloisDef_1172).integrable_integral_eq_of_tendsto_lem = 0 ∧ (R.MatrixLinearNs1124 X artinGaloisDef_1172).integrable_integral_eq_of_tendsto_lem = 0 ∧
      (∀ v : R.supp → Fin ArtinGaloisNs846.I → SchemesCurvesNs564.ConvexMeasureNs1294 L, (∀ p b, (R.L' p).IsArtinGaloisExistsPred552 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (ArtinGaloisNs846.card_le_lem_296 p.1) (v p b)) →
        ∀ p : R.supp, (R.convexMeasureDef_140 p.1 p.2 (v p) X artinGaloisDef_1172).integrable_integral_eq_of_tendsto_lem = 0) ∧
      norm_integral_eq_of_measurable_lem (R.IsZmodZmodExistsPred8 X ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172) ^ 2 ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 ∧ norm_integral_eq_of_measurable_lem (R.MatrixLinearNs1124 X artinGaloisDef_1172) ^ 2 ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hc₁⟩ := ArtinGaloisNs498.core_arithmetic_prop_of_prime_lem_8 (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hc₂⟩ := ArtinGaloisNs498.coreArithmeticDef_60 (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ c₂, fun h_le_hyp_6298 h_le_hyp_5986 convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨x₁, hx₁⟩ := hc₁ h_le_hyp_6298 (le_of_max_le_left h_le_hyp_5986) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₂, hx₂⟩ := hc₂ h_le_hyp_6298 (le_of_max_le_right h_le_hyp_5986) convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨x₃, hx₃⟩ := Filter.eventually_atTop.1
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound (c := 1 / (3 * |B| + 1)) (by positivity))
  obtain ⟨x₄, h_dvd_hyp_48⟩ := Filter.eventually_atTop.1
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound (c := 1 / (32 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * convexMeasureDef_830 *
      |40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))| *
      |6 + 2 * ((a + 12) * cH + 10 * (a + 8))| + 1)) (by positivity))
  refine ⟨max (max x₄ (16 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * |6 + 2 * ((a + 12) * cH + 10 * (a + 8))|))
    (max (max x₁ x₂) (max (max 3 x₃) (2 * Fintype.card (L ≃ₐ[ℚ] L) * (6 + 2 * ((a + 12) * cH + 10 * (a + 8)))))),
    fun ArtinGaloisNs846 R hx X artinGaloisDef_1172 h_ideal_le_hyp_2 => ?_⟩
  have h_step_hyp_16150 := le_of_max_le_left hx
  replace hx := le_of_max_le_right hx
  have hxd : 2 * Fintype.card (L ≃ₐ[ℚ] L) * (6 + 2 * ((a + 12) * cH + 10 * (a + 8))) ≤ ArtinGaloisNs846.x :=
    le_trans (le_max_right _ _) (le_of_max_le_right hx)
  replace hx : max (max x₁ x₂) (max 3 x₃) ≤ ArtinGaloisNs846.x :=
    max_le (le_of_max_le_left hx) (le_trans (le_max_left _ _) (le_of_max_le_right hx))
  have hx3 : (3 : ℝ) ≤ ArtinGaloisNs846.x := le_trans (le_max_left _ _) (le_of_max_le_right hx)
  have h_le_hyp_13274 : x₃ ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) (le_of_max_le_right hx)
  have hT := hx₁ ArtinGaloisNs846 R (le_trans (le_max_left _ _) (le_of_max_le_left hx))
  have hS := hx₂ ArtinGaloisNs846 R (le_trans (le_max_right _ _) (le_of_max_le_left hx))
  have hx1 : (1 : ℝ) ≤ ArtinGaloisNs846.x := by linarith
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log ArtinGaloisNs846.x := Real.log_nonneg hx1
  have h_log_hyp_534 : Real.log ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x := le_trans (Real.log_le_sub_one_of_pos (by linarith)) (by linarith)
  have matrix_linear_iff_lem_194 : ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ 3 := by
    have : Real.log ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ 2 := pow_le_pow_left₀ diff_on_diff_exists_lem_8 h_log_hyp_534 2
    nlinarith
  have h1 : 1 ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by
    show 1 ≤ ⌈ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2⌉₊
    have hl : 0 < Real.log ArtinGaloisNs846.x := Real.log_pos (by linarith)
    exact Nat.one_le_iff_ne_zero.2 (by
      rw [Ne, Nat.ceil_eq_zero, not_le]; positivity)
  have h2 : ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ≤ R.sc'.n := by
    rw [R.n'_eq]
    apply Nat.ceil_mono
    have polynomial_rings_eq_lem_1442 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.prime_fld_4.one_lt.le)
    have hxp : ArtinGaloisNs846.x ^ (3 : ℝ) ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.prop_fld_306])
    have h3 : ArtinGaloisNs846.x ^ (3 : ℝ) = ArtinGaloisNs846.x ^ 3 := by exact_mod_cast Real.rpow_natCast ArtinGaloisNs846.x 3
    have hpos : 0 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := Real.rpow_nonneg (by linarith) _
    calc ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ 3 := matrix_linear_iff_lem_194
      _ = ArtinGaloisNs846.x ^ (3 : ℝ) := h3.symm
      _ ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := hxp
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * ArtinGaloisNs846.x ^ (4 * (a + 30)) := le_mul_of_one_le_left hpos polynomial_rings_eq_lem_1442
      _ ≤ R.Z := R.card_le_fld_14
  have hlo : (1 : ℝ) ≤ ArtinGaloisNs846.sc.lo := by
    have val_fld_588 : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.prop_fld_1142
    have hh : (1 : ℝ) ≤ ArtinGaloisNs846.h := le_trans (one_le_pow₀ val_fld_588) R.prop_fld_1728
    have val_fld_5822 : (1 : ℝ) ≤ ArtinGaloisNs846.sc.T := le_trans (by norm_num) ArtinGaloisNs846.sc.artin_galois_le_lem_1846
    exact le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hh val_fld_5822)) ArtinGaloisNs846.prime_val_lt_lem_2.convex_measure_le_lem_1784
  have h_step_hyp_25678 : (R.q' : ℝ) ≤ ArtinGaloisNs846.q := by
    have hc : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n := by simp [ArtinGaloisNs1672.q']
    have h_ne_zero_hyp_1986 : (0 : ℝ) ≤ R.q' := Nat.cast_nonneg _
    have h_log_le_hyp_540 : (1 : ℝ) ≤ ArtinGaloisNs846.sc.lo ^ 3 := one_le_pow₀ hlo
    calc (R.q' : ℝ) ≤ R.q' * ArtinGaloisNs846.sc.lo ^ 3 := le_mul_of_one_le_right h_ne_zero_hyp_1986 h_log_le_hyp_540
      _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n * ArtinGaloisNs846.sc.lo ^ 3 := by rw [hc]
      _ ≤ ArtinGaloisNs846.q := R.prop_fld_1184
  have val_fld_588 : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.prop_fld_1142
  have hZT : R.Z ≤ R.sc'.T := by
    rw [R.prop_fld_284]
    rcases Nat.eq_zero_or_pos convexMeasureDef_830 with h0 | h0
    · subst h0
      have := R.sc'.artin_galois_le_lem_1846
      rw [R.prop_fld_284, pow_zero] at this
      norm_num at this
    · exact le_self_pow₀ val_fld_588 h0.ne'
  have h_step_hyp_33460 : (Fintype.card ArtinGaloisNs846.w.D : ℝ) * (2 * ArtinGaloisNs846.x ^ 2) ≤ R.Z := by
    have hd : Fintype.card ArtinGaloisNs846.w.D = Fintype.card (L ≃ₐ[ℚ] L) := ArtinGaloisNs3036.galois_finrank_card_eq_lem_4 ArtinGaloisNs846.w.toConvexMeasureReductionNs
    rw [hd]
    set d := Fintype.card (L ≃ₐ[ℚ] L)
    have has_deriv_eq_lem_62 : (d : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * d) := by
      have h2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast (Nat.lt_two_pow_self).le
      have norm_le_lem_540 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.two_le
      calc (d : ℝ) ≤ (2 : ℝ) ^ d := h2
        _ ≤ (2 : ℝ) ^ (10 * d) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (R.q₀ : ℝ) ^ (10 * d) := pow_le_pow_left₀ (by norm_num) norm_le_lem_540 _
    have hx2 : 2 * ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := by
      have hxp : ArtinGaloisNs846.x ^ (3 : ℝ) ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [R.prop_fld_306])
      have h3 : ArtinGaloisNs846.x ^ (3 : ℝ) = ArtinGaloisNs846.x ^ 3 := by exact_mod_cast Real.rpow_natCast ArtinGaloisNs846.x 3
      have h23 : 2 * ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ 3 := by nlinarith
      calc 2 * ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ 3 := h23
        _ = ArtinGaloisNs846.x ^ (3 : ℝ) := h3.symm
        _ ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := hxp
    calc (d : ℝ) * (2 * ArtinGaloisNs846.x ^ 2) ≤ (R.q₀ : ℝ) ^ (10 * d) * ArtinGaloisNs846.x ^ (4 * (a + 30)) :=
          mul_le_mul has_deriv_eq_lem_62 hx2 (by positivity) (by positivity)
      _ ≤ R.Z := R.card_le_fld_14
  have hlq : Real.log ArtinGaloisNs846.q ≤ 2 * ArtinGaloisNs846.x ^ 2 := ArtinGaloisNs846.log_eventually_lem_2
  have hA2 : (Fintype.card ArtinGaloisNs846.w.D : ℝ) * Real.log ArtinGaloisNs846.q ≤ R.sc'.T := by
    have : (Fintype.card ArtinGaloisNs846.w.D : ℝ) * Real.log ArtinGaloisNs846.q ≤ (Fintype.card ArtinGaloisNs846.w.D : ℝ) * (2 * ArtinGaloisNs846.x ^ 2) :=
      mul_le_mul_of_nonneg_left hlq (Nat.cast_nonneg _)
    linarith
  have hA' : ∀ p : R.supp, ConvexMeasureNs1540 ArtinGaloisNs846.w R.sc' ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 R.q' := by
    intro p
    refine ⟨?_, ?_⟩
    · have hSd := (hS.1 p).2.1.1
      have h_le_hyp_11730 : (1 : ℝ) ≤ ((R.L' p).Υ : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have polynomial_rings_mem_of_mvpoly_poly_lem_170 : R.sc'.lo ^ 2 ≤ ((R.L' p).Υ : ℝ) := by
        have := (R.pl p.1 p.2).prop_fld_1228
        simpa [SchemesCurvesNs564.Υ, ArtinGaloisNs1672.L', ArtinGaloisNs1672.core_arithmetic_eq_lem_236, ArtinGaloisNs538.logSqrtDef_12] using this
      have h_step_hyp_56588 : (1 : ℝ) ≤ R.sc'.lo := by rw [R.prop_fld_1988]; exact hlo
      have h_le_hyp_15214 : R.sc'.lo ≤ ((R.L' p).Υ : ℝ) ^ 2 := by nlinarith
      rcases le_or_gt 0 (R.sc'.Y ^ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106) with hY | hY
      · exact le_trans (mul_le_mul_of_nonneg_left h_le_hyp_15214 hY) hSd
      · have : R.sc'.Y ^ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * R.sc'.lo ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hY.le (by linarith)
        exact le_trans this (Nat.cast_nonneg _)
    · have hpos : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have : Real.log R.q' ≤ Real.log ArtinGaloisNs846.q := Real.log_le_log hpos h_step_hyp_25678
      have : (Fintype.card ArtinGaloisNs846.w.D : ℝ) * Real.log R.q' ≤ (Fintype.card ArtinGaloisNs846.w.D : ℝ) * Real.log ArtinGaloisNs846.q :=
        mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
      linarith
  have hA : ConvexMeasureNs1540 ArtinGaloisNs846.w R.sc' ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.q := by
    refine ⟨?_, hA2⟩
    rw [R.Y'_eq, R.prop_fld_1988]
    set m := ArtinGaloisNs846.mvpolyPolyMvpolyDef_106
    set Y := ArtinGaloisNs846.sc.Y
    set lo := ArtinGaloisNs846.sc.lo
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ ArtinGaloisNs846.q := Nat.cast_nonneg _
    have h_step_hyp_3212 : lo ^ 3 ≤ ArtinGaloisNs846.q := by
      have h_eq_hyp_8490 : (1 : ℝ) ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast R.prime_fld.one_lt.le))
          (one_le_pow₀ (by exact_mod_cast R.prime_fld_4.one_lt.le))
      have h_ne_zero_hyp_608 : 0 ≤ lo ^ 3 := by positivity
      calc lo ^ 3 ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n * lo ^ 3 := le_mul_of_one_le_left h_ne_zero_hyp_608 h_eq_hyp_8490
        _ ≤ ArtinGaloisNs846.q := R.prop_fld_1184
    have h_eq_hyp_322 : 3 * B * Real.log ArtinGaloisNs846.x ^ 3 ≤ ArtinGaloisNs846.x := by
      have h := hx₃ ArtinGaloisNs846.x h_le_hyp_13274
      simp only [Real.norm_eq_abs, id] at h
      rw [abs_of_nonneg (show 0 ≤ Real.log ArtinGaloisNs846.x ^ 3 by positivity),
        abs_of_nonneg (show (0 : ℝ) ≤ ArtinGaloisNs846.x by linarith)] at h
      have hB : 3 * B ≤ 3 * |B| := by linarith [le_abs_self B]
      have h_log_le_hyp_540 : 0 ≤ Real.log ArtinGaloisNs846.x ^ 3 := by positivity
      have hc : 3 * |B| * (1 / (3 * |B| + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]; linarith
      calc 3 * B * Real.log ArtinGaloisNs846.x ^ 3 ≤ 3 * |B| * Real.log ArtinGaloisNs846.x ^ 3 := mul_le_mul_of_nonneg_right hB h_log_le_hyp_540
        _ ≤ 3 * |B| * (1 / (3 * |B| + 1) * ArtinGaloisNs846.x) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = (3 * |B| * (1 / (3 * |B| + 1))) * ArtinGaloisNs846.x := by ring
        _ ≤ 1 * ArtinGaloisNs846.x := mul_le_mul_of_nonneg_right hc (by linarith)
        _ = ArtinGaloisNs846.x := one_mul _
    have val_fld_1682 : 1 ≤ Real.log ArtinGaloisNs846.x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hm : (m : ℝ) ≤ 2 * ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 by positivity)
      have : 1 ≤ ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 := by nlinarith
      show ((⌈ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2⌉₊ : ℕ) : ℝ) ≤ _
      linarith
    have h_log_hyp_70 : ArtinGaloisNs846.x ^ 2 ≤ Real.log ArtinGaloisNs846.q := ArtinGaloisNs846.log_le_fld_28
    have matrix_linear_eq_lem_5150 : 3 * (m : ℝ) * Real.log |Y| ≤ 2 * Real.log ArtinGaloisNs846.q := by
      rw [Real.log_abs]
      have hY := ArtinGaloisNs846.prime_val_lt_lem_2.log_le_fld_68
      rcases le_or_gt B 0 with hB | hB
      · have : Real.log Y ≤ 0 := le_trans hY (mul_nonpos_of_nonpos_of_nonneg hB diff_on_diff_exists_lem_8)
        have : 3 * (m : ℝ) * Real.log Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) this
        nlinarith
      · calc 3 * (m : ℝ) * Real.log Y ≤ 3 * (m : ℝ) * (B * Real.log ArtinGaloisNs846.x) :=
              mul_le_mul_of_nonneg_left hY (by positivity)
          _ ≤ 3 * (2 * ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2) * (B * Real.log ArtinGaloisNs846.x) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 2 * ArtinGaloisNs846.x * (3 * B * Real.log ArtinGaloisNs846.x ^ 3) := by ring
          _ ≤ 2 * ArtinGaloisNs846.x * ArtinGaloisNs846.x := mul_le_mul_of_nonneg_left h_eq_hyp_322 (by positivity)
          _ ≤ 2 * Real.log ArtinGaloisNs846.q := by nlinarith
    rcases le_or_gt (Y ^ m * lo) 0 with hneg | hpos
    · exact le_trans hneg polynomial_rings_eq_lem_1442
    · have h_mem_hyp_2608 : Y ≠ 0 := by
        rintro h0
        rw [h0, zero_pow (by omega), zero_mul] at hpos
        exact lt_irrefl _ hpos
      have h_step_hyp_52078 : |Y| ^ (3 * m) ≤ (ArtinGaloisNs846.q : ℝ) ^ 2 := by
        have h_mem_hyp_2086 : (0 : ℝ) < ArtinGaloisNs846.q := by
          have : (1 : ℝ) ≤ ArtinGaloisNs846.q := by
            have := Real.add_one_le_exp (Real.log ArtinGaloisNs846.q)
            have polynomial_rings_eq_lem_774 : (0 : ℝ) < Real.log ArtinGaloisNs846.q := by nlinarith
            exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h => by simp [h] at polynomial_rings_eq_lem_774)
          linarith
        rw [← Real.exp_log (pow_pos (abs_pos.2 h_mem_hyp_2608) _), ← Real.exp_log (pow_pos h_mem_hyp_2086 2)]
        apply Real.exp_le_exp.2
        rw [Real.log_pow, Real.log_pow]
        push_cast
        linarith
      have h_step_hyp_36490 : (Y ^ m * lo) ^ 3 ≤ (ArtinGaloisNs846.q : ℝ) ^ 3 := by
        have h_eq_hyp_8490 : (Y ^ m) ^ 3 ≤ |Y| ^ (3 * m) := by
          rw [← pow_mul, mul_comm m 3]
          exact le_trans (le_abs_self _) (by rw [abs_pow])
        have h_le_hyp_15048 : 0 ≤ lo := by linarith
        calc (Y ^ m * lo) ^ 3 = (Y ^ m) ^ 3 * lo ^ 3 := by ring
          _ ≤ |Y| ^ (3 * m) * lo ^ 3 := mul_le_mul_of_nonneg_right h_eq_hyp_8490 (by positivity)
          _ ≤ (ArtinGaloisNs846.q : ℝ) ^ 2 * ArtinGaloisNs846.q := mul_le_mul h_step_hyp_52078 h_step_hyp_3212 (by positivity) (by positivity)
          _ = (ArtinGaloisNs846.q : ℝ) ^ 3 := by ring
      exact le_of_pow_le_pow_left₀ (by norm_num) polynomial_rings_eq_lem_1442 h_step_hyp_36490
  have val_fld_2760 : norm_integral_eq_of_measurable_lem (R.MatrixLinearNs1124 X artinGaloisDef_1172) ^ 2 ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 := by
    have hQq : (Q : ℝ) ^ R.r' ≤ ArtinGaloisNs846.q := by
      have h_eq_hyp_8490 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n * ArtinGaloisNs846.sc.lo ^ 3 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by exact_mod_cast R.prime_fld_4.one_lt.le)) (one_le_pow₀ hlo)
      have h_ne_zero_hyp_604 : (0 : ℝ) ≤ (Q : ℝ) ^ R.r' := by positivity
      calc (Q : ℝ) ^ R.r' ≤ (Q : ℝ) ^ R.r' * ((R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n * ArtinGaloisNs846.sc.lo ^ 3) := le_mul_of_one_le_right h_ne_zero_hyp_604 h_eq_hyp_8490
        _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n * ArtinGaloisNs846.sc.lo ^ 3 := by ring
        _ ≤ ArtinGaloisNs846.q := R.prop_fld_1184
    set k := (a + 12) * cH + 10 * (a + 8) with hk
    have core_arithmetic_exists_lem_758 : 0 ≤ k := by have := R.prop_fld_306; positivity
    have hpc := R.tensor_liouville_eq_lem_548 core_arithmetic_exists_lem_758 hx1 R.prop_fld_2394
    have hN : (ArtinGaloisNs846.N : ℝ) ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x := ArtinGaloisNs1672.artin_galois_le_lem_1234
    have hP : (Fintype.card R.ArtinGaloisNs1844 : ℝ) = ArtinGaloisNs846.N + ArtinGaloisNs846.I * R.poly_coeff_mem_of_mvpoly_lem := by
      rw [show Fintype.card R.ArtinGaloisNs1844 = ArtinGaloisNs846.N + ArtinGaloisNs846.I * R.poly_coeff_mem_of_mvpoly_lem by simp [ArtinGaloisNs1672.ArtinGaloisNs1844]]; push_cast; ring
    have hd : (Fintype.card ArtinGaloisNs846.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      exact_mod_cast ArtinGaloisNs3036.galois_finrank_card_eq_lem_4 ArtinGaloisNs846.w.toConvexMeasureReductionNs
    have hI : (1 : ℝ) ≤ ArtinGaloisNs846.I := by exact_mod_cast R.I_pos
    set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ)
    have core_arithmetic_exists_lem_828 : 0 ≤ d := Nat.cast_nonneg _
    have hsum : (ArtinGaloisNs846.I : ℝ) + Fintype.card R.ArtinGaloisNs1844 ≤ ArtinGaloisNs846.I * ((6 + 2 * k) * ArtinGaloisNs846.x) := by
      rw [hP]
      have : (ArtinGaloisNs846.I : ℝ) * R.poly_coeff_mem_of_mvpoly_lem ≤ ArtinGaloisNs846.I * (2 * k * ArtinGaloisNs846.x + 4) := mul_le_mul_of_nonneg_left hpc (by linarith)
      linarith [mul_le_mul_of_nonneg_left hx1 (show (0 : ℝ) ≤ ArtinGaloisNs846.I by linarith)]
    have h_log_lt_hyp_62 : 0 ≤ Real.log ArtinGaloisNs846.q := le_trans (by positivity) ArtinGaloisNs846.log_le_fld_28
    calc norm_integral_eq_of_measurable_lem (R.MatrixLinearNs1124 X artinGaloisDef_1172) ^ 2 ≤ ((ArtinGaloisNs846.I : ℝ) + Fintype.card R.ArtinGaloisNs1844) * Fintype.card ArtinGaloisNs846.w.D * Real.log ArtinGaloisNs846.q :=
          R.log_card_le_lem_146 h_ideal_le_hyp_2 hQq
      _ ≤ (ArtinGaloisNs846.I * ((6 + 2 * k) * ArtinGaloisNs846.x)) * d * (2 * ArtinGaloisNs846.x ^ 2) := by
          rw [hd]
          apply mul_le_mul (mul_le_mul_of_nonneg_right hsum core_arithmetic_exists_lem_828) hlq h_log_lt_hyp_62 (by positivity)
      _ = ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 3 * (2 * d * (6 + 2 * k)) := by ring
      _ ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 3 * ArtinGaloisNs846.x := mul_le_mul_of_nonneg_left hxd (by positivity)
      _ = ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 := by ring
  refine ⟨R.artin_galois_eq_zero_lem_128 h_ideal_le_hyp_2 hT hA, R.artin_galois_eq_zero_lem_850 h_ideal_le_hyp_2, R.artin_galois_eq_zero_lem_730 h_ideal_le_hyp_2,
    fun v core_arithmetic_eq_lem_15176 p => R.artin_galois_eq_zero_lem_706 h_ideal_le_hyp_2 h1 h2 (hA' p) p (v p) (core_arithmetic_eq_lem_15176 p), ?_, ?_⟩
  · have h_le_hyp_7894 : x₄ ≤ ArtinGaloisNs846.x := le_trans (le_max_left _ _) h_step_hyp_16150
    have h_step_hyp_55622 : 16 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * |6 + 2 * ((a + 12) * cH + 10 * (a + 8))| ≤ ArtinGaloisNs846.x :=
      le_trans (le_max_right _ _) h_step_hyp_16150
    have hx0 : (0 : ℝ) < ArtinGaloisNs846.x := by linarith
    have hI : (0 : ℝ) ≤ ArtinGaloisNs846.I := Nat.cast_nonneg _
    have h_diff_hyp : (0 : ℝ) < R.Z := by linarith [R.prop_fld_1142]
    have h_log_card_le_hyp_24 : Real.log R.Z ≤
        40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) * Real.log ArtinGaloisNs846.x := by
      have := Real.log_le_log h_diff_hyp R.schemes_curves_le_lem_160
      rwa [Real.log_rpow hx0] at this
    have hY := R.log_card_le_lem_102 h_ideal_le_hyp_2 hT hA
    have h_mem_hyp_3406 := R.log_card_le_lem_192 h_ideal_le_hyp_2
    have h_le_hyp_12744 : (Fintype.card ArtinGaloisNs846.w.D : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      exact_mod_cast ArtinGaloisNs3036.galois_finrank_card_eq_lem_4 ArtinGaloisNs846.w.toConvexMeasureReductionNs
    rw [h_le_hyp_12744] at h_mem_hyp_3406
    have ha0 := R.prop_fld_306
    set k := (a + 12) * cH + 10 * (a + 8) with hk
    have core_arithmetic_exists_lem_758 : 0 ≤ k := by positivity
    have hpc := R.tensor_liouville_eq_lem_548 core_arithmetic_exists_lem_758 hx1 R.prop_fld_2394
    have hN : (ArtinGaloisNs846.N : ℝ) ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x := ArtinGaloisNs1672.artin_galois_le_lem_1234
    have hP : (Fintype.card R.ArtinGaloisNs1844 : ℝ) = ArtinGaloisNs846.N + ArtinGaloisNs846.I * R.poly_coeff_mem_of_mvpoly_lem := by
      rw [show Fintype.card R.ArtinGaloisNs1844 = ArtinGaloisNs846.N + ArtinGaloisNs846.I * R.poly_coeff_mem_of_mvpoly_lem by simp [ArtinGaloisNs1672.ArtinGaloisNs1844]]; push_cast; ring
    have h_abs_le_hyp_186 : (Fintype.card R.ArtinGaloisNs1844 : ℝ) ≤ ArtinGaloisNs846.I * ((6 + 2 * k) * ArtinGaloisNs846.x) := by
      rw [hP]
      have : (ArtinGaloisNs846.I : ℝ) * R.poly_coeff_mem_of_mvpoly_lem ≤ ArtinGaloisNs846.I * (2 * k * ArtinGaloisNs846.x + 4) := mul_le_mul_of_nonneg_left hpc hI
      linarith [mul_le_mul_of_nonneg_left hx1 hI]
    set d : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with h_step_hyp_16406
    have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by rw [h_step_hyp_16406]; exact_mod_cast Fintype.card_pos
    set M := 40 * d * ((a + 12) * cH + 11 * (a + 31)) with hM
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := by linarith
    have prop_fld_1538 : 0 ≤ M := by rw [hM]; positivity
    set MatrixLinearNs2768 := 6 + 2 * k with h_le_hyp_4506
    have h_le_hyp_3342 : 0 ≤ MatrixLinearNs2768 := by linarith
    rw [abs_of_nonneg h_le_hyp_3342] at h_step_hyp_55622
    have val_fld_1682 : 1 ≤ Real.log ArtinGaloisNs846.x := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have matrix_linear_iff_lem_194 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ 2 * ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 := by
      have hc := Nat.ceil_lt_add_one (show 0 ≤ ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 by positivity)
      have : 1 ≤ ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 := one_le_mul_of_one_le_of_one_le hx1 (one_le_pow₀ val_fld_1682)
      show ((⌈ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2⌉₊ : ℕ) : ℝ) ≤ _
      linarith
    have h_log_height_hyp_12 : Real.log R.sc'.T ≤ convexMeasureDef_830 * M * Real.log ArtinGaloisNs846.x := by
      rw [R.prop_fld_284, Real.log_pow]
      calc (convexMeasureDef_830 : ℝ) * Real.log R.Z ≤ convexMeasureDef_830 * (M * Real.log ArtinGaloisNs846.x) := mul_le_mul_of_nonneg_left h_log_card_le_hyp_24 (Nat.cast_nonneg _)
        _ = _ := by ring
    have h_lt_hyp_366 : 0 < 32 * d * convexMeasureDef_830 * M * MatrixLinearNs2768 + 1 := by
      have : 0 ≤ 32 * d * convexMeasureDef_830 * M * MatrixLinearNs2768 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) prop_fld_1538) h_le_hyp_3342
      linarith
    have val_fld_1626 : (32 * d * convexMeasureDef_830 * M * MatrixLinearNs2768 + 1) * Real.log ArtinGaloisNs846.x ^ 3 ≤ ArtinGaloisNs846.x := by
      have h := h_dvd_hyp_48 ArtinGaloisNs846.x h_le_hyp_7894
      simp only [Real.norm_eq_abs, id] at h
      rw [abs_of_nonneg (show 0 ≤ Real.log ArtinGaloisNs846.x ^ 3 by positivity), abs_of_nonneg hx0.le, abs_of_nonneg prop_fld_1538,
        abs_of_nonneg h_le_hyp_3342] at h
      have h' : Real.log ArtinGaloisNs846.x ^ 3 ≤ 1 / (32 * d * convexMeasureDef_830 * M * MatrixLinearNs2768 + 1) * ArtinGaloisNs846.x := h
      calc (32 * d * convexMeasureDef_830 * M * MatrixLinearNs2768 + 1) * Real.log ArtinGaloisNs846.x ^ 3
          ≤ (32 * d * convexMeasureDef_830 * M * MatrixLinearNs2768 + 1) * (1 / (32 * d * convexMeasureDef_830 * M * MatrixLinearNs2768 + 1) * ArtinGaloisNs846.x) :=
            mul_le_mul_of_nonneg_left h' h_lt_hyp_366.le
        _ = ArtinGaloisNs846.x := by rw [← mul_assoc, mul_one_div_cancel h_lt_hyp_366.ne', one_mul]
    have h_ne_zero_hyp_1346 : 0 ≤ Real.log R.sc'.T := Real.log_nonneg R.log_card_le_lem_170
    have hu : 16 * MatrixLinearNs2768 * (d * ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log R.sc'.T) ≤ ArtinGaloisNs846.x ^ 2 := by
      have e1 : d * ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log R.sc'.T ≤ d * (2 * ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2) * (convexMeasureDef_830 * M * Real.log ArtinGaloisNs846.x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left matrix_linear_iff_lem_194 (by linarith)) h_log_height_hyp_12 h_ne_zero_hyp_1346
          (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (by norm_num) hx0.le) (sq_nonneg _)))
      have h_ne_zero_hyp_1368 : 0 ≤ 2 * d * convexMeasureDef_830 * M * ArtinGaloisNs846.x :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Nat.cast_nonneg _)) prop_fld_1538) hx0.le
      have matrix_linear_eq_lem_9940 : (32 * d * convexMeasureDef_830 * M * MatrixLinearNs2768 + 1) * (d * ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log R.sc'.T) ≤ 2 * d * convexMeasureDef_830 * M * ArtinGaloisNs846.x ^ 2 := by
        calc (32 * d * convexMeasureDef_830 * M * MatrixLinearNs2768 + 1) * (d * ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log R.sc'.T)
            ≤ (32 * d * convexMeasureDef_830 * M * MatrixLinearNs2768 + 1) * (2 * d * convexMeasureDef_830 * M * ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 3) :=
              mul_le_mul_of_nonneg_left (e1.trans_eq (by ring)) h_lt_hyp_366.le
          _ = 2 * d * convexMeasureDef_830 * M * ArtinGaloisNs846.x * ((32 * d * convexMeasureDef_830 * M * MatrixLinearNs2768 + 1) * Real.log ArtinGaloisNs846.x ^ 3) := by ring
          _ ≤ 2 * d * convexMeasureDef_830 * M * ArtinGaloisNs846.x * ArtinGaloisNs846.x := mul_le_mul_of_nonneg_left val_fld_1626 h_ne_zero_hyp_1368
          _ = _ := by ring
      have matrix_linear_eq_lem_662 : (32 * d * convexMeasureDef_830 * M * MatrixLinearNs2768 + 1) * (16 * MatrixLinearNs2768 * (d * ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log R.sc'.T)) ≤
          (32 * d * convexMeasureDef_830 * M * MatrixLinearNs2768 + 1) * ArtinGaloisNs846.x ^ 2 := by
        have := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 (show 0 ≤ 16 * MatrixLinearNs2768 by linarith)
        linarith [sq_nonneg ArtinGaloisNs846.x]
      exact le_of_mul_le_mul_left matrix_linear_eq_lem_662 h_lt_hyp_366
    have h_norm_lt_hyp_22 : 16 * MatrixLinearNs2768 ≤ ArtinGaloisNs846.x := by linarith [mul_nonneg (sub_nonneg.2 core_arithmetic_eq_lem_3242) h_le_hyp_3342]
    have h_le_hyp_6534 : ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have h_le_hyp_9386 : ArtinGaloisNs846.x ^ 3 ≤ ArtinGaloisNs846.x ^ 4 := pow_le_pow_right₀ hx1 (by norm_num)
    have h_le_hyp_8512 : MatrixLinearNs2768 * ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x ^ 4 / 16 := by linarith [mul_le_mul_of_nonneg_right h_norm_lt_hyp_22 hx0.le]
    have h_step_hyp_41574 : norm_integral_eq_of_measurable_lem (R.IsZmodZmodExistsPred8 X) ^ 2 ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 / 8 := by
      calc norm_integral_eq_of_measurable_lem (R.IsZmodZmodExistsPred8 X) ^ 2 ≤ Fintype.card R.ArtinGaloisNs1844 * (d * ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log R.sc'.T + 1) := hY
        _ ≤ (ArtinGaloisNs846.I * (MatrixLinearNs2768 * ArtinGaloisNs846.x)) * (d * ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log R.sc'.T + 1) :=
            mul_le_mul_of_nonneg_right h_abs_le_hyp_186
              (add_nonneg (mul_nonneg (mul_nonneg core_arithmetic_exists_lem_828 (Nat.cast_nonneg _)) h_ne_zero_hyp_1346) zero_le_one)
        _ = ArtinGaloisNs846.I * ArtinGaloisNs846.x * (MatrixLinearNs2768 * (d * ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * Real.log R.sc'.T)) + ArtinGaloisNs846.I * (MatrixLinearNs2768 * ArtinGaloisNs846.x) := by ring
        _ ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x * (ArtinGaloisNs846.x ^ 2 / 16) + ArtinGaloisNs846.I * (ArtinGaloisNs846.x ^ 4 / 16) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hI hx0.le)
            · exact mul_le_mul_of_nonneg_left h_le_hyp_8512 hI
        _ ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 / 8 := by linarith [mul_le_mul_of_nonneg_left h_le_hyp_9386 hI]
    have h_log_lt_hyp_62 : 0 ≤ Real.log ArtinGaloisNs846.q := le_trans (by positivity) ArtinGaloisNs846.log_le_fld_28
    have h_step_hyp_19738 : norm_integral_eq_of_measurable_lem (R.CoreArithmeticNs1604 X artinGaloisDef_1172) ^ 2 ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 / 8 := by
      calc norm_integral_eq_of_measurable_lem (R.CoreArithmeticNs1604 X artinGaloisDef_1172) ^ 2 ≤ Fintype.card R.ArtinGaloisNs1844 * d * Real.log ArtinGaloisNs846.q := h_mem_hyp_3406
        _ ≤ (ArtinGaloisNs846.I * (MatrixLinearNs2768 * ArtinGaloisNs846.x)) * d * (2 * ArtinGaloisNs846.x ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h_abs_le_hyp_186 (by linarith)) hlq h_log_lt_hyp_62
            (mul_nonneg (mul_nonneg hI (mul_nonneg h_le_hyp_3342 hx0.le)) (by linarith))
        _ = ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 3 * (2 * d * MatrixLinearNs2768) := by ring
        _ ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 3 * (ArtinGaloisNs846.x / 8) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hI (pow_nonneg hx0.le 3))
        _ = ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 / 8 := by ring
    calc norm_integral_eq_of_measurable_lem (R.IsZmodZmodExistsPred8 X ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172) ^ 2 ≤ (norm_integral_eq_of_measurable_lem (R.IsZmodZmodExistsPred8 X) + norm_integral_eq_of_measurable_lem (R.CoreArithmeticNs1604 X artinGaloisDef_1172)) ^ 2 :=
          pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) (ArtinDedekindLSeries.ArtinGaloisNs2342.convex_measure_le_lem_1508 _ _) 2
      _ ≤ 2 * (norm_integral_eq_of_measurable_lem (R.IsZmodZmodExistsPred8 X) ^ 2 + norm_integral_eq_of_measurable_lem (R.CoreArithmeticNs1604 X artinGaloisDef_1172) ^ 2) := by
          linarith [sq_nonneg (norm_integral_eq_of_measurable_lem (R.IsZmodZmodExistsPred8 X) - norm_integral_eq_of_measurable_lem (R.CoreArithmeticNs1604 X artinGaloisDef_1172))]
      _ ≤ ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ 4 := by linarith [h_step_hyp_41574, h_step_hyp_19738, mul_nonneg hI (pow_nonneg hx0.le 4)]
  · exact val_fld_2760

end ArtinDedekindLSeries
