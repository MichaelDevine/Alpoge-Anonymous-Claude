module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois652
public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticEq

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1858

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem matrixDef_10 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ p : R.supp,
      haveI := ArtinGaloisNs846.val_fld_724
      (∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
        (R.L' p).IsArtinGaloisPropPred136 3 R.absDef_362 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.q R.q' X artinGaloisDef_1172) ∧
      (R.L' p).SchemesCurvesNs40 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2) ArtinGaloisNs846.q ∧ (R.L' p).SchemesCurvesNs40 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2) R.q' ∧
      ((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℝ) ≤ (R.L' p).Z ^ 3 ∧ ArtinGaloisNs846.card_le_lem_296 p.1 ≤ ((R.L' p).A : ℝ) ∧ (R.L' p).g.β ≤ ArtinGaloisNs846.card_le_lem_296 p.1 ∧
      (Fintype.card R.ArtinGaloisNs1844 : ℝ) * ((R.L' p).g.β * ((R.L' p).Z ^ 2)⁻¹) ≤ ArtinGaloisNs846.card_le_lem_296 p.1 * ArtinGaloisNs846.x ^ (-8 : ℝ) / 2 ∧
      0 ≤ ArtinGaloisNs846.card_le_lem_296 p.1 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hF⟩ := ArtinGaloisNs1672.core_arithmetic_eq_lem_24 (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun h_le_hyp_6298 hc convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  obtain ⟨x₀, h_ne_zero_hyp_1302⟩ := hF h_le_hyp_6298 hc convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max x₀ 3, fun ArtinGaloisNs846 R hx p => ?_⟩
  have hx0 : x₀ ≤ ArtinGaloisNs846.x := le_trans (le_max_left _ _) hx
  have hx3 : (3 : ℝ) ≤ ArtinGaloisNs846.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, h_le_hyp_10526, h_step_hyp_57378, hSd, -, -, h_diff_hyp_96, hcard, h_step_hyp_31176⟩ := h_ne_zero_hyp_1302 ArtinGaloisNs846 R hx0
  obtain ⟨h4, hS', h_le_hyp_8332, h_exp_hyp_136⟩ := hSd p
  haveI := ArtinGaloisNs846.val_fld_724
  have val_fld_588 : (1 : ℝ) ≤ R.Z := by linarith [R.prop_fld_1142]
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have h_le_hyp_9354 : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.two_le
  have ha := R.prop_fld_306
  have hx1 : (1 : ℝ) ≤ ArtinGaloisNs846.x := by linarith
  have hxpos : (0 : ℝ) < ArtinGaloisNs846.x := by linarith
  have h_step_hyp_38856 : ArtinGaloisNs846.x ^ (120 : ℝ) ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_le_hyp_4604 : ArtinGaloisNs846.x ^ a ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_step_hyp_48090 : ArtinGaloisNs846.x ^ (120 : ℝ) = ArtinGaloisNs846.x ^ (120 : ℕ) := by
    rw [← Real.rpow_natCast]; norm_num
  have h_ne_zero_hyp_1046 : (R.q₀ : ℝ) ^ 10 ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have h_le_hyp_856 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 10 := one_le_pow₀ (by linarith)
  have h_step_hyp_58618 : (R.q₀ : ℝ) ^ 10 * ArtinGaloisNs846.x ^ (120 : ℕ) ≤ R.Z := by
    calc (R.q₀ : ℝ) ^ 10 * ArtinGaloisNs846.x ^ (120 : ℕ)
        ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * ArtinGaloisNs846.x ^ (4 * (a + 30)) := by
          rw [← h_step_hyp_48090]; exact mul_le_mul h_ne_zero_hyp_1046 h_step_hyp_38856 (by positivity) (by positivity)
      _ ≤ R.Z := R.card_le_fld_14
  have h_le_hyp_13488 : ArtinGaloisNs846.x ^ a ≤ R.Z := by
    calc ArtinGaloisNs846.x ^ a ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := h_le_hyp_4604
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * ArtinGaloisNs846.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hxpos.le _) (h_le_hyp_856.trans h_ne_zero_hyp_1046)
      _ ≤ R.Z := R.card_le_fld_14
  have h_log_le_hyp_998 : 0 < Real.log ArtinGaloisNs846.x := Real.log_pos (by linarith)
  have diff_on_diff_exists_lem_8 : Real.log ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have h_le_hyp_3894 : 1 ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := Nat.one_le_ceil_iff.2 (by positivity)
  have h_le_hyp_11750 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ 2 * ArtinGaloisNs846.x ^ 3 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 by positivity)
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ 2 := pow_le_pow_left₀ h_log_le_hyp_998.le diff_on_diff_exists_lem_8 2
    have hm : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) = (⌈ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2⌉₊ : ℝ) := rfl
    have h_step_hyp_29478 : (1 : ℝ) ≤ ArtinGaloisNs846.x ^ 3 := one_le_pow₀ hx1
    nlinarith
  have h_le_hyp_10628 : ArtinGaloisNs846.x ^ 3 ≤ ArtinGaloisNs846.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
  have h_le_hyp_3004 : ArtinGaloisNs846.x ^ 8 ≤ ArtinGaloisNs846.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
  have h_le_hyp_15068 : (R.q₀ : ℝ) ^ 3 * 2 ≤ (R.q₀ : ℝ) ^ 10 := by
    have h7 : (2 : ℝ) ^ 7 ≤ (R.q₀ : ℝ) ^ 7 := pow_le_pow_left₀ (by norm_num) h_le_hyp_9354 7
    have h3 : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by positivity
    rw [show (10 : ℕ) = 3 + 7 from rfl, pow_add]; nlinarith
  have h_le_hyp_11000 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) * (R.q₀ : ℝ) ^ 3 ≤ R.Z := by
    have h3 : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by positivity
    have h_ne_zero_hyp_2016 : (0 : ℝ) ≤ ArtinGaloisNs846.x ^ (120 : ℕ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_15068 h_ne_zero_hyp_2016]
  have h_le_hyp_6182 : 2 * ArtinGaloisNs846.x ^ 8 ≤ R.Z := by
    have h_ne_zero_hyp_2016 : (0 : ℝ) ≤ ArtinGaloisNs846.x ^ (120 : ℕ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_15068 h_ne_zero_hyp_2016, one_le_pow₀ (M₀ := ℝ) (show (1:ℝ) ≤ R.q₀ by linarith) (n := 3)]
  have h_le_hyp_2668 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ R.Z := by
    have : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have h_le_hyp_14548 : R.Z ≤ R.Z ^ 3 := le_self_pow₀ val_fld_588 (by norm_num)
  have h_step_hyp_29356 := (R.pl p.1 p.2).core_arithmetic_le_lem_6742
  have h_eq_hyp_1520 : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
    have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ R.q₀ := by linarith
    rcases (R.mem_supp p.1).1 p.2 with ⟨-, h⟩ | h
    · have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast h
      exact this.trans (pow_le_pow_right₀ polynomial_rings_eq_lem_774 (by norm_num))
    · have hQ : ((p.1.1.P : ℕ) : ℝ) ≤ R.q₀ := by
        have h1 : (p.1.1.P : ℕ) ≤ R.q₀ := by
          rw [h]; exact le_of_lt (lt_of_le_of_lt R.prop_fld_1034 R.val_fld_690)
        exact_mod_cast h1
      exact hQ.trans (le_self_pow₀ polynomial_rings_eq_lem_774 (by norm_num))
  have h_lt_hyp_200 : (0 : ℝ) < ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (p.1.1.P : ℕ))
  have hP1 : (1 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (p.1.1.P : ℕ))
  have hh : 0 < ArtinGaloisNs846.h := lt_of_lt_of_le (pow_pos (by linarith) _) R.prop_fld_1728
  have ha₀ : 0 < ArtinGaloisNs846.a₀ := mul_pos hh hxpos
  have hβ : (R.L' p).g.β = ArtinGaloisNs846.a₀ / (R.q₀ : ℝ) ^ 3 := by
    rw [show (R.L' p).g.β = R.β from R.prop_fld_414 p.1 p.2, R.β_eq]; rfl
  have h_eq_hyp_4822 : ArtinGaloisNs846.card_le_lem_296 p.1 = ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.a₀ / ((p.1.1.P : ℕ) : ℝ) := rfl
  have h_le_hyp_3858 : 0 ≤ ArtinGaloisNs846.card_le_lem_296 p.1 := by rw [h_eq_hyp_4822]; positivity
  have hq3 : (0 : ℝ) < (R.q₀ : ℝ) ^ 3 := by positivity
  have h_le_hyp_6348 : (R.L' p).g.β ≤ ArtinGaloisNs846.card_le_lem_296 p.1 := by
    rw [hβ, h_eq_hyp_4822]
    calc ArtinGaloisNs846.a₀ / (R.q₀ : ℝ) ^ 3 ≤ ArtinGaloisNs846.a₀ / ((p.1.1.P : ℕ) : ℝ) := div_le_div_of_nonneg_left ha₀.le h_lt_hyp_200 h_eq_hyp_1520
      _ ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.a₀ / ((p.1.1.P : ℕ) : ℝ) := by
          gcongr; exact le_mul_of_one_le_left ha₀.le (by exact_mod_cast h_le_hyp_3894)
  have h_le_hyp_7632 : ArtinGaloisNs846.card_le_lem_296 p.1 ≤ ((R.L' p).A : ℝ) := by
    have hA : ((R.L' p).A : ℝ) = (R.L' p).g.β * R.Z := by
      show (((R.L' p).g.β * (R.L' p).Z).toNNReal : ℝ) = _
      rw [Real.coe_toNNReal _ (by rw [hβ]; positivity)]; rfl
    rw [hA, hβ, h_eq_hyp_4822]
    calc ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.a₀ / ((p.1.1.P : ℕ) : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * ArtinGaloisNs846.a₀ := div_le_self (by positivity) hP1
      _ = (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * (R.q₀ : ℝ) ^ 3) * (ArtinGaloisNs846.a₀ / (R.q₀ : ℝ) ^ 3) := by field_simp
      _ ≤ R.Z * (ArtinGaloisNs846.a₀ / (R.q₀ : ℝ) ^ 3) := mul_le_mul_of_nonneg_right h_le_hyp_11000 (by positivity)
      _ = ArtinGaloisNs846.a₀ / (R.q₀ : ℝ) ^ 3 * R.Z := by ring
  refine ⟨fun X artinGaloisDef_1172 h_ideal_le_hyp_2 => ?_, ?_, hS', ?_, h_le_hyp_7632, h_le_hyp_6348, ?_, h_le_hyp_3858⟩
  · have core_arithmetic_eq_lem_3242 : (Fintype.card ArtinGaloisNs846.w.D : ℝ) ≤ R.Z := by
      have hP := (R.pl p.1 p.2).pow_le
      have h5 : (Fintype.card ArtinGaloisNs846.w.D : ℝ) < (5 : ℝ) ^ Fintype.card ArtinGaloisNs846.w.D := by
        exact_mod_cast Nat.lt_pow_self (by norm_num)
      have h_step_hyp_6076 : (5 : ℝ) ^ Fintype.card ArtinGaloisNs846.w.D ≤ ((p.1.1.P : ℕ) : ℝ) ^ Fintype.card ArtinGaloisNs846.w.D :=
        pow_le_pow_left₀ (by norm_num) (by exact_mod_cast h_step_hyp_29356) _
      linarith
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < ArtinGaloisNs846.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ArtinGaloisNs846.q)
    have h_ne_zero_hyp_1986 : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
    have hlq : 0 ≤ Real.log ArtinGaloisNs846.q := by linarith [ArtinGaloisNs846.log_le_fld_28, sq_nonneg ArtinGaloisNs846.x]
    have h_log_le_hyp_280 : Real.log ArtinGaloisNs846.q ≤ R.Z := by
      have h2 : ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ (120 : ℕ) := pow_le_pow_right₀ hx1 (by norm_num)
      have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
      have norm_le_lem_540 : (2 : ℝ) ≤ (R.q₀ : ℝ) ^ 10 := by linarith
      have h3 : 2 * ArtinGaloisNs846.x ^ (120 : ℕ) ≤ (R.q₀ : ℝ) ^ 10 * ArtinGaloisNs846.x ^ (120 : ℕ) :=
        mul_le_mul_of_nonneg_right norm_le_lem_540 (by positivity)
      linarith [ArtinGaloisNs846.log_eventually_lem_2]
    have h_step_hyp_5958 : (ArtinGaloisNs846.I : ℝ) ≤ R.Z := ArtinGaloisNs846.matrix_linear_mem_lem_1192.trans h_le_hyp_13488
    have hτ1 : R.sc'.τ ≤ 1 := by
      have h1 := R.sc'.prop_fld_2020
      have he := R.sc'.tot_deg_le_lem_36
      have hT := R.sc'.artin_galois_le_lem_1846
      have he0 := R.sc'.polynomial_rings_lt_lem_40
      have h2 : R.sc'.e / R.sc'.T ≤ 1 := by
        rw [div_le_one (by linarith)]
        have : 1 / R.sc'.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      have h3 : (R.sc'.e / R.sc'.T) ^ 4 ≤ 1 := pow_le_one₀ (by positivity) h2
      linarith
    have h_step_hyp_14350 : Real.log R.q' ≤ Real.log ArtinGaloisNs846.q ∨ Fintype.card ArtinGaloisNs846.w.D = 0 := by
      rcases Nat.eq_zero_or_pos (Fintype.card ArtinGaloisNs846.w.D) with h0 | h0
      · exact Or.inr h0
      · left
        apply Real.log_le_log h_ne_zero_hyp_1986
        have h_diff_hyp_98 : (Fintype.card ArtinGaloisNs846.w.D : ℝ) * R.q' ≤ ArtinGaloisNs846.q := by
          have h1 : R.sc'.τ * ArtinGaloisNs846.q / 32 ≤ ArtinGaloisNs846.q := by
            have := mul_le_mul_of_nonneg_right hτ1 polynomial_rings_eq_lem_1442.le
            linarith
          exact h_diff_hyp_96.trans h1
        have : (1 : ℝ) ≤ Fintype.card ArtinGaloisNs846.w.D := by exact_mod_cast h0
        exact (le_mul_of_one_le_left h_ne_zero_hyp_1986.le this).trans h_diff_hyp_98
    have htop : Real.exp (R.Z ^ 2) ≤ ((R.L' p).top : ℝ) := by
      unfold SchemesCurvesNs564.top
      push_cast
      have h_le_hyp_11548 : R.Z ^ 2 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) :=
        (pow_le_pow_right₀ val_fld_588 (by norm_num)).trans (Nat.le_ceil _)
      calc Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.2 h_le_hyp_11548
        _ = Real.exp 1 ^ ⌈R.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
        _ ≤ (((R.L' p).P : ℕ) : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
          apply pow_le_pow_left₀ (Real.exp_pos 1).le
          have he := Real.exp_one_lt_d9
          have : (5 : ℝ) ≤ (((R.L' p).P : ℕ) : ℝ) := by exact_mod_cast h_step_hyp_29356
          linarith
    refine ⟨h_le_hyp_3894, h_le_hyp_2668, h_ideal_le_hyp_2, ?_, ?_, ?_, ?_, h_le_hyp_10526, h_step_hyp_57378, h_diff_hyp_96, ?_, h_le_hyp_8332⟩
    · show ((Fintype.card (Fin ArtinGaloisNs846.I) : ℕ) : ℝ) ≤ R.Z ^ 3
      rw [Fintype.card_fin]; linarith
    · exact hcard.trans h_le_hyp_14548
    · exact h_step_hyp_31176.trans h_le_hyp_14548
    · show (Fintype.card (Fin ArtinGaloisNs846.I) : ℝ) * Fintype.card ArtinGaloisNs846.w.D * Real.log R.q' ≤ R.Z ^ 3
      simp only [Fintype.card_fin]
      rcases h_step_hyp_14350 with h | h
      · have key : ∀ i mvpoly_poly_det_exists_lem_2 l l' z : ℝ, 0 ≤ i → 0 ≤ mvpoly_poly_det_exists_lem_2 → 0 ≤ l → l' ≤ l → i ≤ z → mvpoly_poly_det_exists_lem_2 ≤ z → l ≤ z →
            i * mvpoly_poly_det_exists_lem_2 * l' ≤ z ^ 3 := by
          intro i mvpoly_poly_det_exists_lem_2 l l' z hi h_diff_on_diff_hyp_6 hl hll h_step_hyp_47904 h_norm_lt_hyp_44 h_log_norm_hyp_2
          have hz : 0 ≤ z := le_trans hi h_step_hyp_47904
          have h1 : i * mvpoly_poly_det_exists_lem_2 * l' ≤ i * mvpoly_poly_det_exists_lem_2 * l := mul_le_mul_of_nonneg_left hll (mul_nonneg hi h_diff_on_diff_hyp_6)
          have h2 : i * mvpoly_poly_det_exists_lem_2 ≤ z * z := mul_le_mul h_step_hyp_47904 h_norm_lt_hyp_44 h_diff_on_diff_hyp_6 hz
          have h3 : i * mvpoly_poly_det_exists_lem_2 * l ≤ z * z * z := mul_le_mul h2 h_log_norm_hyp_2 hl (mul_nonneg hz hz)
          calc i * mvpoly_poly_det_exists_lem_2 * l' ≤ z * z * z := h1.trans h3
            _ = z ^ 3 := by ring
        exact key _ _ _ _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hlq h h_step_hyp_5958 core_arithmetic_eq_lem_3242 h_log_le_hyp_280
      · have h0 : (Fintype.card ArtinGaloisNs846.w.D : ℝ) = 0 := Nat.cast_eq_zero.2 h
        calc (ArtinGaloisNs846.I : ℝ) * Fintype.card ArtinGaloisNs846.w.D * Real.log R.q' = 0 := by rw [h0]; ring
          _ ≤ R.Z ^ 3 := pow_nonneg (zero_le_one.trans val_fld_588) 3
    · have h1 : ((ArtinGaloisNs846.q * (R.L' p).Υ : ℕ) : ℝ) ≤ ((R.L' p).top : ℝ) := by
        push_cast; exact h_exp_hyp_136.trans htop
      exact_mod_cast h1
  · obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := h4
    have h_le_hyp_9996 : 5 ≤ (R.L' p).P := h_step_hyp_29356
    have h_le_hyp_814 : 1 ≤ (R.L' p).Υ := Nat.one_le_pow _ _ (by omega)
    refine ⟨?_, ?_, witt_subspace_eq_lem_2272⟩
    · have h_le_hyp_12376 : (1 : ℝ) ≤ ((R.L' p).Υ : ℝ) := by exact_mod_cast h_le_hyp_814
      have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ ArtinGaloisNs846.q := Nat.cast_nonneg _
      rcases le_or_gt 0 ((R.L' p).sc.Y ^ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106) with hY | hY
      · have : ((R.L' p).Υ : ℝ) ^ 2 ≤ ((R.L' p).Υ :    ℝ) ^ 4 := pow_le_pow_right₀ h_le_hyp_12376 (by norm_num)
        nlinarith
      · nlinarith [sq_nonneg ((R.L' p).Υ : ℝ)]
    · have hP1 : 1 ≤ (R.L' p).P := by omega
      calc (R.L' p).P ^ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2) * (R.L' p).Υ ^ 2 ≤ (R.L' p).P ^ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 * (R.L' p).Υ ^ 4 :=
            Nat.mul_le_mul (Nat.pow_le_pow_right hP1 (Nat.div_le_self _ _)) (Nat.pow_le_pow_right h_le_hyp_814 (by norm_num))
        _ ≤ ArtinGaloisNs846.q := s2
  · have : (((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℕ) : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by exact_mod_cast Nat.div_le_self _ _
    change (((ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 : ℕ) : ℕ) : ℝ) ≤ R.Z ^ 3
    linarith
  · have h_le_hyp_6580 : ArtinGaloisNs846.x ^ (-8 : ℝ) = (ArtinGaloisNs846.x ^ 8)⁻¹ := by
      rw [Real.rpow_neg hxpos.le]; norm_cast
    have h_lt_hyp_530 : 0 < R.Z := by linarith
    change (Fintype.card R.ArtinGaloisNs1844 : ℝ) * ((R.L' p).g.β * (R.Z ^ 2)⁻¹) ≤ _
    rw [h_le_hyp_6580]
    calc (Fintype.card R.ArtinGaloisNs1844 : ℝ) * ((R.L' p).g.β * (R.Z ^ 2)⁻¹)
        ≤ R.Z * (ArtinGaloisNs846.card_le_lem_296 p.1 * (R.Z ^ 2)⁻¹) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_right h_le_hyp_6348 (by positivity)) (by rw [hβ]; positivity)
            (by linarith)
      _ = ArtinGaloisNs846.card_le_lem_296 p.1 / R.Z := by field_simp
      _ ≤ ArtinGaloisNs846.card_le_lem_296 p.1 / (2 * ArtinGaloisNs846.x ^ 8) := div_le_div_of_nonneg_left h_le_hyp_3858 (by positivity) h_le_hyp_6182
      _ = ArtinGaloisNs846.card_le_lem_296 p.1 * (ArtinGaloisNs846.x ^ 8)⁻¹ / 2 := by field_simp

end ArtinDedekindLSeries.ArtinGaloisNs1858

end
