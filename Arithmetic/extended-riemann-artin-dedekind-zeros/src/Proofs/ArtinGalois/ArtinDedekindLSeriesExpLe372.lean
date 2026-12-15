module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois942

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1772

set_option maxHeartbeats 800000 in
theorem exp_le_lem_372 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    0 < derivDef_48 R ∧ derivDef_48 R ≤ 1 / 4 ∧ derivDef_48 R ≤ matrixLinearDef_622 R ∧ (ArtinGaloisNs846.x * (1 + Real.exp (R.Z ^ primitiveElementConstant)))⁻¹ ≤ matrixLinearDef_622 R ∧ matrixLinearDef_622 R ≤ 1 ∧
    1 ≤ R.Z ∧ 1 ≤ R.Z ^ 2 ∧ ArtinGaloisNs846.w.artinGaloisDef_1328 * (R.Z + R.Z ^ 2 + 1) ≤ R.Z ^ 20 ∧
    2 * ArtinGaloisNs846.w.artinGaloisDef_1328 * (R.Z + R.Z ^ 2 + 1) * Real.log (2 * (R.Z + R.Z ^ 2 + 1) / derivDef_48 R) ≤ 3 / 4 * (ArtinGaloisNs846.I * ArtinGaloisNs846.h) ∧
    4 * (ArtinGaloisNs846.w.artinGaloisDef_1328 + 1) * (2 * ArtinGaloisNs846.x ^ (-12 : ℝ) * Real.sqrt (ArtinGaloisNs846.x * ArtinGaloisNs846.I) + ArtinGaloisNs846.x ^ (-12 : ℝ) + 5 * derivDef_48 R) ≤
      ArtinGaloisNs846.x ^ (-11 : ℝ) * Real.sqrt (ArtinGaloisNs846.x * ArtinGaloisNs846.I) * Real.log ArtinGaloisNs846.x ∧
    1 ≤ (ArtinGaloisNs846.x ^ 10).toNNReal ∧ ((ArtinGaloisNs846.x ^ 10).toNNReal : ℝ) ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun h_le_hyp_6298 _ convexMeasureDef_830 primitiveElementConstant c B => ⟨64, fun ArtinGaloisNs846 R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ ArtinGaloisNs846.x := by linarith
  have hx0 : (0 : ℝ) < ArtinGaloisNs846.x := by linarith
  have ha := R.prop_fld_306
  have h_le_hyp_9648 := R.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ R.Z := by linarith
  have h_diff_hyp : (0 : ℝ) < R.Z := by linarith
  have hI1 : (1 : ℝ) ≤ ArtinGaloisNs846.I := by exact_mod_cast R.I_pos
  have h_ne_zero_hyp_2022 : 0 ≤ ArtinDedekindLSeries.matrixLinearDef_20 R.prop_fld_288 R.supp := by
    unfold ArtinDedekindLSeries.matrixLinearDef_20
    refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (R.prop_fld_288 p).artin_galois_le_lem_98
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have h_step_hyp_34214 := R.combinatorics_graph_le_lem_242
  set θ := ArtinDedekindLSeries.matrixLinearDef_20 R.prop_fld_288 R.supp with hθ
  set E := Real.exp (R.Z ^ primitiveElementConstant) with hE
  have val_fld_2826 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hxa : ArtinGaloisNs846.x ^ (4 * (a + 30)) ≤ R.Z := by
    have hq : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.prime_fld_4.one_lt.le)
    have hX : 0 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    exact (le_mul_of_one_le_left hX hq).trans R.card_le_fld_14
  have h_le_hyp_12930 : ArtinGaloisNs846.x ^ 10 ≤ R.Z := by
    refine le_trans ?_ hxa
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have h_step_hyp_54742 : ArtinGaloisNs846.x ≤ R.Z := (le_self_pow₀ hx1 (by norm_num)).trans h_le_hyp_12930
  have h_log_hyp_534 : 1 ≤ Real.log ArtinGaloisNs846.x := by
    have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ ArtinGaloisNs846.x by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at h
  have h_step_hyp_12772 : ∀ M : ℝ, 1 ≤ M → ArtinGaloisNs846.w.artinGaloisDef_1328 ^ 10 ≤ M → ArtinGaloisNs846.w.artinGaloisDef_1328 ≤ M := by
    intro M hM h_step_hyp_48100
    rcases le_or_gt ArtinGaloisNs846.w.artinGaloisDef_1328 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num)).trans h_step_hyp_48100
  have h_le_hyp_3178 : ArtinGaloisNs846.w.artinGaloisDef_1328 ≤ R.Z := h_step_hyp_12772 _ val_fld_588 R.artin_galois_le_lem_1856
  have h_log_le_hyp_260 : ArtinGaloisNs846.w.artinGaloisDef_1328 ≤ Real.log ArtinGaloisNs846.x := h_step_hyp_12772 _ h_log_hyp_534 ArtinGaloisNs846.prime_val_lt_lem_2.artin_galois_le_lem_1856
  have hD : 0 < ArtinGaloisNs846.x * (1 + θ) := mul_pos hx0 (by linarith)
  have hD1 : 1 ≤ ArtinGaloisNs846.x * (1 + θ) := one_le_mul_of_one_le_of_one_le hx1 (by linarith)
  have h_tot_deg_le_hyp_12 : matrixLinearDef_622 R = (ArtinGaloisNs846.x * (1 + θ))⁻¹ := rfl
  have hdR : derivDef_48 R = min (matrixLinearDef_622 R) (ArtinGaloisNs846.x ^ (-14 : ℝ)) := rfl
  have h_lt_hyp_478 : 0 < matrixLinearDef_622 R := by rw [h_tot_deg_le_hyp_12]; exact inv_pos.mpr hD
  have h_le_hyp_150 : matrixLinearDef_622 R ≤ 1 := by rw [h_tot_deg_le_hyp_12]; exact inv_le_one_of_one_le₀ hD1
  have h_lt_hyp_1148 : 0 < ArtinGaloisNs846.x ^ (-14 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have h_eq_hyp_6528 : 0 < ArtinGaloisNs846.x ^ (-12 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have h_step_hyp_33724 : ArtinGaloisNs846.x ^ (-14 : ℝ) ≤ ArtinGaloisNs846.x ^ (-12 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have h_step_hyp_2160 : ArtinGaloisNs846.x ^ (-14 : ℝ) ≤ 1 / 4 := by
    refine (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (-14 : ℝ) ≤ -1)).trans ?_
    rw [Real.rpow_neg_one, inv_le_comm₀ hx0 (by norm_num)]
    norm_num
    linarith
  have h_step_hyp_27294 : ArtinGaloisNs846.x ^ (-14 : ℝ) = (ArtinGaloisNs846.x ^ (14 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hx0.le, ← Real.rpow_natCast]
    norm_num
  have h_step_hyp_13094 : ArtinGaloisNs846.x ^ (-11 : ℝ) = ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ (-12 : ℝ) := by
    rw [show (-11 : ℝ) = 1 + (-12) by norm_num, Real.rpow_add hx0, Real.rpow_one]
  have h_lt_hyp_1504 : 0 < derivDef_48 R := by rw [hdR]; exact lt_min h_lt_hyp_478 h_lt_hyp_1148
  have h_le_hyp_15114 : derivDef_48 R ≤ ArtinGaloisNs846.x ^ (-14 : ℝ) := by rw [hdR]; exact min_le_right _ _
  have h_step_hyp_24392 : matrixLinearDef_622 R * ArtinGaloisNs846.x ^ (-14 : ℝ) ≤ derivDef_48 R := by
    rw [hdR]
    exact le_min (mul_le_of_le_one_right h_lt_hyp_478.le (h_step_hyp_2160.trans (by norm_num)))
      (mul_le_of_le_one_left h_lt_hyp_1148.le h_le_hyp_150)
  set S := R.Z + R.Z ^ 2 + 1 with hS
  have hZ2 : R.Z ≤ R.Z ^ 2 := by nlinarith
  have hS1 : 1 ≤ S := by nlinarith
  have hS0 : 0 ≤ S := by linarith
  have val_fld_3972 : S ≤ 3 * R.Z ^ 2 := by nlinarith
  refine ⟨h_lt_hyp_1504, h_le_hyp_15114.trans h_step_hyp_2160, by rw [hdR]; exact min_le_left _ _, ?_, h_le_hyp_150, val_fld_588,
    one_le_pow₀ val_fld_588, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [h_tot_deg_le_hyp_12]
    exact inv_anti₀ hD (mul_le_mul_of_nonneg_left (by linarith) hx0.le)
  ·
    have h_le_hyp_8492 : R.Z ≤ R.Z ^ 17 := le_self_pow₀ val_fld_588 (by norm_num)
    calc ArtinGaloisNs846.w.artinGaloisDef_1328 * S ≤ R.Z * S := mul_le_mul_of_nonneg_right h_le_hyp_3178 hS0
      _ ≤ R.Z * (3 * R.Z ^ 2) := mul_le_mul_of_nonneg_left val_fld_3972 h_diff_hyp.le
      _ = 3 * R.Z ^ 3 := by ring
      _ ≤ R.Z ^ 17 * R.Z ^ 3 := by
          have : (0 : ℝ) ≤ R.Z ^ 3 := by positivity
          nlinarith
      _ = R.Z ^ 20 := by ring
  ·
    set y := 2 * S / derivDef_48 R with hy
    have hy1 : 1 ≤ y := by
      rw [hy, le_div_iff₀ h_lt_hyp_1504]
      linarith [h_le_hyp_15114.trans h_step_hyp_2160]
    have h_log_le_hyp_718 : 0 ≤ Real.log y := Real.log_nonneg hy1
    have h_step_hyp_10622 : y ≤ 2 * S * (ArtinGaloisNs846.x ^ 14 * (ArtinGaloisNs846.x * (1 + θ))) := by
      have prop_fld_1538 : 0 ≤ 2 * S * (ArtinGaloisNs846.x ^ 14 * (ArtinGaloisNs846.x * (1 + θ))) := by
        have := hD.le
        positivity
      have key : 2 * S ≤ 2 * S * (ArtinGaloisNs846.x ^ 14 * (ArtinGaloisNs846.x * (1 + θ))) * (matrixLinearDef_622 R * ArtinGaloisNs846.x ^ (-14 : ℝ)) := by
        rw [h_tot_deg_le_hyp_12, h_step_hyp_27294]
        apply le_of_eq
        field_simp
      rw [hy, div_le_iff₀ h_lt_hyp_1504]
      exact key.trans (mul_le_mul_of_nonneg_left h_step_hyp_24392 prop_fld_1538)
    have hM : 2 * S * (ArtinGaloisNs846.x ^ 14 * (ArtinGaloisNs846.x * (1 + θ))) ≤ 12 * R.Z ^ 17 * E := by
      have h1 : ArtinGaloisNs846.x ^ 14 ≤ R.Z ^ 14 := pow_le_pow_left₀ hx0.le h_step_hyp_54742 14
      have h2 : ArtinGaloisNs846.x * (1 + θ) ≤ R.Z * (2 * E) :=
        mul_le_mul h_step_hyp_54742 (by linarith) (by linarith) h_diff_hyp.le
      have h3 : ArtinGaloisNs846.x ^ 14 * (ArtinGaloisNs846.x * (1 + θ)) ≤ R.Z ^ 14 * (R.Z * (2 * E)) :=
        mul_le_mul h1 h2 hD.le (by positivity)
      have h4 : 0 ≤ ArtinGaloisNs846.x ^ 14 * (ArtinGaloisNs846.x * (1 + θ)) := by have := hD.le; positivity
      calc 2 * S * (ArtinGaloisNs846.x ^ 14 * (ArtinGaloisNs846.x * (1 + θ))) ≤ 2 * (3 * R.Z ^ 2) * (R.Z ^ 14 * (R.Z * (2 * E))) :=
            mul_le_mul (by linarith) h3 h4 (by positivity)
        _ = 12 * R.Z ^ 17 * E := by ring
    have h_log_height_hyp_32 : Real.log y ≤ 12 * R.Z ^ 17 + R.Z ^ primitiveElementConstant := by
      have hy0 : 0 < y := by linarith
      have hP : 0 < 12 * R.Z ^ 17 := by positivity
      calc Real.log y ≤ Real.log (12 * R.Z ^ 17 * E) := Real.log_le_log hy0 (h_step_hyp_10622.trans hM)
        _ = Real.log (12 * R.Z ^ 17) + R.Z ^ primitiveElementConstant := by
            rw [Real.log_mul hP.ne' (Real.exp_pos _).ne', Real.log_exp]
        _ ≤ 12 * R.Z ^ 17 + R.Z ^ primitiveElementConstant := by
            linarith [Real.log_le_sub_one_of_pos hP]
    have hW : Real.log y ≤ 13 * R.Z ^ (primitiveElementConstant + 17) := by
      have h1 : R.Z ^ 17 ≤ R.Z ^ (primitiveElementConstant + 17) := pow_le_pow_right₀ val_fld_588 (by omega)
      have h2 : R.Z ^ primitiveElementConstant ≤ R.Z ^ (primitiveElementConstant + 17) := pow_le_pow_right₀ val_fld_588 (by omega)
      linarith
    have hP0 : 0 < R.Z ^ (primitiveElementConstant + 20) := by positivity
    have h_le_hyp_11694 : 104 ≤ R.Z ^ 2 := by rw [sq]; nlinarith only [h_le_hyp_9648]
    have hh : R.Z ^ (10 * (convexMeasureDef_830 + primitiveElementConstant) + 100) ≤ ArtinGaloisNs846.h := R.prop_fld_1728
    have deriv_coeff_nat_deg_le_lem_6 : R.Z ^ (primitiveElementConstant + 22) ≤ R.Z ^ (10 * (convexMeasureDef_830 + primitiveElementConstant) + 100) := pow_le_pow_right₀ val_fld_588 (by omega)
    have infPlaceFinPlaceDiscrDef : 0 ≤ ArtinGaloisNs846.h := le_trans (by positivity) hh
    have h_step_hyp_18126 : 0 ≤ S * Real.log y := mul_nonneg hS0 h_log_le_hyp_718
    calc 2 * ArtinGaloisNs846.w.artinGaloisDef_1328 * S * Real.log y = 2 * ArtinGaloisNs846.w.artinGaloisDef_1328 * (S * Real.log y) := by ring
      _ ≤ 2 * R.Z * (S * Real.log y) := by nlinarith only [h_le_hyp_3178, h_step_hyp_18126]
      _ ≤ 2 * R.Z * (3 * R.Z ^ 2 * (13 * R.Z ^ (primitiveElementConstant + 17))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul val_fld_3972 hW h_log_le_hyp_718 (by positivity)) (by           linarith)
      _ = 78 * R.Z ^ (primitiveElementConstant + 20) := by ring
      _ ≤ 3 / 4 * (R.Z ^ (primitiveElementConstant + 20) * R.Z ^ 2) := by nlinarith only [hP0, h_le_hyp_11694]
      _ = 3 / 4 * R.Z ^ (primitiveElementConstant + 22) := by ring
      _ ≤ 3 / 4 * ArtinGaloisNs846.h := by linarith
      _ ≤ 3 / 4 * (ArtinGaloisNs846.I * ArtinGaloisNs846.h) := by nlinarith only [hI1, infPlaceFinPlaceDiscrDef]
  ·
    set s := Real.sqrt (ArtinGaloisNs846.x * ArtinGaloisNs846.I) with hs
    have hs1 : 1 ≤ s := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ s := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hx1 hI1)
    have h_le_hyp_3590 : 0 ≤ Real.log ArtinGaloisNs846.x := by linarith
    have h_le_hyp_812 : 0 ≤ 2 * ArtinGaloisNs846.x ^ (-12 : ℝ) * s + ArtinGaloisNs846.x ^ (-12 : ℝ) + 5 * derivDef_48 R := by
      nlinarith only [h_lt_hyp_1504, h_eq_hyp_6528, hs1]
    have h_subset_hyp_210 : 2 * ArtinGaloisNs846.x ^ (-12 : ℝ) * s + ArtinGaloisNs846.x ^ (-12 : ℝ) + 5 * derivDef_48 R ≤ 8 * (ArtinGaloisNs846.x ^ (-12 : ℝ) * s) := by
      have h1 : derivDef_48 R ≤ ArtinGaloisNs846.x ^ (-12 : ℝ) := h_le_hyp_15114.trans h_step_hyp_33724
      have h2 : ArtinGaloisNs846.x ^ (-12 : ℝ) ≤ ArtinGaloisNs846.x ^ (-12 : ℝ) * s := le_mul_of_one_le_right h_eq_hyp_6528.le hs1
      linarith
    have hc : ArtinGaloisNs846.w.artinGaloisDef_1328 + 1 ≤ 2 * Real.log ArtinGaloisNs846.x := by linarith
    have val_fld_2864 : 0 ≤ ArtinGaloisNs846.x ^ (-12 : ℝ) * s * Real.log ArtinGaloisNs846.x := by
      exact mul_nonneg (mul_nonneg h_eq_hyp_6528.le (by linarith)) h_le_hyp_3590
    calc 4 * (ArtinGaloisNs846.w.artinGaloisDef_1328 + 1) * (2 * ArtinGaloisNs846.x ^ (-12 : ℝ) * s + ArtinGaloisNs846.x ^ (-12 : ℝ) + 5 * derivDef_48 R)
        ≤ 4 * (2 * Real.log ArtinGaloisNs846.x) * (2 * ArtinGaloisNs846.x ^ (-12 : ℝ) * s + ArtinGaloisNs846.x ^ (-12 : ℝ) + 5 * derivDef_48 R) := by
          nlinarith only [hc, h_le_hyp_812]
      _ ≤ 4 * (2 * Real.log ArtinGaloisNs846.x) * (8 * (ArtinGaloisNs846.x ^ (-12 : ℝ) * s)) :=
          mul_le_mul_of_nonneg_left h_subset_hyp_210 (by linarith)
      _ = 64 * (ArtinGaloisNs846.x ^ (-12 : ℝ) * s * Real.log ArtinGaloisNs846.x) := by ring
      _ ≤ ArtinGaloisNs846.x * (ArtinGaloisNs846.x ^ (-12 : ℝ) * s * Real.log ArtinGaloisNs846.x) := mul_le_mul_of_nonneg_right hx val_fld_2864
      _ = ArtinGaloisNs846.x ^ (-11 : ℝ) * s * Real.log ArtinGaloisNs846.x := by rw [h_step_hyp_13094]; ring
  ·
    calc (1 : ℝ≥0) = Real.toNNReal 1 := Real.toNNReal_one.symm
      _ ≤ (ArtinGaloisNs846.x ^ 10).toNNReal := Real.toNNReal_le_toNNReal (one_le_pow₀ hx1)
  ·
    rw [Real.coe_toNNReal _ (by positivity)]
    exact h_le_hyp_12930

end ArtinGaloisNs1772

end ArtinDedekindLSeries
