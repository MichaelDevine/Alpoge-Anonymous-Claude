module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticNs2796
public import Proofs.CoreArithmetic.ArtinDedekindLSeriesLogPrimeSumPart2
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisCard
public import Proofs.ArtinGalois.ArtinGaloisNs3036PrimeLe46
public import Proofs.ArtinGalois.ArtinGaloisNs3036ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs3036LinIndepEq
public import Proofs.ArtinGalois.ArtinGaloisNs3036LogExpLe
public import Proofs.ArtinGalois.ArtinGaloisNs3036LogExpLePart2
public import Proofs.ArtinGalois.ArtinGaloisNs3036ExpCardLe
public import Proofs.ArtinGalois.ArtinGaloisNs3036LogSqrtLe
public import Proofs.ArtinGalois.ArtinGaloisNs3036LogLe172
public import Proofs.ArtinGalois.ArtinGaloisNs3036ArtinGalois478
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisLePart7

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


open ArtinGaloisNs3036

open Classical in
theorem artin_galois_le_lem_1760 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) (hR : IsGaloisExistsPred6 L) (hC : ArtinGaloisNs2122 (idealDiscrPrimeDef L)) :
    ∃ K₀ Q cH : ℕ, ∀ (β₀ A a : ℝ), 0 < β₀ → β₀ ≤ 1 / 10 → 12 ≤ A → 0 ≤ a → ∀ h_le_hyp_6298 : ℕ,
    ∃ convexMeasureDef_830 primitiveElementConstant c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B, x₀ ≤ ArtinGaloisNs846.x → 1 ≤ ArtinGaloisNs846.I → Nonempty (ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant) := by
  obtain ⟨Q, hQp, h_le_hyp_8546, h_step_hyp_19510⟩ := discr_prime_le_lem L
  obtain ⟨h_step_hyp_54872, h_le_hyp_14576⟩ := artin_galois_exists_lem_506 L hH 20
  obtain ⟨h_step_hyp_57078, h_le_hyp_6440, h_step_hyp_41090⟩ := artin_galois_prop_lem_1424 hR
  obtain ⟨X₀, h_step_hyp_40824⟩ := prime_le_lem_46 hC
  refine ⟨max Q (NumberField.discr L).natAbs, Q, max h_step_hyp_54872 1, ?_⟩
  intro β₀ A a hβ₀ h_step_hyp_11720 hA ha h_le_hyp_6298
  have core_arithmetic_eq_lem_3242 : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  obtain ⟨c', h_le_hyp_11486, h_mem_hyp_2456⟩ := ArtinDedekindLSeries.ArtinGaloisNs36.log_exists_lem_36 hH (h_le_hyp_6298 + 8) (by omega)
  have h_eq_hyp_1070 : 5 * ((h_le_hyp_6298 + 2 : ℕ) : ℝ) * h_step_hyp_57078 + 1 ≤ ((5 * (h_le_hyp_6298 + 2) * ⌈h_step_hyp_57078⌉₊ + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil h_step_hyp_57078
    push_cast
    nlinarith
  obtain ⟨h_step_hyp_17854, deriv_coeff_nat_deg_le_lem_6⟩ := log_le_lem_172 a ha (max h_step_hyp_54872 1) (Fintype.card (L ≃ₐ[ℚ] L)) (h_le_hyp_6298 + 2)
    (5 * (h_le_hyp_6298 + 2) * ⌈h_step_hyp_57078⌉₊ + 1) c' (h_le_hyp_6298 + 8) h_le_hyp_6298 h_step_hyp_57078 h_le_hyp_6440 (by omega) (by omega) rfl h_le_hyp_11486 h_eq_hyp_1070
  refine ⟨h_le_hyp_6298 + 2, 5 * (h_le_hyp_6298 + 2) * ⌈h_step_hyp_57078⌉₊ + 1, max h_step_hyp_17854 (max h_step_hyp_54872 1), fun c hc B => ?_⟩
  obtain ⟨h_step_hyp_9696, hxp⟩ := deriv_coeff_nat_deg_le_lem_6 c (le_of_max_le_left hc) B
  obtain ⟨h_step_hyp_54520, hxs⟩ := log_sqrt_le_lem_42 a ha (max h_step_hyp_54872 1) (Fintype.card (L ≃ₐ[ℚ] L)) (max Q (NumberField.discr L).natAbs)
    core_arithmetic_eq_lem_3242 h_step_hyp_57078 B
  obtain ⟨h_step_hyp_2826, hxg⟩ := log_exp_le_lem_144 a ha
  obtain ⟨h_step_hyp_30250, hxt⟩ := log_exp_le_lem_30 a ha
  refine ⟨max (max (max h_step_hyp_9696 h_step_hyp_54520) (max h_step_hyp_2826 h_step_hyp_30250)) (max X₀ 100), fun ArtinGaloisNs846 hx hI => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨h_step_hyp_49590, hxs'⟩, h_mem_hyp_984, h_step_hyp_22210⟩, h_step_hyp_27792, h_le_hyp_1736⟩ := hx
  have hS := ArtinGaloisNs846.prime_val_lt_lem_2
  have hx1 : (1 : ℝ) ≤ ArtinGaloisNs846.x := by linarith
  have hx0 : (0 : ℝ) < ArtinGaloisNs846.x := by linarith
  have hcpos : 1 ≤ c := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hc)
  have val_fld_5822 : (1 : ℝ) ≤ ArtinGaloisNs846.sc.T := by linarith [ArtinGaloisNs846.sc.artin_galois_le_lem_1846]
  have h_step_hyp_26740 : (1 : ℝ) ≤ ArtinGaloisNs846.h := le_trans (one_le_pow₀ val_fld_5822) hS.prop_fld_1688
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) < ArtinGaloisNs846.h := by linarith
  have h_le_hyp_4734 : (1 : ℝ) ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.sc.T := by nlinarith
  have h_le_hyp_3136 : (1 : ℝ) ≤ ArtinGaloisNs846.sc.lo := le_trans (one_le_pow₀ h_le_hyp_4734) hS.convex_measure_le_lem_1784
  have h_le_hyp_11400 : ArtinGaloisNs846.sc.lo ≤ ArtinGaloisNs846.sc.Y := by
    obtain ⟨P, hP⟩ : ArtinGaloisNs846.sc.ω.S.Nonempty := by
      by_contra coeff_ne_zero_of_val_lem
      rw [Finset.not_nonempty_iff_eq_empty] at coeff_ne_zero_of_val_lem
      have := ArtinGaloisNs846.sc.ω.artin_galois_eq_of_sum_lem_26
      rw [coeff_ne_zero_of_val_lem, Finset.sum_empty] at this
      exact zero_ne_one this
    exact le_trans (ArtinGaloisNs846.sc.computable_exists_lem_38 P hP).1 (ArtinGaloisNs846.sc.computable_exists_lem_38 P hP).2
  have val_fld_1540 : (1 : ℝ) ≤ coreArithmeticDef_1700 a (max h_step_hyp_54872 1) := by
    unfold coreArithmeticDef_1700
    have : (0 : ℝ) ≤ ((max h_step_hyp_54872 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have h_log_le_hyp_1170 : X₀ ≤ ArtinGaloisNs846.x ^ coreArithmeticDef_1700 a (max h_step_hyp_54872 1) := by
    refine le_trans h_step_hyp_27792 ?_
    calc ArtinGaloisNs846.x = ArtinGaloisNs846.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ ArtinGaloisNs846.x ^ coreArithmeticDef_1700 a (max h_step_hyp_54872 1) := Real.rpow_le_rpow_of_exponent_le hx1 val_fld_1540
  obtain ⟨q₀, h_step_hyp_15492, h_step_hyp_12726, h_eq_hyp_2072, h_log_le_hyp_442⟩ := h_step_hyp_40824 _ h_log_le_hyp_1170
  obtain ⟨h_prod_le_hyp_14, h_le_hyp_9648, h_step_hyp_54742, h_le_hyp_3178, h_step_hyp_15636, h_step_hyp_5020, h_le_hyp_13696, h_step_hyp_27582, hxq, h_step_hyp_63392, h_step_hyp_7916, h_step_hyp_31380, h_step_hyp_20786, h_step_hyp_62604⟩ :=
    hxs ArtinGaloisNs846.x hxs' ArtinGaloisNs846.sc.lo ArtinGaloisNs846.sc.Y ArtinGaloisNs846.w.artinGaloisDef_1328 ArtinGaloisNs846.q q₀ h_le_hyp_3136 h_le_hyp_11400 hS.log_le_fld_68 hS.artin_galois_le_lem_1856 ArtinGaloisNs846.log_le_fld_28 (Nat.cast_pos.2 (Nat.pos_of_ne_zero ArtinGaloisNs846.val_fld_724.out)) h_eq_hyp_2072 h_log_le_hyp_442
  have h_le_hyp_4406 : 10 * h_step_hyp_57078 * max ArtinGaloisNs846.w.artinGaloisDef_1328 1 ≤ coreArithmeticDef_2394 (Fintype.card (L ≃ₐ[ℚ] L)) q₀ ArtinGaloisNs846.x a := by
    rwa [abs_of_pos (by linarith : (0 : ℝ) < h_step_hyp_57078)] at h_le_hyp_13696
  set Z := coreArithmeticDef_2394 (Fintype.card (L ≃ₐ[ℚ] L)) q₀ ArtinGaloisNs846.x a with h_step_hyp_32496
  obtain ⟨h_step_hyp_42110, h_le_hyp_12366, h_step_hyp_29474, h_step_hyp_20100, h_le_hyp_9106, h_eq_hyp_6026, h_step_hyp_35940, h_step_hyp_63368, hB1, h_le_hyp_8376, h_mem_hyp_2286, h_step_hyp_8472, h_step_hyp_24956, h_sum_eq_hyp_52, hγ, hβ₁⟩ :=
    hxp ArtinGaloisNs846.x ArtinGaloisNs846.sc.T ArtinGaloisNs846.h ArtinGaloisNs846.sc.lo ArtinGaloisNs846.sc.Y ArtinGaloisNs846.sc.ω.Λ ArtinGaloisNs846.w.artinGaloisDef_1328 Z h_step_hyp_49590 hS.artin_galois_le_lem_1846 hS.prop_fld_1688 hS.convex_measure_le_lem_1784 hS.prop_fld_1558 h_le_hyp_11400
      hS.log_le_fld_68 h_step_hyp_54742 h_prod_le_hyp_14 h_le_hyp_4406
  have val_fld_588 : (1 : ℝ) ≤ Z := by linarith
  have h_le_hyp_10282 : Z ≤ Z ^ (h_le_hyp_6298 + 2) := le_self_pow₀ val_fld_588 (by omega)
  have h_le_hyp_14216 : (100 : ℝ) ≤ Z ^ (h_le_hyp_6298 + 2) := le_trans h_le_hyp_9648 h_le_hyp_10282
  have h_le_hyp_7276 : ArtinGaloisNs846.w.artinGaloisDef_1328 ^ 10 ≤ Z ^ (h_le_hyp_6298 + 2) := le_trans h_le_hyp_3178 h_le_hyp_10282
  have hn1 : 1 ≤ ⌈Z⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨c'', sc', prop_fld_290, h_step_hyp_25444, h_step_hyp_56588, hY', hn', hT', matrix_linear_eq_zero_lem_1192, hτ', hG', ⟨ℛ⟩⟩ :=
    h_mem_hyp_2456 ArtinGaloisNs846.w ArtinGaloisNs846.sc (Z ^ (h_le_hyp_6298 + 2)) ⌈Z⌉₊ (ArtinGaloisNs846.h * ArtinGaloisNs846.x * Z ^ (h_le_hyp_6298 + 2))
      (AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs718.mono (w := ArtinGaloisNs846.w) h_step_hyp_35940 hS.val_fld_2066) hS.artin_galois_le_lem_1012 hS.prop_fld_1294 h_le_hyp_14216 h_le_hyp_7276 h_step_hyp_29474 hn1 h_step_hyp_63368
      hB1 h_le_hyp_8376 h_mem_hyp_2286
  have h_lt_hyp_1564 : (0 : ℝ) < Z ^ (h_le_hyp_6298 + 2) := lt_of_lt_of_le one_pos (le_trans val_fld_588 h_le_hyp_10282)
  have h_diff_hyp : (0 : ℝ) < Z := lt_of_lt_of_le one_pos val_fld_588
  have he'' : sc'.e = (sc'.T ^ (h_le_hyp_6298 + 8))⁻¹ := by rw [matrix_linear_eq_zero_lem_1192, hT']
  have h_lt_hyp_260 : 0 < ArtinGaloisNs846.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) ArtinGaloisNs846.prop_fld_2004
  have h_le_hyp_772 : ArtinGaloisNs846.x ^ 6 ≤ ((⌈ArtinGaloisNs846.x ^ 6⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have h_le_hyp_11898 : ((⌈ArtinGaloisNs846.x ^ 6⌉₊ : ℕ) : ℝ) ≤ ArtinGaloisNs846.x ^ 7 := by
    have h1 : ((⌈ArtinGaloisNs846.x ^ 6⌉₊ : ℕ) : ℝ) < ArtinGaloisNs846.x ^ 6 + 1 := Nat.ceil_lt_add_one (by positivity)
    have core_arithmetic_eq_lem_23628 : (1 : ℝ) ≤ ArtinGaloisNs846.x ^ 6 := one_le_pow₀ hx1
    have h2 : ArtinGaloisNs846.x ^ 6 + 1 ≤ ArtinGaloisNs846.x ^ 7 := by
      rw [pow_succ]
      have h7 : ArtinGaloisNs846.x ^ 6 * 2 ≤ ArtinGaloisNs846.x ^ 6 * ArtinGaloisNs846.x := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    linarith
  have h_lt_hyp_1072 : (0 : ℝ) < ((⌈ArtinGaloisNs846.x ^ 6⌉₊ : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) h_le_hyp_772
  have h_lt_hyp_1552 : 0 < ⌈ArtinGaloisNs846.x ^ 6⌉₊ := by exact_mod_cast h_lt_hyp_1072
  have h_le_hyp_4202 : ArtinGaloisNs846.x ^ (-6 : ℝ) = (ArtinGaloisNs846.x ^ 6)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have h_eq_hyp_9676 : ArtinGaloisNs846.x ^ (-7 : ℝ) = (ArtinGaloisNs846.x ^ 7)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have h_step_hyp_26174 : ArtinGaloisNs846.η * ArtinGaloisNs846.x ^ (-7 : ℝ) ≤ ArtinGaloisNs846.η / ((⌈ArtinGaloisNs846.x ^ 6⌉₊ : ℕ) : ℝ) := by
    rw [h_eq_hyp_9676, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left h_lt_hyp_260.le h_lt_hyp_1072 h_le_hyp_11898
  have h_step_hyp_58968 : ArtinGaloisNs846.η / ((⌈ArtinGaloisNs846.x ^ 6⌉₊ : ℕ) : ℝ) ≤ ArtinGaloisNs846.η * ArtinGaloisNs846.x ^ (-6 : ℝ) := by
    rw [h_le_hyp_4202, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left h_lt_hyp_260.le (by positivity) h_le_hyp_772
  have h_lt_hyp_558 : 0 < ArtinGaloisNs846.η / ((⌈ArtinGaloisNs846.x ^ 6⌉₊ : ℕ) : ℝ) := div_pos h_lt_hyp_260 h_lt_hyp_1072
  have h_step_hyp_47344 : ArtinGaloisNs846.η / ((⌈ArtinGaloisNs846.x ^ 6⌉₊ : ℕ) : ℝ) ≤ 1 / 50 :=
    le_trans (div_le_self h_lt_hyp_260.le (by exact_mod_cast h_lt_hyp_1552)) ArtinGaloisNs846.prop_fld_1322
  have hK₁ : ((⌈ArtinGaloisNs846.x ^ 6⌉₊ * ArtinGaloisNs846.K : ℕ) : ℝ) * (ArtinGaloisNs846.η / ((⌈ArtinGaloisNs846.x ^ 6⌉₊ : ℕ) : ℝ)) = Real.log ArtinGaloisNs846.x := by
    rw [← ArtinGaloisNs846.matrix_linear_eq_lem_10742]; push_cast; field_simp
  obtain ⟨h_step_hyp_36320, h_step_hyp_12936, h_step_hyp_58652, h_step_hyp_41666⟩ := hxt ArtinGaloisNs846.x h_step_hyp_22210 ArtinGaloisNs846.η (ArtinGaloisNs846.η / ((⌈ArtinGaloisNs846.x ^ 6⌉₊ : ℕ) : ℝ)) ArtinGaloisNs846.h Z q₀
    (⌈ArtinGaloisNs846.x ^ 6⌉₊ * ArtinGaloisNs846.K) infPlaceFinPlaceDiscrDef h_lt_hyp_558 h_step_hyp_47344 ArtinGaloisNs846.prop_fld_2004 h_step_hyp_26174 hK₁ hxq h_step_hyp_63392
  have h_le_hyp_8398 : (1 : ℝ) ≤ q₀ := le_trans hx1 hxq
  have h_le_hyp_10774 : (1 : ℝ) ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have h_le_hyp_8130 : (q₀ : ℝ) ^ 3 ≤ Z := by
    have h3 : (q₀ : ℝ) ^ 3 ≤ (q₀ : ℝ) ^ 10 := pow_le_pow_right₀ h_le_hyp_8398 (by norm_num)
    have h_step_hyp_48100 : (q₀ : ℝ) ^ 10 ≤ (q₀ : ℝ) ^ 10 * ArtinGaloisNs846.x ^ (4 * (a + 30)) :=
      le_mul_of_one_le_right (by positivity) h_le_hyp_10774
    linarith
  have h_le_hyp_8862 : (q₀ : ℝ) ^ 2 ≤ Z := le_trans (pow_le_pow_right₀ h_le_hyp_8398 (by norm_num)) h_le_hyp_8130
  have h_ne_zero_hyp_1458 : 0 ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.x := by positivity
  have h_card_lt_hyp : ∀ g : CoreArithmeticNs2422, (g.K : ℝ) ≤ Z → Real.exp (g.K * g.η) ≤ Z → ArtinGaloisNs846.h * ArtinGaloisNs846.x / (Real.exp 1 * Z) ≤ g.β →
      g.β ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.x → ArtinGaloisNs846.w.ArtinGaloisNs1530 (h_le_hyp_6298 + 8) sc' g := by
    intro g hK hE hb1 hb2
    obtain ⟨h_le_hyp_7862, h_step_hyp_40746, h_le_hyp_10894, h_mem_hyp_2684, -, -⟩ := hβ₁ g.β hb1 hb2
    have h_step_hyp_14172 := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs718.mono (w := ArtinGaloisNs846.w) h_eq_hyp_6026 hS.val_fld_2066
    have hw : ArtinGaloisNs1314 (h_le_hyp_6298 + 8) sc' g sc'.T := by
      unfold AnalyticZeroFree.ArtinGaloisNs1314
      rw [hT', h_step_hyp_56588, hY', h_step_hyp_25444]
      exact ⟨le_trans hK h_le_hyp_10282, le_trans hE h_le_hyp_10282, h_step_hyp_40746, h_le_hyp_10894, h_mem_hyp_2684, hS.prop_fld_1294, h_step_hyp_14172.core_arithmetic_exists_lem_36, hS.artin_galois_le_lem_1012⟩
    refine ⟨⟨⟨le_of_eq he'', ?_⟩, hw⟩, hw, ?_, ?_⟩
    · rw [hτ']
      exact inv_anti₀ (pow_pos h_lt_hyp_1564 _) (le_trans (pow_le_pow_right₀ (le_trans val_fld_588 h_le_hyp_10282) prop_fld_290) h_le_hyp_7862)
    · rw [hT', h_step_hyp_25444, h_step_hyp_56588]; exact h_step_hyp_14172
    · rw [hT']; exact h_le_hyp_7276
  obtain ⟨cp, hcp⟩ := h_step_hyp_41090 ArtinGaloisNs846.w.toConvexMeasureReductionNs ArtinGaloisNs846.w.artinGaloisDef_1328 ArtinGaloisNs846.w.m0 ArtinGaloisNs846.w.val_fld_6436
  obtain ⟨s, hs, hscard⟩ := finrank_card_iff_lem (L := L) (q₀ ^ 2)
  have h_ne_zero_hyp_738 : Q ≤ max Q (NumberField.discr L).natAbs := le_max_left _ _
  have h_step_hyp_39086 : max Q (NumberField.discr L).natAbs < q₀ := by exact_mod_cast h_step_hyp_27582
  have h_le_hyp_224 : q₀ ≤ q₀ ^ 2 := Nat.le_self_pow (by norm_num) _
  have hmem : ∀ p : CoreArithmeticNs226 L, p ∈ s.filter (fun p : CoreArithmeticNs226 L => max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∨
      (p.1.P : ℕ) = Q) ↔ (max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∧ (p.1.P : ℕ) ≤ q₀ ^ 2) ∨
      (p.1.P : ℕ) = Q := by
    intro p
    rw [Finset.mem_filter, hs]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr h2
    · rintro (⟨h1, h2⟩ | h2)
      · exact ⟨h2, Or.inl h1⟩
      · exact ⟨by omega, Or.inr h2⟩
  set supp := s.filter (fun p : CoreArithmeticNs226 L => max Q (NumberField.discr L).natAbs < (p.1.P : ℕ) ∨ (p.1.P : ℕ) = Q)
    with hsupp
  have h_le_hyp_4856 : ∀ p ∈ supp, 5 ≤ (p.1.P : ℕ) := by
    intro p hp
    rcases (hmem p).1 hp with ⟨h1, -⟩ | h2 <;> omega
  have hleq : ∀ p ∈ supp, (p.1.P : ℕ) ≤ q₀ ^ 2 := fun p hp => (hs p).1 (Finset.mem_filter.1 hp).1
  have convexMeasureDef_320 := fun (p : CoreArithmeticNs226 L) (hp : p ∈ supp) =>
    hxg ArtinGaloisNs846.x h_mem_hyp_984 ArtinGaloisNs846.h Z q₀ (p.1.P : ℕ) infPlaceFinPlaceDiscrDef (h_le_hyp_4856 p hp) (hleq p hp) hxq h_step_hyp_63392
  have h_lt_hyp_12 : 0 < IsCoreArithmeticLePred332 ArtinGaloisNs846.h ArtinGaloisNs846.x q₀ := by unfold IsCoreArithmeticLePred332; positivity
  have h_step_hyp_39658 : ArtinGaloisNs846.h * ArtinGaloisNs846.x / (Real.exp 1 * Z) ≤ IsCoreArithmeticLePred332 ArtinGaloisNs846.h ArtinGaloisNs846.x q₀ := by
    unfold IsCoreArithmeticLePred332
    refine div_le_div_of_nonneg_left h_ne_zero_hyp_1458 (by positivity) ?_
    have : Z ≤ Real.exp 1 * Z := le_mul_of_one_le_left h_diff_hyp.le (by linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  have h_le_hyp_9676 : IsCoreArithmeticLePred332 ArtinGaloisNs846.h ArtinGaloisNs846.x q₀ ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.x := by
    unfold IsCoreArithmeticLePred332
    exact div_le_self h_ne_zero_hyp_1458 (one_le_pow₀ h_le_hyp_8398)
  have h_le_hyp_13804 : ((h_le_hyp_6298 + 8 : ℕ) : ℝ) ≤ sc'.T := by
    rw [hT']; exact le_trans (by exact_mod_cast h_le_hyp_11486) h_step_hyp_24956
  have h_exp_le_hyp_136 : ∀ y : ℝ, y ≤ Z → y ≤ Real.exp (sc'.T ^ 5) := by
    intro y hy
    have h1 : Z ≤ sc'.T ^ 5 := by
      rw [hT']
      exact le_trans h_le_hyp_10282 (le_self_pow₀ (le_trans val_fld_588 h_le_hyp_10282) (by norm_num))
    linarith [Real.add_one_le_exp (sc'.T ^ 5)]
  have h_exp_le_hyp_144 : ArtinGaloisNs846.w.artinGaloisDef_1328 ≤ Real.exp (sc'.T ^ 5) := by
    refine h_exp_le_hyp_136 _ (le_trans (le_max_left _ 1) (le_trans ?_ h_le_hyp_4406))
    have : (1 : ℝ) ≤ 10 * h_step_hyp_57078 := by linarith
    have h0 : (0 : ℝ) ≤ max ArtinGaloisNs846.w.artinGaloisDef_1328 1 := le_trans zero_le_one (le_max_right _ _)
    exact le_mul_of_one_le_left h0 this
  have h_exp_le_hyp_12 : sc'.G ≤ Real.exp (sc'.T ^ 5) := by
    rw [hG', hT']
    have hc : (Z ^ (h_le_hyp_6298 + 2)) ^ c'' ≤ (Z ^ (h_le_hyp_6298 + 2)) ^ c' := pow_le_pow_right₀ (le_trans val_fld_588 h_le_hyp_10282) prop_fld_290
    calc ArtinGaloisNs846.h * ArtinGaloisNs846.x * Z ^ (h_le_hyp_6298 + 2) * (Z ^ (h_le_hyp_6298 + 2)) ^ c''
        ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.x * Z ^ (h_le_hyp_6298 + 2) * (Z ^ (h_le_hyp_6298 + 2)) ^ c' :=
          mul_le_mul_of_nonneg_left hc (mul_nonneg h_ne_zero_hyp_1458 h_lt_hyp_1564.le)
      _ = ArtinGaloisNs846.h * ArtinGaloisNs846.x * (Z ^ (h_le_hyp_6298 + 2)) ^ (c' + 1) := by ring
      _ ≤ _ := h_step_hyp_8472
  let G : ∀ p : CoreArithmeticNs226 L, p ∈ supp → CoreArithmeticNs2422 := fun p hp =>
    coreArithmeticDef_1006 ArtinGaloisNs846.x a ArtinGaloisNs846.h q₀ (p.1.P : ℕ) h_lt_hyp_12 (convexMeasureDef_320 p hp).1 (convexMeasureDef_320 p hp).2.1
  have h_step_hyp_55326 : ∀ p (hp : p ∈ supp), ArtinGaloisNs846.w.ArtinGaloisNs1530 (h_le_hyp_6298 + 8) sc' (G p hp) := fun p hp =>
    h_card_lt_hyp _ (convexMeasureDef_320 p hp).2.2.2.2.2.2.2.1 (convexMeasureDef_320 p hp).2.2.2.2.2.2.2.2.1 h_step_hyp_39658 h_le_hyp_9676
  have h_step_hyp_19890 : ∀ g : CoreArithmeticNs2422, g.β ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.x → g.β * sc'.T ≤ ArtinGaloisNs846.h * ArtinGaloisNs846.x * Z ^ (h_le_hyp_6298 + 2) := by
    intro g hg
    rw [hT']
    exact mul_le_mul_of_nonneg_right hg h_lt_hyp_1564.le
  have h_step_hyp_30138 : ∀ p : CoreArithmeticNs226 L, ∃ S : ConvexMeasureIncNs ArtinGaloisNs846.w.toConvexMeasureReductionNs cp p, ∀ hp : p ∈ supp,
      S.len ≤ Real.exp ((sc'.T ^ 5) ^ h_step_hyp_57078 * h_step_hyp_57078) ∧
      Indep S (artinGaloisDef_328 ℛ (G p hp)) ((G p hp).β * Z).toNNReal sc'.T
        (h_step_hyp_57078 * max ArtinGaloisNs846.w.artinGaloisDef_1328 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))) := by
    intro p
    by_cases hp : p ∈ supp
    · obtain ⟨hA1, h_step_hyp_7626⟩ := (hβ₁ _ h_step_hyp_39658 h_le_hyp_9676).2.2.2.2
      obtain ⟨S, h1, h2⟩ := artin_galois_prop_of_exp_lem_4 ℛ h_le_hyp_6440 hcp p (G p hp) Z (by omega) h_le_hyp_13804 he''
        (by rw [h_step_hyp_56588, hY']; exact h_le_hyp_11400) (h_step_hyp_55326 p hp) (h_step_hyp_19890 _ h_le_hyp_9676) hA1 (by rw [hT']; exact h_step_hyp_7626) h_exp_le_hyp_12 h_exp_le_hyp_144
      exact ⟨S, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨(polynomial_rings_exists_lem_214 hcp p).some, fun h => absurd h hp⟩
  have h_ne_hyp_298 : (0 : ℝ) < q₀ := by linarith
  have hu : (0 : ℝ) < (q₀ : ℝ) ^ ArtinGaloisNs846.sc.n * ArtinGaloisNs846.sc.lo ^ 3 := mul_pos (pow_pos h_ne_hyp_298 _) (pow_pos (by linarith) _)
  have h_mem_hyp_3092 : (q₀ : ℝ) ^ ArtinGaloisNs846.sc.n * ArtinGaloisNs846.sc.lo ^ 3 ≤ ArtinGaloisNs846.q := by rw [hS.n_eq]; exact h_step_hyp_62604
  obtain ⟨r', h_lt_hyp_86, h_le_hyp_4118⟩ := artin_galois_le_lem_2068 (by omega : 2 ≤ Q) hu h_mem_hyp_3092
  have hℓ : 0 ≤ Real.exp ((sc'.T ^ 5) ^ h_step_hyp_57078 * h_step_hyp_57078) := (Real.exp_pos _).le
  have hcard : (supp.card : ℝ) ≤ Z := by
    have h1 : (supp.card : ℝ) ≤ s.card := by exact_mod_cast Finset.card_filter_le _ _
    have h2 : (Module.finrank ℚ L : ℝ) = Fintype.card (L ≃ₐ[ℚ] L) := by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]
    have h3 := hscard
    rw [h2] at h3
    push_cast at h3
    linarith
  have h_step_hyp_24352 : matrixLinearDef_20 (fun p => Classical.choose (h_step_hyp_30138 p)) supp ≤
      Real.exp (Z ^ (5 * (h_le_hyp_6298 + 2) * ⌈h_step_hyp_57078⌉₊ + 1)) := by
    have h1 := log_card_le_lem_174 (fun p => Classical.choose (h_step_hyp_30138 p)) supp hℓ (M := (q₀ : ℝ) ^ 2)
      (fun p hp => by exact_mod_cast hleq p hp) (fun p hp => ((Classical.choose_spec (h_step_hyp_30138 p)) hp).1)
    refine le_trans h1 (le_trans ?_ h_sum_eq_hyp_52)
    have h_ne_zero_hyp_608 : 0 ≤ Real.log ((q₀ : ℝ) ^ 2) * Real.exp ((sc'.T ^ 5) ^ h_step_hyp_57078 * h_step_hyp_57078) :=
      mul_nonneg (Real.log_nonneg (one_le_pow₀ h_le_hyp_8398)) hℓ
    calc (supp.card : ℝ) * (Real.log ((q₀ : ℝ) ^ 2) * Real.exp ((sc'.T ^ 5) ^ h_step_hyp_57078 * h_step_hyp_57078))
        ≤ Z * (Z * Real.exp ((sc'.T ^ 5) ^ h_step_hyp_57078 * h_step_hyp_57078)) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_right h_step_hyp_20786 hℓ) h_ne_zero_hyp_608 h_diff_hyp.le
      _ = Z ^ 2 * Real.exp (((Z ^ (h_le_hyp_6298 + 2)) ^ 5) ^ h_step_hyp_57078 * h_step_hyp_57078) := by rw [hT']; ring
  refine ⟨{
    I_pos := hI
    ideal_prime_card_le_lem_2 := hA
    prop_fld_306 := ha
    val_fld_1568 := hβ₀
    prop_fld_6 := h_step_hyp_11720
    prop_fld_1034 := h_ne_zero_hyp_738
    discr_le_of_finrank_norm_lem := by rw [Int.abs_eq_natAbs]; exact_mod_cast le_max_right _ _
    discr_dvd_fld_2 := h_step_hyp_19510
    artin_galois_ne_lem_14 := artin_galois_prop_lem_478 (h_le_hyp_14576 ArtinGaloisNs846.w) (le_max_left _ _)
    prop_fld_356 := le_max_right _ _
    prop_fld_2240 := le_trans (le_max_right _ _) hc
    prop_fld_2082 := h_step_hyp_20100
    prime_fld := hQp
    prop_fld_470 := h_le_hyp_8546
    M₀ := ⌈ArtinGaloisNs846.x ^ 6⌉₊
    val_fld_2190 := h_lt_hyp_1552
    prop_fld_1756 := h_step_hyp_26174
    prop_fld_44 := h_step_hyp_58968
    q₀ := q₀
    prime_fld_4 := h_step_hyp_15492
    prop_fld_272 := h_step_hyp_12726
    prop_fld_724 := h_eq_hyp_2072
    prop_fld_2394 := h_log_le_hyp_442
    Z := Z
    card_le_fld_14 := le_of_eq rfl
    schemes_curves_le_lem_160 := h_prod_le_hyp_14
    prop_fld_1142 := h_le_hyp_9648
    sc' := sc'
    B' := ArtinGaloisNs846.h * ArtinGaloisNs846.x * Z ^ (h_le_hyp_6298 + 2)
    matrixDef_284 := h_le_hyp_6298 + 8
    ℛ := ℛ
    prop_fld_284 := hT'
    n'_eq := hn'
    prop_fld_1090 := h_step_hyp_25444
    prop_fld_1988 := h_step_hyp_56588
    Y'_eq := hY'
    artin_galois_le_lem_1856 := h_le_hyp_3178
    prop_fld_2272 := by rw [hn']; exact Nat.le_ceil _
    log_sqrt_le_fld_2 := by rw [h_step_hyp_56588]; exact h_step_hyp_15636
    log_sqrt_le_fld := by rw [hY']; exact h_step_hyp_5020
    val_fld_690 := h_step_hyp_39086
    prop_fld_1728 := h_step_hyp_42110
    convex_measure_le_lem_4204 := by rw [hT']; exact h_le_hyp_12366
    prop_fld_838 := by omega
    e'_eq := he''
    tot_deg_le_lem_36 := by
      calc ArtinGaloisNs846.sc.e ≤ (ArtinGaloisNs846.sc.T ^ c)⁻¹ := hS.tot_deg_le_lem_36
        _ ≤ ((Z ^ (h_le_hyp_6298 + 2)) ^ (h_le_hyp_6298 + 8 + 2))⁻¹ := h_le_hyp_9106
        _ = sc'.e / sc'.T ^ 2 := by rw [matrix_linear_eq_zero_lem_1192, hT', pow_add, mul_inv, div_eq_mul_inv]
    val_fld_2746 := expDef_52 ArtinGaloisNs846.x (ArtinGaloisNs846.η / ((⌈ArtinGaloisNs846.x ^ 6⌉₊ : ℕ) : ℝ)) ArtinGaloisNs846.h q₀ (⌈ArtinGaloisNs846.x ^ 6⌉₊ * ArtinGaloisNs846.K) infPlaceFinPlaceDiscrDef h_lt_hyp_558 h_step_hyp_47344
    val_fld_4000 := IsLogLePred26 ArtinGaloisNs846.x (ArtinGaloisNs846.η / ((⌈ArtinGaloisNs846.x ^ 6⌉₊ : ℕ) : ℝ)) q₀
    prop_fld_1456 := rfl
    exp_eq_fld := rfl
    exp_le_fld_4 := h_step_hyp_36320
    prop_fld_868 := h_step_hyp_12936
    val_fld_5282 := by
      refine h_card_lt_hyp _ h_step_hyp_58652 h_step_hyp_41666 (le_trans ?_ h_step_hyp_36320) (le_trans h_step_hyp_12936 (div_le_self h_ne_zero_hyp_1458 (one_le_pow₀ h_le_hyp_8398)))
      refine div_le_div_of_nonneg_left h_ne_zero_hyp_1458 (by positivity) ?_
      exact mul_le_mul_of_nonneg_left h_le_hyp_8862 (Real.exp_pos 1).le
    prop_fld_378 := h_step_hyp_19890 _ (le_trans h_step_hyp_12936 (div_le_self h_ne_zero_hyp_1458 (one_le_pow₀ h_le_hyp_8398)))
    prop_fld_160 := rfl
    cp := cp
    prop_fld_288 := fun p => Classical.choose (h_step_hyp_30138 p)
    supp := supp
    mem_supp := hmem
    β := IsCoreArithmeticLePred332 ArtinGaloisNs846.h ArtinGaloisNs846.x q₀
    β_eq := rfl
    γ := h_step_hyp_57078 * max ArtinGaloisNs846.w.artinGaloisDef_1328 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))
    pl := fun p hp => {
      core_arithmetic_le_lem_6742 := h_le_hyp_4856 p hp
      pow_le := by
        rw [galois_finrank_card_eq_lem_4 ArtinGaloisNs846.w.toConvexMeasureReductionNs]
        refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _) h_step_hyp_7916
        exact_mod_cast hleq p hp
      MatrixLinearNs718 := Classical.choose (artin_galois_eq_lem_7994 p)
      frob := Classical.choose_spec (artin_galois_eq_lem_7994 p)
      g := G p hp
      exp_eventually_lem_18 := h_step_hyp_55326 p hp
      prop_fld_2382 := h_step_hyp_19890 _ h_le_hyp_9676
      core_arithmetic_ne_lem_180 := (convexMeasureDef_320 p hp).2.2.2.2.2.2.2.1
      exp_le_of_log_lem_10 := (convexMeasureDef_320 p hp).2.2.2.2.2.2.2.2.1
      N₁ := coreArithmeticDef_1306 ArtinGaloisNs846.x a
      m₁ := logDef_10 ArtinGaloisNs846.x a (p.1.P : ℕ)
      CoreArithmeticNs2718 := logDef_32 ArtinGaloisNs846.x a q₀ (p.1.P : ℕ)
      prop_fld_1156 := (convexMeasureDef_320 p hp).2.2.1
      prop_fld_324 := (convexMeasureDef_320 p hp).2.2.2.1
      prop_fld_2270 := (convexMeasureDef_320 p hp).2.2.2.2.1
      prop_fld_1272 := (convexMeasureDef_320 p hp).2.2.2.2.2.1
      IsConvexMeasureLePred64 := (convexMeasureDef_320 p hp).2.2.2.2.2.2.1
      matrix_linear_eq_lem_10742 := rfl
      υ := logDef_80 ArtinGaloisNs846.sc.lo (p.1.P : ℕ)
      prop_fld_1228 := by rw [h_step_hyp_56588]; exact (artin_galois_le_lem_1198 h_le_hyp_3136 (by have := h_le_hyp_4856 p hp; omega)).1
      prop_fld_170 := by rw [h_step_hyp_56588]; exact (artin_galois_le_lem_1198 h_le_hyp_3136 (by have := h_le_hyp_4856 p hp; omega)).2
      γ := h_step_hyp_57078 * max ArtinGaloisNs846.w.artinGaloisDef_1328 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2))
      val_fld_704 := by
        have h1 : (0 : ℝ) < max ArtinGaloisNs846.w.artinGaloisDef_1328 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
        have h2 : (0 : ℝ) < sc'.T := by rw [hT']; exact h_lt_hyp_1564
        have h3 : (0 : ℝ) < sc'.e := by rw [he'']; positivity
        have h4 : (0 : ℝ) < h_step_hyp_57078 := by linarith
        positivity
      indep := ((Classical.choose_spec (h_step_hyp_30138 p)) hp).2 }
    prop_fld_414 := fun _ _ => rfl
    prop_fld_406 := fun _ _ => rfl
    prop_fld_2336 := fun _ _ => rfl
    log_eq_fld := fun _ _ => rfl
    exp_le_fld := fun p hp => (convexMeasureDef_320 p hp).2.2.2.2.2.2.2.2.2.1
    exp_lt_fld := fun p hp => (convexMeasureDef_320 p hp).2.2.2.2.2.2.2.2.2.2
    prop_fld_1178 := fun p hp => ⟨by show h_le_hyp_6298 ≤ h_le_hyp_6298 + 8; omega,
      by show Z ^ h_le_hyp_6298 ≤ sc'.T; rw [hT']; exact pow_le_pow_right₀ val_fld_588 (by omega),
      by
        show h_step_hyp_57078 * max ArtinGaloisNs846.w.artinGaloisDef_1328 1 * sc'.T ^ 2 * (10 * (sc'.e * sc'.T ^ 2)) ≤ (sc'.T ^ h_le_hyp_6298)⁻¹
        rw [matrix_linear_eq_zero_lem_1192, hT']; exact hγ⟩
    combinatorics_graph_le_lem_242 := h_step_hyp_24352
    r' := r'
    prop_fld_1184 := by rw [mul_assoc]; exact h_lt_hyp_86
    val_fld_1696 := by rw [mul_assoc]; exact h_le_hyp_4118 }⟩

end ArtinDedekindLSeries
