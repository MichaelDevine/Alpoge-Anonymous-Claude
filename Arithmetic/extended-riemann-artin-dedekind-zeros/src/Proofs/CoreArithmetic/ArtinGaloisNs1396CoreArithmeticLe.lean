module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesConvexMeasureLe
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.ArtinGalois.ArtinDedekindLSeriesFieldArtinGalois898

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1396

open AnalyticZeroFree

theorem core_arithmetic_le_lem_594 : ∃ linearRecurrenceDef_38 : ℕ, ∀ IsZmodLePred10 c : ℕ, (IsZmodLePred10 + 1) * linearRecurrenceDef_38 ≤ c → 20 * (IsZmodLePred10 + 2) ≤ c →
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) {B x : ℝ} {sc sc' : CoreArithmeticNs3364} {h : ℝ}, ConvexMeasureNs30 c B x sc h →
    sc'.ω = sc.ω → sc'.n = sc.n → sc'.T = sc.T → sc'.e = (sc.T ^ (IsZmodLePred10 + 1))⁻¹ → sc'.τ = sc.τ →
    sc'.G = sc.G → sc'.lo = sc.lo → sc'.Y = sc.Y →
    ∀ {β₀ η : ℝ} {n N M : ℕ} (f : Fin N → ℤ → ℕ), 0 < β₀ → β₀ ≤ 1 / 100 → 0 < η → η ≤ 1 / 50 →
    ((artinGaloisDef_898 β₀ η : ℤ) : ℝ) ≤ sc.T → (∀ t, IsArtinGaloisNeZeroPred36 β₀ η n (f t)) → n ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], sc.Y ^ sc.n * (h * sc.T ^ (IsZmodLePred10 + 1)) ^ linearRecurrenceDef_38 ≤ q → (q : ℝ) ≤ Real.exp sc.T →
    Nonempty (∀ α : Fin N × Fin n × Fin M,
      w.ConvexMeasureNs1206 sc' q (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f α.1 k - α.2.1) h η)) := by
  obtain ⟨linearRecurrenceDef_38, matrix_eq_zero_lem_168⟩ := ArtinDedekindLSeries.exp_le_lem_282
  refine ⟨linearRecurrenceDef_38, ?_⟩
  intro IsZmodLePred10 c hc1 _ w B x sc sc' h hs hω hn hT he hτ hG hlo hY β₀ η n N M f h_ne_zero_hyp_1696 _ h_lt_hyp_1032 h_le_hyp_6070 hK hW hnn
    q _ polynomial_rings_eq_lem_774 norm_le_lem_540
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_mem_hyp_1064 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ val_fld_5822
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := h_mem_hyp_1064.trans hs.prop_fld_1688
  have h_step_hyp_17692 : linearRecurrenceDef_38 ≤ c := le_trans (Nat.le_mul_of_pos_left linearRecurrenceDef_38 (Nat.succ_pos IsZmodLePred10)) hc1
  have hTT' : sc.T ≤ sc.T ^ (IsZmodLePred10 + 1) := le_self_pow₀ val_fld_5822 (Nat.succ_ne_zero IsZmodLePred10)
  have h_le_hyp_15218 : (sc.T ^ (IsZmodLePred10 + 1)) ^ linearRecurrenceDef_38 ≤ sc.T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ val_fld_5822 hc1
  have h_lt_hyp_146 : 0 < (sc.T ^ (IsZmodLePred10 + 1)) ^ linearRecurrenceDef_38 := pow_pos (pow_pos val_fld_2864 _) _
  have h_mem_hyp_3552 : (h * sc.T ^ (IsZmodLePred10 + 1)) ^ linearRecurrenceDef_38 ≤ (h * sc.T) ^ c := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ h_step_hyp_26740 h_step_hyp_17692) h_le_hyp_15218 h_lt_hyp_146.le (pow_nonneg (by linarith) _)
  have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ (IsZmodLePred10 + 1)) ^ linearRecurrenceDef_38)⁻¹ := inv_anti₀ h_lt_hyp_146 h_le_hyp_15218
  have h_norm_lt_hyp_94 : 0 ≤ artinGaloisDef_898 β₀ η := by
    unfold artinGaloisDef_898
    exact Int.ceil_nonneg (div_pos h_ne_zero_hyp_1696 h_lt_hyp_1032).le
  have h_step_hyp_32 : (((artinGaloisDef_898 β₀ η).toNat : ℕ) : ℝ) = ((artinGaloisDef_898 β₀ η : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg h_norm_lt_hyp_94]
  have h_le_hyp_7728 : (((artinGaloisDef_898 β₀ η).toNat : ℕ) : ℝ) * η ≤ 1 := by
    rw [h_step_hyp_32]
    have h1 : ((artinGaloisDef_898 β₀ η : ℤ) : ℝ) < β₀ / η + 1 := by
      unfold artinGaloisDef_898
      exact Int.ceil_lt_add_one _
    have h2 : (β₀ / η + 1) * η = β₀ + η := by
      rw [add_mul, div_mul_cancel₀ _ h_lt_hyp_1032.ne', one_mul]
    have h3 := mul_lt_mul_of_pos_right h1 h_lt_hyp_1032
    linarith
  let g : CoreArithmeticNs2422 := ⟨h, η, (artinGaloisDef_898 β₀ η).toNat, by linarith, h_lt_hyp_1032, h_le_hyp_6070⟩
  have h_eq_hyp_6304 : ArtinGaloisNs1314 linearRecurrenceDef_38 sc' g (sc.T ^ (IsZmodLePred10 + 1)) := by
    unfold ArtinGaloisNs1314
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (((artinGaloisDef_898 β₀ η).toNat : ℕ) : ℝ) ≤ _
      rw [h_step_hyp_32]
      exact hK.trans hTT'
    · show Real.exp ((((artinGaloisDef_898 β₀ η).toNat : ℕ) : ℝ) * η) ≤ _
      calc Real.exp _ ≤ Real.exp 1 := Real.exp_le_exp.2 h_le_hyp_7728
        _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
        _ ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
        _ ≤ _ := hTT'
    · exact h_le_hyp_15218.trans hs.prop_fld_1688
    · rw [hlo]
      exact h_mem_hyp_3552.trans hs.convex_measure_le_lem_1784
    · rw [hω]
      exact h_mem_hyp_3552.trans hs.prop_fld_1558
    · rw [hlo]
      exact hs.prop_fld_1294
    · rw [hω, hlo]
      intro P hP
      obtain ⟨h1, h2⟩ := hs.thin P hP
      refine ⟨h1, h2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · rw [hY, hlo]
      exact hs.artin_galois_le_lem_1012
  have hτ' : sc'.τ ≤ ((sc.T ^ (IsZmodLePred10 + 1)) ^ linearRecurrenceDef_38)⁻¹ := by
    rw [hτ]
    have he0 := sc.polynomial_rings_lt_lem_40
    have core_arithmetic_exists_lem_828 : 0 ≤ sc.e / sc.T := div_nonneg he0.le val_fld_2864.le
    have core_arithmetic_eq_lem_3242 : sc.e / sc.T ≤ sc.e := div_le_self he0.le val_fld_5822
    have hi1 : (sc.T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_mem_hyp_1064
    have he1 := hs.tot_deg_le_lem_36
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.prop_fld_2020
      _ ≤ sc.e / sc.T := pow_le_of_le_one core_arithmetic_exists_lem_828 (by linarith) (by norm_num)
      _ ≤ _ := by linarith
  have h_step_hyp_2238 : ∀ α : Fin N × Fin n × Fin M,
      (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f α.1 k - α.2.1).ConvexMeasureSitesNs2 sc'.n 0 (artinGaloisDef_898 β₀ η) := by
    intro α
    obtain ⟨hle, hsupp⟩ := hW α.1
    refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k coeff_ne_zero_of_val_lem => ?_⟩
    · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
      split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
    · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
      split_ifs <;> first | exact le_rfl | exact zero_le_one
    · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
      have := hle k
      rw [hn] at hj
      exact if_neg (by omega)
    · have hj : j < f α.1 k - α.2.1 := by
        by_contra hc
        exact coeff_ne_zero_of_val_lem (by simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]; exact if_neg hc)
      have hf : f α.1 k ≠ 0 := by omega
      obtain ⟨h0, h1⟩ := hsupp k hf
      refine ⟨h0, ?_⟩
      have h2 : ((k : ℝ) + 1) ≤ β₀ / η := (le_div_iff₀ h_lt_hyp_1032).2 h1
      have h3 : (((k + 1 : ℤ)) : ℝ) ≤ ((artinGaloisDef_898 β₀ η : ℤ) : ℝ) := by
        push_cast
        unfold artinGaloisDef_898
        exact h2.trans (Int.le_ceil _)
      have h4 : k + 1 ≤ artinGaloisDef_898 β₀ η := by exact_mod_cast h3
      omega
  have hk : artinGaloisDef_898 β₀ η ≤ (g.K : ℤ) := Int.self_le_toNat _
  have h_step_hyp_41626 : sc'.Y ^ sc'.n * (g.β * sc.T ^ (IsZmodLePred10 + 1)) ^ linearRecurrenceDef_38 ≤ q := by
    rw [hY, hn]
    exact polynomial_rings_eq_lem_774
  have h_le_hyp_12590 : (q : ℝ) ≤ Real.exp sc'.T := by
    rw [hT]
    exact norm_le_lem_540
  exact matrix_eq_zero_lem_168 w sc' g (sc.T ^ (IsZmodLePred10 + 1)) (by rw [hT]; exact hTT') (by rw [he]) h_eq_hyp_6304
    (by rw [hG]; exact h_mem_hyp_3552.trans hs.prop_fld_2206) hτ' (by rw [hτ]; exact hs.prop_fld_1580)
    (fun α : Fin N × Fin n × Fin M => AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f α.1 k - α.2.1) (artinGaloisDef_898 β₀ η) h_step_hyp_2238 hk
    q h_step_hyp_41626 h_le_hyp_12590

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1396
