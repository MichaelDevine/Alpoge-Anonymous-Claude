module

public import Proofs.ArtinGalois.ArtinGaloisNs2488ArtinGaloisExists

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814.ConvexMeasureNs760
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs36

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}

theorem convex_measure_le_lem_224 {m : ℕ} {a : ConvexMeasureNs884 L} (ha : ArtinGaloisNs2378 w sc c B m a) (hS : sc.ω.S.Nonempty) :
    sumDef_566 m a ≤ sc.T ^ 2 / 4 := by
  obtain ⟨-, hmn, g, hR, -, h_mem_hyp_1824⟩ := ha
  obtain ⟨⟨-, ⟨-, matrix_linear_eq_lem_5150, -⟩⟩, -, -, prop_fld_2202⟩ := hR
  have hβ := g.val_fld_5168
  have hη := g.val_fld_6058
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  set h_step_hyp_17286 : ℝ := (g.K : ℝ) * g.η with h_le_hyp_7728
  have h_le_hyp_12638 : 0 ≤ h_step_hyp_17286 := mul_nonneg (Nat.cast_nonneg _) hη.le
  have hle : g.β ≤ g.β * Real.exp h_step_hyp_17286 := le_mul_of_one_le_right hβ.le (Real.one_le_exp h_le_hyp_12638)
  have key : ∀ τ k, ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) / μ ≤ h_step_hyp_17286 := by
    intro τ k
    have hg : Integrable ((Set.Ioc g.β (g.β * Real.exp h_step_hyp_17286)).indicator fun μ => μ⁻¹)
        (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioc).restrict
      exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc g.β (g.β * Real.exp h_step_hyp_17286)) =>
        (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    calc ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β (g.β * Real.exp h_step_hyp_17286)).indicator (fun μ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (a τ k μ).2 (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : a τ k μ = 0
            · simp only [h, NNReal.coe_zero, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (hβ.trans hx.1).le) μ
            · have hmem : ∃ i < g.K, μ ∈ g.absDef_114 i := by
                by_contra hno
                simp only [not_exists, not_and] at hno
                exact h ((h_mem_hyp_1824 τ).2.1.2 k μ hno)
              obtain ⟨i, h_step_hyp_53404, hi⟩ := hmem
              have core_arithmetic_prop_lem_2620 : μ ∈ Set.Ioc g.β (g.β * Real.exp h_step_hyp_17286) := by
                refine ⟨lt_of_le_of_lt ?_ hi.1, hi.2.trans ?_⟩
                · exact le_mul_of_one_le_right hβ.le
                    (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hη.le))
                · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le
                  have : ((i : ℝ) + 1) ≤ g.K := by exact_mod_cast h_step_hyp_53404
                  exact mul_le_mul_of_nonneg_right this hη.le
              rw [Set.indicator_of_mem core_arithmetic_prop_lem_2620]
              have hμ0 : (0 : ℝ) < μ := hμ
              have polynomial_rings_lt_lem_106 : (a τ k μ : ℝ) ≤ 1 := by exact_mod_cast (h_mem_hyp_1824 τ).2.2 k μ
              dsimp only
              rw [div_eq_mul_inv]
              calc (a τ k μ : ℝ) * μ⁻¹ ≤ 1 * μ⁻¹ := by gcongr
                _ = μ⁻¹ := one_mul _
      _ = h_step_hyp_17286 := by
          rw [setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.2 (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi hβ.le)),
            ← intervalIntegral.integral_of_le hle,
            integral_inv_of_pos hβ (mul_pos hβ (Real.exp_pos _)),
            mul_div_cancel_left₀ _ hβ.ne', Real.log_exp]
  have h_log_le_hyp_1104 : h_step_hyp_17286 ≤ Real.log sc.T := by
    calc h_step_hyp_17286 = Real.log (Real.exp h_step_hyp_17286) := (Real.log_exp _).symm
      _ ≤ Real.log sc.T := Real.log_le_log (Real.exp_pos _) matrix_linear_eq_lem_5150
  have h_log_le_hyp_614 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
  have h_le_hyp_7224 : (m : ℝ) ≤ sc.T := by
    obtain ⟨P, hP⟩ := hS
    have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.prop_fld_2172 P hP
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have h_log_hyp_74 : 1 ≤ Real.log sc.Y := by
      have he : Real.exp 1 ≤ sc.Y := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log sc.Y := Real.log_le_log (Real.exp_pos _) he
    have hmn' : (m : ℝ) ≤ sc.n := by exact_mod_cast hmn
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    calc (m : ℝ) ≤ sc.n := hmn'
      _ ≤ sc.n * Real.log sc.Y := le_mul_of_one_le_right core_arithmetic_le_lem_1142 h_log_hyp_74
      _ ≤ sc.T := sc.log_le_fld_60
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [w.finrank_card_le_lem_2, ← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have h_le_hyp_118 : 64 * (Fintype.card w.D : ℝ) ^ 2 ≤ sc.T := by
    set d : ℝ := (Fintype.card w.D : ℝ) with hd
    have h_le_hyp_1492 : d ^ 10 ≤ sc.T := (pow_le_pow_left₀ (by linarith) hdc 10).trans prop_fld_2202
    rcases Nat.lt_or_ge (Fintype.card w.D) 2 with h2 | h2
    · have : Fintype.card w.D = 1 := by have := w.card_le_lem_8; omega
      rw [hd, this]
      norm_num
      linarith
    · have h2' : (2 : ℝ) ≤ d := by rw [hd]; exact_mod_cast h2
      have h_dvd_hyp_98 : (256 : ℝ) ≤ d ^ 8 := by
        calc (256 : ℝ) = 2 ^ 8 := by norm_num
          _ ≤ d ^ 8 := pow_le_pow_left₀ (by norm_num) h2' 8
      have : 64 * d ^ 2 ≤ d ^ 10 := by
        have has_deriv_eq_lem_62 : 0 ≤ d ^ 2 := sq_nonneg d
        calc 64 * d ^ 2 ≤ d ^ 8 * d ^ 2 := by nlinarith
          _ = d ^ 10 := by ring
      linarith
  have h_le_hyp_1674 : 4 * (Fintype.card w.D : ℝ) * Real.log sc.T ≤ sc.T := by
    set d : ℝ := (Fintype.card w.D : ℝ) with hd
    have hs0 : 0 < Real.sqrt sc.T := Real.sqrt_pos.2 val_fld_2864
    have diff_on_diff_exists_lem_8 : Real.log sc.T ≤ 2 * Real.sqrt sc.T := by
      have h1 := Real.log_le_sub_one_of_pos hs0
      rw [Real.log_sqrt val_fld_2864.le] at h1
      linarith
    have h_dvd_hyp_98 : 8 * d ≤ Real.sqrt sc.T := by
      have := Real.sqrt_le_sqrt h_le_hyp_118
      rwa [show 64 * d ^ 2 = (8 * d) ^ 2 by ring, Real.sqrt_sq (by linarith)] at this
    have hss : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt val_fld_2864.le
    calc 4 * d * Real.log sc.T ≤ 4 * d * (2 * Real.sqrt sc.T) :=
          mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (by linarith)
      _ = (8 * d) * Real.sqrt sc.T := by ring
      _ ≤ Real.sqrt sc.T * Real.sqrt sc.T := mul_le_mul_of_nonneg_right h_dvd_hyp_98 hs0.le
      _ = sc.T := hss
  have h_sum_hyp_174 : ∀ τ, IsPrimeSumIntegralNeZeroPred m (a τ) ≤ sc.T * Real.log sc.T := by
    intro τ
    unfold IsPrimeSumIntegralNeZeroPred
    calc ∑ k ∈ Finset.range m, ∫ μ in Set.Ioi (0 : ℝ), (a τ k μ : ℝ) / μ
        ≤ ∑ _k ∈ Finset.range m, Real.log sc.T :=
          Finset.sum_le_sum fun k _ => (key τ k).trans h_log_le_hyp_1104
      _ = m * Real.log sc.T := by simp
      _ ≤ sc.T * Real.log sc.T := mul_le_mul_of_nonneg_right h_le_hyp_7224 h_log_le_hyp_614
  unfold sumDef_566
  calc ∑ τ, IsPrimeSumIntegralNeZeroPred m (a τ) ≤ ∑ h_step_hyp_22570 : L ≃ₐ[ℚ] L, sc.T * Real.log sc.T :=
        Finset.sum_le_sum fun τ _ => h_sum_hyp_174 τ
    _ = (Fintype.card w.D : ℝ) * (sc.T * Real.log sc.T) := by
        rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    _ ≤ sc.T ^ 2 / 4 := by nlinarith

end ArtinDedekindLSeries.ArtinGaloisNs36.ArtinGaloisNs2814.ConvexMeasureNs760
