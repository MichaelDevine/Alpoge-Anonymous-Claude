module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogCardZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs716ConvexMeasurePred10
public import Proofs.CoreArithmetic.CoreArithmeticNs3702MatrixLinearLe
public import Proofs.ConvexMeasure.ConvexMeasureNs888ExpEq84
public import Proofs.CoreArithmetic.AnalyticZeroFreeDefect
public import Proofs.CoreArithmetic.AnalyticZeroFreeArithArtinGaloisEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem WittSubspaceNs8.convex_measure_le_lem_1272 {g : CoreArithmeticNs2422} (s : WittSubspaceNs8 g) (n : ℕ) :
    (1 - g.η) * sumIntegralDef_12 n s.convex_measure_eq_lem_2594 ≤ s.expSumDef := by
  classical
  have hβ := g.val_fld_5168
  have hη := g.val_fld_6058
  have h_le_hyp_6070 := g.prop_fld_1322
  have hm : ∀ i : ℕ, MeasurableSet (g.absDef_114 i) := fun i => measurableSet_Ioc
  have hle : ∀ i : ℕ, g.β * Real.exp (i * g.η) ≤ g.β * Real.exp ((i + 1) * g.η) := by
    intro i
    have : (i : ℝ) * g.η ≤ (i + 1) * g.η := by nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 this) hβ.le
  have hsub : ∀ i : ℕ, g.absDef_114 i ⊆ Set.Ioi 0 := by
    intro i μ hμ
    exact lt_trans (by positivity) hμ.1
  have hI : ∀ i : ℕ, Integrable ((g.absDef_114 i).indicator (fun _ => (1 : ℝ)))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    intro i
    have h : IntegrableOn (fun _ => (1 : ℝ)) (g.absDef_114 i) volume := by
      unfold CoreArithmeticNs2422.absDef_114
      exact (continuous_const.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (h.integrable_indicator (hm i)).integrableOn
  have matrix_linear_le_lem_796 : ∀ i : ℕ, ∫ μ in Set.Ioi (0 : ℝ), (g.absDef_114 i).indicator (fun _ => (1 : ℝ)) μ =
      g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η) := by
    intro i
    rw [integral_indicator (hm i), Measure.restrict_restrict (hm i), Set.inter_eq_left.mpr (hsub i),
      setIntegral_const]
    simp only [Measure.real, CoreArithmeticNs2422.absDef_114, Real.volume_Ioc, smul_eq_mul, mul_one]
    rw [ENNReal.toReal_ofReal (sub_nonneg.2 (hle i))]
  have matrix_linear_exists_lem_288 : ∀ (m : ℕ) (μ : ℝ), (s.convex_measure_eq_lem_2594 m μ : ℝ) = ∑ i ∈ Finset.range g.K,
      (if m < s.f i then (s.φ i : ℝ) else 0) * (g.absDef_114 i).indicator (fun _ => (1 : ℝ)) μ := by
    intro m μ
    simp only [WittSubspaceNs8.convex_measure_eq_lem_2594, NNReal.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hμ : μ ∈ g.absDef_114 i <;> split_ifs <;> simp [hμ, Set.indicator_apply]
  have hm1 : ∀ m : ℕ, ∫ μ in Set.Ioi (0 : ℝ), (s.convex_measure_eq_lem_2594 m μ : ℝ) = ∑ i ∈ Finset.range g.K,
      (if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) := by
    intro m
    simp_rw [matrix_linear_exists_lem_288 m]
    rw [integral_finset_sum _ (fun i _ => (hI i).const_mul _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, matrix_linear_le_lem_796 i]
  have hD : sumIntegralDef_12 n s.convex_measure_eq_lem_2594 = ∑ i ∈ Finset.range g.K,
      (∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) := by
    unfold sumIntegralDef_12
    simp_rw [hm1]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  rw [hD, Finset.mul_sum]
  unfold WittSubspaceNs8.expSumDef
  refine Finset.sum_le_sum fun i _ => ?_
  have h_step_hyp_51620 : (∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) ≤ (s.f i : ℝ) * s.φ i := by
    have hc : ((Finset.range n).filter (fun m => m < s.f i)).card ≤ s.f i := by
      calc _ ≤ (Finset.range (s.f i)).card := Finset.card_le_card (fun m hm => by
              simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; exact hm.2)
        _ = s.f i := Finset.card_range _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (NNReal.coe_nonneg _)
  have he := Real.exp_pos ((i : ℝ) * g.η)
  have h1 : Real.exp ((i + 1) * g.η) = Real.exp (i * g.η) * Real.exp g.η := by
    rw [← Real.exp_add]; ring_nf
  have h2 : (1 - g.η) * Real.exp g.η ≤ 1 := by
    have h3 := Real.add_one_le_exp (-g.η)
    have h4 : Real.exp (-g.η) * Real.exp g.η = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos g.η]
  have h_eq_hyp_322 : (1 - g.η) * (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)) ≤
      g.η * (g.β * Real.exp (i * g.η)) := by
    rw [h1]
    have h5 := mul_le_mul_of_nonneg_left h2 (le_of_lt (mul_pos hβ he))
    nlinarith [h5]
  have h_step_hyp_5524 : 0 ≤ 1 - g.η := by linarith
  have hlen0 := sub_nonneg.2 (hle i)
  have hfφ : 0 ≤ (s.f i : ℝ) * s.φ i := by positivity
  calc (1 - g.η) * ((∑ m ∈ Finset.range n, if m < s.f i then (s.φ i : ℝ) else 0) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η)))
      ≤ (1 - g.η) * (((s.f i : ℝ) * s.φ i) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η))) := by gcongr
    _ = ((s.f i : ℝ) * s.φ i) * ((1 - g.η) *
        (g.β * Real.exp ((i + 1) * g.η) - g.β * Real.exp (i * g.η))) := by ring
    _ ≤ ((s.f i : ℝ) * s.φ i) * (g.η * (g.β * Real.exp (i * g.η))) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 800000 in
theorem prime_le_lem_70 (hH : IsExpGaloisExistsPred) : ∃ c₂ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : CombinatoricsGraphNs232), IsArtinGaloisEqPred1330 w.A →
    ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ), CoreArithmeticNs2922 c sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (PolynomialRingsNs1658 : σ → WittSubspaceNs8 g) (q Ω : σ → ℕ) [∀ α, NeZero (q α)],
      Frame c' sc g S z N (fun α => (PolynomialRingsNs1658 α).convex_measure_eq_lem_2594) q Ω → (∀ α i, (PolynomialRingsNs1658 α).φ i = 1) →
      (∀ α i, (PolynomialRingsNs1658 α).f i ≤ sc.n) →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (PolynomialRingsNs1658 α).convex_measure_eq_lem_2594) (A : Finset σ) (Ps : Finset Nat.Primes),
      (∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T) →
    ∀ X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1), MatrixLinearNs1134 (fun ω k => X k ω) →
      -(2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β * S ^ c₂) -
          (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 4 ≤
        ∑ P ∈ Ps, Real.log P * (w.IsZmodPrimeEqPred P (w.zmodDef_132 N J X) (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω P A X) -
          N * ∑ α ∈ A, (PolynomialRingsNs1658 α).expSumDef) := by
  classical
  obtain ⟨c₂', mvpoly_poly_coeff_le_lem_92, hC⟩ := log_card_zmod_le_lem hH 7
  obtain ⟨cS, h_eq_hyp_9522⟩ := ConvexMeasureNs1356.ConvexMeasureNs716.log_card_le_lem_238 hH
  refine ⟨2 * c₂' + 13, mvpoly_poly_coeff_le_lem_92 + cS + 30, ?_⟩
  intro c' hc' w hI sc g S z hM σ _ _ N PolynomialRingsNs1658 q Ω _ hF hφ hf J A Ps hPs X hX
  have h_le_hyp_1344 : (100 : ℝ) ≤ S := le_trans hM.prop_fld_696 hM.core_arithmetic_le_lem_4808
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_ne_zero_hyp_1696 : 0 < g.β := g.val_fld_5168
  have hST : S ^ 30 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.prop_fld_548
  have h_step_hyp_55652 : sc.T ^ (mvpoly_poly_coeff_le_lem_92 + cS + 30) ≤ g.β := hM.exp_eventually_lem_18.2.2.2.1
  have h_le_hyp_2636 : sc.T ^ 30 ≤ g.β := le_trans (pow_le_pow_right₀ val_fld_5822 (by omega)) h_step_hyp_55652
  have h_le_hyp_6932 : sc.T ≤ g.β := le_trans (le_self_pow₀ val_fld_5822 (by norm_num)) h_le_hyp_2636
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := le_trans val_fld_5822 h_le_hyp_6932
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have h_le_hyp_1116 : S ≤ sc.T := le_trans (le_self_pow₀ hS1 (by norm_num)) hST
  have hS2 : S ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ hS1 (by norm_num)) hST
  have h_le_hyp_2896 : S ^ 20 ≤ (N : ℝ) := hF.convex_measure_le_lem_1188
  have h_le_hyp_9868 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hS1) h_le_hyp_2896
  have hN1 : 1 ≤ N := by exact_mod_cast h_le_hyp_9868
  rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α₀⟩⟩
  · have core_arithmetic_exists_lem_758 : Fintype.card σ = 0 := Fintype.card_eq_zero
    have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    have h_eq_hyp_3608 : w.zmodDef_132 N J X = 0 := by
      unfold CombinatoricsGraphNs232.zmodDef_132 CombinatoricsGraphNs232.IsZmodEqPred2
      rw [Finset.univ_eq_empty, disjoint_eq_zero_lem_2]
    rw [core_arithmetic_exists_lem_758, hA, h_eq_hyp_3608]
    simp [CombinatoricsGraphNs232.IsZmodPrimeEqPred, AnalyticZeroFree.mvpoly_poly_eq_lem_1076]
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨α₀⟩
  have h_step_hyp_19120 : (Fintype.card σ : ℝ) ≤ S := hF.card_le
  have h_step_hyp_21172 : (0 : ℝ) ≤ z := by linarith [hM.prop_fld_696]
  have h_step_hyp_3496 : z ≤ S := hM.core_arithmetic_le_lem_4808
  have h_eq_hyp_6356 : z ≤ sc.T := le_trans h_step_hyp_3496 h_le_hyp_1116
  have h_mem_hyp_2636 : (Fintype.card σ : ℝ) ≤ sc.T := le_trans h_step_hyp_19120 h_le_hyp_1116
  have val_fld_2826 : 1 ≤ Real.exp (g.K * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le)
  have val_fld_1674 : Real.exp (g.K * g.η) ≤ 2 := hM.exp_le_of_log_lem_10
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
  have hnz : (sc.n : ℝ) ≤ z := hM.inj_le_lem_42
  have matrix_linear_exists_lem_1318 : 0 ≤ expDef_66 sc g :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h_ne_zero_hyp_1696.le) (Real.exp_pos _).le
  have h_step_hyp_60990 : g.β ≤ expDef_66 sc g := by
    unfold expDef_66
    have : 1 ≤ (sc.n : ℝ) * Real.exp (g.K * g.η) := one_le_mul_of_one_le_of_one_le hn1 val_fld_2826
    nlinarith
  have polynomial_rings_eq_lem_2624 : expDef_66 sc g ≤ 2 * z * g.β := by
    unfold expDef_66
    have h1 : (sc.n : ℝ) * Real.exp (g.K * g.η) ≤ z * 2 := mul_le_mul hnz val_fld_1674 (Real.exp_pos _).le h_step_hyp_21172
    nlinarith
  have h_le_hyp_3730 : expDef_66 sc g ≤ g.β * sc.T := by
    have h_step_hyp_6958 : 2 * z ≤ sc.T := by nlinarith
    nlinarith
  have h_le_hyp_11338 : g.β / sc.T ≤ expDef_66 sc g := le_trans (div_le_self h_ne_zero_hyp_1696.le val_fld_5822) h_step_hyp_60990
  have hRS : ConvexMeasureNs326 cS sc g := ConvexMeasureNs326.mono (by omega) hM.exp_eventually_lem_18
  have h_le_hyp_88 : CoreArithmeticNs2922 mvpoly_poly_coeff_le_lem_92 sc g S z := ⟨ConvexMeasureNs326.mono (by omega) hM.exp_eventually_lem_18, hM.prop_fld_696, hM.core_arithmetic_le_lem_4808,
      le_trans (pow_le_pow_right₀ hS1 (by omega)) hM.prop_fld_548, hM.inj_le_lem_42, hM.log_le_fld_60, hM.core_arithmetic_ne_lem_180, hM.exp_le_of_log_lem_10, hM.prop_fld_1322,
      le_trans (pow_le_pow_right₀ h_le_hyp_5008 (by omega)) hM.prop_fld_2206⟩
  obtain ⟨hU, -⟩ := (convex_measure_iff_lem_316 (E := fun k ω => X k ω)).mp hX
  have h_le_hyp_11368 : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P₀, h_step_hyp_46222, -⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.exists sc.ω ((J α₀).names (X (α₀, ⟨0, hN1⟩)) (hU _)) sc.abs_le_lem_196
    have h7 : (7 : ℝ) ≤ P₀ := by exact_mod_cast sc.ω.prop_fld_2172 P₀ h_step_hyp_46222
    linarith [(sc.computable_exists_lem_38 P₀ h_step_hyp_46222).2]
  have h_step_hyp_32994 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ h_le_hyp_11368
  have hqm : ∀ c₀ : ℕ, c₀ ≤ c' → ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c₀ ≤ q α := fun c₀ hc α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_5008 hc) (by linarith)) (hF.artin_galois_le_lem_504 α)
  have h_step_hyp_14296 : ∀ α, 1 ≤ Ω α := fun α =>
    Nat.pos_of_dvd_of_pos (hF.prop_fld_1414 α) (Nat.pos_of_ne_zero (NeZero.ne (q α)))
  have h_le_hyp_14074 : ∀ α, sc.T ^ cS ≤ Ω α := by
    intro α
    have h1 : sc.Y ^ sc.n * (g.β * sc.T) ^ c' ≤ 2 * sc.T ^ c' * Ω α := le_trans (hF.artin_galois_le_lem_504 α) (hF.exp_le_fld_12 α)
    have h_step_hyp_29474 : 0 < sc.T ^ c' := pow_pos (by linarith) _
    have h_le_hyp_7862 : 0 ≤ g.β ^ c' * sc.T ^ c' := mul_nonneg (pow_nonneg h_ne_zero_hyp_1696.le _) h_step_hyp_29474.le
    rw [mul_pow] at h1
    have h2 : g.β ^ c' * sc.T ^ c' ≤ (2 * Ω α) * sc.T ^ c' := by nlinarith
    have h3 : g.β ^ c' ≤ 2 * Ω α := le_of_mul_le_mul_right h2 h_step_hyp_29474
    have h4 : g.β ≤ g.β ^ c' := le_self_pow₀ h_le_hyp_2972 (by omega)
    have e1 : sc.T ^ (cS + 1) ≤ sc.T ^ (mvpoly_poly_coeff_le_lem_92 + cS + 30) := pow_le_pow_right₀ val_fld_5822 (by omega)
    have e2 : 2 * sc.T ^ cS ≤ sc.T ^ (cS + 1) := by
      rw [pow_succ]; nlinarith [pow_pos (by linarith : (0 : ℝ) < sc.T) cS]
    linarith
  have h_step_hyp_31284 : ∀ α, (Ω α : ℝ) * sc.T ^ cS ≤ q α := fun α => le_trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ val_fld_5822 (by omega)) (Nat.cast_nonneg _)) (hF.prop_fld_964 α)
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ (mvpoly_poly_coeff_le_lem_92 + cS + 30))⁻¹ := hM.exp_eventually_lem_18.1.1
    have h_mem_hyp_1064 : 0 < sc.T ^ (mvpoly_poly_coeff_le_lem_92 + cS + 30) := pow_pos (by linarith) _
    have h2 : 100 * sc.T ≤ sc.T ^ (mvpoly_poly_coeff_le_lem_92 + cS + 30) := by
      have : sc.T ^ 2 ≤ sc.T ^ (mvpoly_poly_coeff_le_lem_92 + cS + 30) := pow_le_pow_right₀ val_fld_5822 (by omega)
      have h_le_hyp_11280 : 100 * sc.T ≤ sc.T ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right h_le_hyp_13692 (by linarith)
      linarith
    have h3 : sc.e * sc.T ^ (mvpoly_poly_coeff_le_lem_92 + cS + 30) ≤ 1 := by
      calc _ ≤ (sc.T ^ (mvpoly_poly_coeff_le_lem_92 + cS + 30))⁻¹ * sc.T ^ (mvpoly_poly_coeff_le_lem_92 + cS + 30) := mul_le_mul_of_nonneg_right h1 h_mem_hyp_1064.le
        _ = 1 := inv_mul_cancel₀ h_mem_hyp_1064.ne'
    calc 100 * sc.e * sc.T = sc.e * (100 * sc.T) := by ring
      _ ≤ sc.e * sc.T ^ (mvpoly_poly_coeff_le_lem_92 + cS + 30) := mul_le_mul_of_nonneg_left h2 sc.polynomial_rings_lt_lem_40.le
      _ ≤ 1 := h3
  have h_le_hyp_7728 : (g.K : ℝ) * g.η ≤ 1 := by linarith [Real.add_one_le_exp ((g.K : ℝ) * g.η)]
  have h_le_hyp_12638 : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) g.val_fld_6058.le
  have h_ne_zero_hyp_1976 : (sc.n : ℝ) * (g.K * g.η) ≤ z := by nlinarith
  have h_le_hyp_4618 : (N : ℝ) ^ 10 ≤ sc.T := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg N) hF.exp_le_lem_612 10
    rwa [← Real.rpow_natCast (sc.T ^ (1 / 10 : ℝ)) 10, ← Real.rpow_mul (by linarith),
      show (1 / 10 : ℝ) * ((10 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h
  have hs : ∀ (α : σ) (_ : Nat.Primes), (if α ∈ A then expDef_66 sc g else 0) = 0 ∨
      (g.β / sc.T ≤ (if α ∈ A then expDef_66 sc g else 0) ∧
        (if α ∈ A then expDef_66 sc g else 0) ≤ g.β * sc.T) := by
    intro α _
    by_cases h : α ∈ A
    · right; rw [if_pos h]; exact ⟨h_le_hyp_11338, h_le_hyp_3730⟩
    · left; rw [if_neg h]
  have h_step_hyp_40234 : ∀ (α : σ) (_ : Nat.Primes), (if α ∈ A then expDef_66 sc g else 0) ≤ expDef_66 sc g := by
    intro α _; split_ifs <;> linarith
  have prop_fld_1244 : 0 < ((N : ℝ) ^ 2 * S ^ 10)⁻¹ := inv_pos.2 (mul_pos (pow_pos (by linarith) 2) (pow_pos (by linarith) 10))
  have hδ1 : ((N : ℝ) ^ 2 * S ^ 10)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_hyp_9868) (one_le_pow₀ hS1))
  let ν : MatrixLinearNs110.ConvexMeasureNs w.A :=
    { supp := Ps
      n := fun ℓ => (w.A.pl ℓ).nu_2 (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω ℓ A X)
      convex_measure_eq_lem_7024 := fun ℓ => ((w.A.pl ℓ).abs_eq_zero_lem_218 (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω ℓ A X) 0).2.1 }
  have h_lt_hyp_1986 : ∀ P ∈ Ps, ν.n P = (w.A.pl P).nu_2 (core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N =>
      (if k.1 ∈ A then expDef_66 sc g else 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) := fun P _ => by
    show (w.A.pl P).nu_2 (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω P A X) = _
    rw [ConvexMeasureNs1356.ConvexMeasureNs888.zmod_mem_of_prime_lem_2 w N (expDef_66 sc g) Ω P A X hX]
  obtain ⟨y, hyR, h_step_hyp_37684, h_mem_hyp_2138⟩ := h_eq_hyp_9522 w hI sc g hRS σ h_mem_hyp_2636 PolynomialRingsNs1658 hf (fun _ => g.β * Real.exp (g.K * g.η))
    (fun α => ConvexMeasureNs1356.ConvexMeasureNs888.IsPolynomialRingsLePred (PolynomialRingsNs1658 α)) q z (hqm cS (by omega)) hF.log_le_fld_12 h_eq_hyp_6356 J (S ^ c₂')
    (g.β * S ^ c₂') (S ^ 7)⁻¹ √((Fintype.card σ : ℝ) * (z + 1)) (one_le_pow₀ hS1)
    (fun X' hX' => hC w sc g S z h_le_hyp_88 σ h_step_hyp_19120 (fun α => (PolynomialRingsNs1658 α).convex_measure_eq_lem_2594) hF.tiles q (hqm mvpoly_poly_coeff_le_lem_92 (by omega)) hF.log_le_fld_12 J X' hX')
    (fun X' hX' => ConvexMeasureNs1356.ConvexMeasureNs888.card_le_lem_100 w J hF.tiles h_ne_zero_hyp_1976 he X' hX')
    Ω h_step_hyp_14296 h_le_hyp_14074 h_step_hyp_31284 Ps (fun P hP => (hPs P hP).2) (fun α _ => if α ∈ A then expDef_66 sc g else 0)
    (fun _ => expDef_66 sc g) hs h_step_hyp_40234 (fun _ => matrix_linear_exists_lem_1318) (fun _ => h_le_hyp_3730) N hN1 ((N : ℝ) ^ 2 * S ^ 10)⁻¹ prop_fld_1244 hδ1 X hX ν rfl h_lt_hyp_1986
  have h_step_hyp_45964 : (w.zmodDef_132 N J X).integrable_integral_eq_of_tendsto_lem = 0 :=
    w.convex_measure_eq_zero_lem_772 Finset.univ _ fun k _ => (J k.1).mean _ (hU k)
  have h_step_hyp_56396 : ∀ P : Nat.Primes, (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω P A X).integrable_integral_eq_of_tendsto_lem = 0 := by
    intro P
    unfold CombinatoricsGraphNs232.core_arithmetic_eq_lem_2
    exact w.convex_measure_eq_zero_lem_772 _ _ fun k _ =>
      (ConvexMeasureNs1356.ConvexMeasureNs888.zmod_eq_zero_of_prime_lem_2 w Ω P X hX (fun _ => (expDef_66 sc g).toNNReal) k).1
  have hb : ∀ P ∈ Ps, (w.A.pl P).b y (ν.n P) - (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (expDef_66 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) ≤
      w.IsZmodPrimeEqPred P (w.zmodDef_132 N J X) (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω P A X) := by
    intro P _
    have hl := abs_le_lem_404 (w.A.pl P) hyR.mean h_step_hyp_45964 (ν.convex_measure_eq_lem_7024 P)
    have hd : dist (ν.n P) Chain2.o = norm_integral_eq_of_measurable_lem (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω P A X) := by
      show dist ((w.A.pl P).nu_2 (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω P A X)) Chain2.o = _
      rw [(w.A.pl P).abs_eq_zero_lem_38, core_arithmetic_eq_zero_lem_808 (h_step_hyp_56396 P)]
    have hn := ConvexMeasureNs1356.ConvexMeasureNs888.log_sqrt_eq_zero_of_prime_lem w N matrix_linear_exists_lem_1318 Ω P A X hX h_step_hyp_21172 hF.log_le_fld_12
    have mvpoly_poly_tot_deg_le_lem_206 : dist y (w.zmodDef_132 N J X) * dist (ν.n P) Chain2.o ≤ (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (expDef_66 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) := by
      rw [hd]; exact mul_le_mul h_step_hyp_37684 hn (convex_measure_eq_zero_lem_728 _) (le_trans dist_nonneg h_step_hyp_37684)
    have h2 := (abs_le.mp hl).2
    show _ ≤ (w.A.pl P).b (w.zmodDef_132 N J X) (ν.n P)
    linarith
  have h_step_hyp_13630 : 0 ≤ w.d.D y := w.d.convex_measure_eq_zero_lem_348 hyR.fin
  have h_step_hyp_59662 : w.d.logSumDef_14 ν y = w.d.D y - ∑ P ∈ Ps, Real.log P * (w.A.pl P).b y (ν.n P) := rfl
  have hγ : ∀ P ∈ Ps, ∑ α, ((PolynomialRingsNs1658 α).wittSubspaceDef_534 (g.β * Real.exp (g.K * g.η)) (if α ∈ A then expDef_66 sc g else 0) P -
      g.β / (2 * sc.T)) = (∑ α ∈ A, (PolynomialRingsNs1658 α).expSumDef) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T)) := by
    intro P hP
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    have h1 : ∀ α, (PolynomialRingsNs1658 α).wittSubspaceDef_534 (g.β * Real.exp (g.K * g.η)) (if α ∈ A then expDef_66 sc g else 0) P =
        if α ∈ A then (PolynomialRingsNs1658 α).expSumDef else 0 := by
      intro α
      split_ifs
      · exact ConvexMeasureNs1356.ConvexMeasureNs888.exp_eq_lem_84 sc (PolynomialRingsNs1658 α) (hf α) (hPs P hP).1
      · exact ConvexMeasureNs1356.ConvexMeasureNs888.core_arithmetic_exists_lem_494 (PolynomialRingsNs1658 α) _ _
    rw [Finset.sum_congr rfl fun α _ => h1 α, Finset.sum_ite_mem, Finset.univ_inter]
  have h_step_hyp_40824 : ∑ P ∈ Ps, Real.log P * ((N : ℝ) * (∑ α, ((PolynomialRingsNs1658 α).wittSubspaceDef_534 (g.β * Real.exp (g.K * g.η))
        (if α ∈ A then expDef_66 sc g else 0) P - g.β / (2 * sc.T)) - (S ^ 7)⁻¹ * (10 * expDef_66 sc g * √((Fintype.card σ : ℝ) * z))) -
        (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * expDef_66 sc g * √((Fintype.card σ : ℝ) * z))) =
      (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (((∑ α ∈ A, (PolynomialRingsNs1658 α).expSumDef) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) - (S ^ 7)⁻¹ * (10 * expDef_66 sc g * √((Fintype.card σ : ℝ) * z))) - (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * expDef_66 sc g * √((Fintype.card σ : ℝ) * z))) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun P hP => by rw [hγ P hP]
  rw [h_step_hyp_40824] at h_mem_hyp_2138
  obtain ⟨hE, h_step_hyp_60522⟩ := ConvexMeasureNs1356.CoreArithmeticNs3702.matrix_linear_le_lem_2140 c₂' h_le_hyp_1344 h_step_hyp_21172 h_step_hyp_3496 schemes_curves_mem_lem_272 h_step_hyp_19120 h_le_hyp_2896 h_le_hyp_4618 hST h_le_hyp_2636 matrix_linear_exists_lem_1318 polynomial_rings_eq_lem_2624
  have h_log_le_hyp_998 : 0 ≤ (∑ P ∈ Ps, Real.log P) :=
    Finset.sum_nonneg fun P _ => Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have finrank_le_lem_260 : ∑ P ∈ Ps, Real.log P * (w.A.pl P).b y (ν.n P) - (∑ P ∈ Ps, Real.log P) * ((√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (expDef_66 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z))) ≤
      ∑ P ∈ Ps, Real.log P * w.IsZmodPrimeEqPred P (w.zmodDef_132 N J X) (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω P A X) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (hb P hP) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
  have hgoal : ∑ P ∈ Ps, Real.log P * (w.IsZmodPrimeEqPred P (w.zmodDef_132 N J X) (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω P A X) -
      (N : ℝ) * (∑ α ∈ A, (PolynomialRingsNs1658 α).expSumDef)) = ∑ P ∈ Ps, Real.log P * w.IsZmodPrimeEqPred P (w.zmodDef_132 N J X) (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω P A X) -
        (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (∑ α ∈ A, (PolynomialRingsNs1658 α).expSumDef)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun P _ => by ring
  have hcast : ((Fintype.card σ * N : ℕ) : ℝ) = (Fintype.card σ : ℝ) * (N : ℝ) := by push_cast; ring
  rw [hgoal, hcast]
  have h_le_hyp_2016 := mul_le_mul_of_nonneg_left hE h_log_le_hyp_998
  have coreArithmeticDef_2274 : (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (((∑ α ∈ A, (PolynomialRingsNs1658 α).expSumDef) - (Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) - (S ^ 7)⁻¹ * (10 * expDef_66 sc g * √((Fintype.card σ : ℝ) * z))) - (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * expDef_66 sc g * √((Fintype.card σ : ℝ) * z))) - (∑ P ∈ Ps, Real.log P) * ((√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (expDef_66 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z))) - (∑ P ∈ Ps, Real.log P) * ((N : ℝ) * (∑ α ∈ A, (PolynomialRingsNs1658 α).expSumDef)) = -((∑ P ∈ Ps, Real.log P) * ((N : ℝ) * ((Fintype.card σ : ℝ) * (g.β / (2 * sc.T))) + (N : ℝ) * ((S ^ 7)⁻¹ * (10 * expDef_66 sc g * √((Fintype.card σ : ℝ) * z))) + (√(N : ℝ) * (√((Fintype.card σ : ℝ) * (z + 1)) + (S ^ 7)⁻¹) + 16 * (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (10 * expDef_66 sc g * √((Fintype.card σ : ℝ) * z)) + (√(N : ℝ) * (S ^ 7)⁻¹ + 4 * (N : ℝ) * ((N : ℝ) ^ 2 * S ^ 10)⁻¹) * (expDef_66 sc g * √((Fintype.card σ : ℝ) * (N : ℝ) * z)) )) := by ring
  have sumDef_264 : (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ : ℝ) * (N : ℝ)) * g.β / S ^ 4 = (∑ P ∈ Ps, Real.log P) * ((Fintype.card σ : ℝ) * (N : ℝ) * g.β / S ^ 4) := by ring
  linarith

end ArtinDedekindLSeries
