module

public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogLe414
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogExpIff
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrime
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs1030
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.TensorLiouvilleNs168

theorem convex_measure_le_of_exp_lem_4 {ce c : ℕ} {B x : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ} (hS : ArtinDedekindLSeries.ConvexMeasureNs1532.LogStruct46 ce c B x sc h)
    (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50) {k₁ : ℤ} (hk : 0 ≤ k₁)
    (schemes_curves_mem_lem_272 : Real.exp (k₁ * η) ≤ sc.T) (hK : (k₁ : ℝ) ≤ sc.T) {c' : ℕ} (hc : 2 * c' + 2 ≤ c) :
    ArtinGaloisNs1314 c' sc (ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 k₁) sc.T ∧
      ((ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 k₁).β * sc.T) ^ c' ≤ sc.G := by
  have val_fld_5822 : 1 ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : 0 < sc.T := by linarith
  have hKc : (((k₁ - 0).toNat : ℕ) : ℝ) = (k₁ : ℝ) := by
    have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hk)
    rw [sub_zero] at h1 ⊢
    exact_mod_cast h1
  have hβ : (ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 k₁).β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have h_mem_hyp_2814 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) hS.prop_fld_1688
  have h_le_hyp_4734 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_mem_hyp_2814 val_fld_5822
  have hcc : c' ≤ c := by omega
  have deriv_coeff_nat_deg_le_lem_6 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_le_hyp_4734 hcc
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, hS.prop_fld_1294, ?_, hS.artin_galois_le_lem_1012⟩, ?_⟩
  · show (((k₁ - 0).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKc]
    exact hK
  · show Real.exp ((((k₁ - 0).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKc]
    exact schemes_curves_mem_lem_272
  · rw [hβ]
    exact (pow_le_pow_right₀ val_fld_5822 hcc).trans hS.prop_fld_1688
  · rw [hβ]
    exact deriv_coeff_nat_deg_le_lem_6.trans hS.convex_measure_le_lem_1784
  · rw [hβ]
    exact deriv_coeff_nat_deg_le_lem_6.trans hS.prop_fld_1558
  · intro P hP
    obtain ⟨hl, hr⟩ := hS.thin P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hcc)
    gcongr
  · rw [hβ]
    exact deriv_coeff_nat_deg_le_lem_6.trans hS.prop_fld_2206

theorem exp_le_lem_132 {sc : CoreArithmeticNs3364} {η : ℝ} (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50) (h_step_hyp_44966 : η⁻¹ ≤ sc.T - 1) :
    0 ≤ logDef_38 η ∧ ((logDef_38 η : ℤ) : ℝ) ≤ sc.T ∧ Real.exp ((logDef_38 η : ℝ) * η) ≤ 5 * (1 - 1 / sc.T) ∧
      Real.exp ((logDef_38 η : ℝ) * η) ≤ sc.T := by
  have hT := sc.artin_galois_le_lem_1846
  have hl : 0 < Real.log 1.8 := Real.log_pos (by norm_num)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 1.8 < Real.log 2 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlt := Real.log_two_lt_d9
  have hgt := Real.log_two_gt_d9
  have hc := Int.ceil_lt_add_one (Real.log 1.8 / η)
  have hc0 : (0 : ℝ) ≤ Real.log 1.8 / η := div_nonneg hl.le hη.le
  have hw : (logDef_38 η : ℝ) < Real.log 1.8 / η + 1 := hc
  have hw0 : 0 ≤ logDef_38 η := by
    unfold logDef_38
    exact Int.ceil_nonneg hc0
  have log_height_le_lem_26 : Real.log 1.8 / η ≤ η⁻¹ := by
    rw [div_eq_mul_inv]
    have : Real.log 1.8 ≤ 1 := by linarith
    nlinarith [inv_pos.2 hη]
  have mvpoly_poly_tot_deg_le_lem_206 : (logDef_38 η : ℝ) * η ≤ Real.log 1.8 + 1 / 50 := by
    have e1 : (logDef_38 η : ℝ) * η ≤ (Real.log 1.8 / η + 1) * η := mul_le_mul_of_nonneg_right hw.le hη.le
    have e2 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    linarith
  have matrix_linear_eq_lem_5150 : Real.exp ((logDef_38 η : ℝ) * η) ≤ 1.8 * 2 := by
    calc Real.exp ((logDef_38 η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log 2) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 1.8 * 2 := by
          rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
  have hinv : 1 / sc.T ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  refine ⟨hw0, by linarith, by linarith, by linarith⟩

theorem log_le_lem_1520 (hH : IsExpGaloisExistsPred) : ∃ mvpoly_poly_coeff_le_lem_92 : ℕ, ∀ ce : ℕ, mvpoly_poly_coeff_le_lem_92 ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m : ℕ) (P : AbelianHeightsNs136),
    ArtinDedekindLSeries.ConvexMeasureNs1532.LogStruct46 ce c B x sc h → 0 < η → η ≤ 1 / 50 → η⁻¹ ≤ sc.T - 1 → m ≤ sc.n → P.ConvexMeasureSitesNs2 m 0 (logDef_38 η) →
    (∀ (Q : ℕ) [NeZero Q], sc.Y ^ sc.n * (h * sc.T) ^ c ≤ Q → Real.log Q ≤ sc.T →
        Nonempty (w.ConvexMeasureNs1206 sc Q (P.convex_measure_eq_lem_2594 h η))) ∧
      ∀ (q : ℕ) [NeZero q], (5 : ℝ) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
        ∃ ζ : ArtinDedekindLSeries.ZmodLogZmodStruct w sc q (P.convex_measure_eq_lem_2594 h η), ArtinDedekindLSeries.ConvexMeasureNs1482.AbsZmodStruct2 ζ := by
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := ArtinDedekindLSeries.PolynomialRingsNs50.exp_exists_of_prime_lem_10 hH
  refine ⟨mvpoly_poly_coeff_le_lem_92, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.log_le_lem_414 hH ce
  refine ⟨2 * (cF + mvpoly_poly_coeff_le_lem_92) + 2, fun c hc => ?_⟩
  intro B x w sc h η m P hS hη val_fld_128 h_step_hyp_44966 hm hP
  have val_fld_5822 : 1 ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : 0 < sc.T := by linarith
  have hh : 0 < h := lt_of_lt_of_le (pow_pos val_fld_2864 c) hS.prop_fld_1688
  have h_mem_hyp_2814 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) hS.prop_fld_1688
  have h_le_hyp_4734 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_mem_hyp_2814 val_fld_5822
  obtain ⟨hw0, h_mem_hyp_3222, h_le_hyp_5152, h_step_hyp_26446⟩ := exp_le_lem_132 (sc := sc) hη val_fld_128 h_step_hyp_44966
  obtain ⟨h_le_hyp_2188, h_le_hyp_14450⟩ := convex_measure_le_of_exp_lem_4 hS hh hη val_fld_128 hw0 h_step_hyp_26446 h_mem_hyp_3222 (c' := cF) (by omega)
  obtain ⟨h_le_hyp_7960, val_fld_656⟩ := convex_measure_le_of_exp_lem_4 hS hh hη val_fld_128 hw0 h_step_hyp_26446 h_mem_hyp_3222 (c' := mvpoly_poly_coeff_le_lem_92) (by omega)
  have hβ : (ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (logDef_38 η)).β = h := by
    show h * Real.exp (((0 : ℤ) : ℝ) * η) = h
    simp
  have hτ : (ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (logDef_38 η)).β⁻¹ ≤ sc.τ := by
    rw [hβ]
    exact hS.prop_fld_1580
  obtain ⟨hst, h_val_hyp_138, h_mem_hyp_1824, h_le_hyp_860⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.convex_measure_ne_zero_of_cont_mono_lem P hP hh hη val_fld_128
  have h_step_hyp_19264 : ConvexMeasureNs1910 sc.n (P.convex_measure_eq_lem_2594 h η) :=
    ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  refine ⟨fun Q _ hQ h_le_hyp_7830 => ?_, fun q _ hq hlq => ?_⟩
  · refine hF w sc _ h_le_hyp_2188 h_le_hyp_14450 hS.polynomial_rings_iff_lem_178 hτ (P.convex_measure_eq_lem_2594 h η) Q h_step_hyp_19264 h_mem_hyp_1824 h_val_hyp_138 ?_ h_le_hyp_7830
    rw [hβ]
    refine le_trans ?_ hQ
    have : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_le_hyp_4734 (by omega)
    have hY : 0 ≤ sc.Y ^ sc.n := by
      have := hS.artin_galois_le_lem_1012
      obtain ⟨CoreArithmeticInjNs2, h_prod_le_hyp_18⟩ :=
        Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
      have h_le_hyp_11400 : sc.lo ≤ sc.Y := ((sc.computable_exists_lem_38 CoreArithmeticInjNs2 h_prod_le_hyp_18).1).trans (sc.computable_exists_lem_38 CoreArithmeticInjNs2 h_prod_le_hyp_18).2
      have h_le_hyp_15048 : 0 ≤ sc.lo := le_trans (by positivity) hS.convex_measure_le_lem_1784
      exact pow_nonneg (h_le_hyp_15048.trans h_le_hyp_11400) _
    exact mul_le_mul_of_nonneg_left this hY
  · refine hC w sc _ ⟨⟨?_, hτ⟩, h_le_hyp_7960⟩ val_fld_656 5 Nat.prime_five (by push_cast; linarith [sc.artin_galois_le_lem_1846]) 0
      (ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (logDef_38 η)).K (by simp) ?_ (P.convex_measure_eq_lem_2594 h η) m hm hst h_val_hyp_138 h_mem_hyp_1824 h_le_hyp_860 q
      ?_ (by linarith)
    · rw [hS.polynomial_rings_iff_lem_178]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 hce)
    · show Real.exp ((((logDef_38 η - 0).toNat : ℕ) : ℝ) * η) ≤ _
      have hKc : (((logDef_38 η - 0).toNat : ℕ) : ℝ) = (logDef_38 η : ℝ) := by
        have h1 := Int.toNat_of_nonneg (sub_nonneg.2 hw0)
        rw [sub_zero] at h1 ⊢
        exact_mod_cast h1
      rw [hKc]
      push_cast
      exact h_le_hyp_5152
    · refine le_trans ?_ hq
      push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by omega)) (by positivity)

end ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs1030
