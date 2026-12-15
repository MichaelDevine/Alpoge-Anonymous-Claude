module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ZmodZmodPred24
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrime
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogLe414
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogExpIff
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs556CoreArithmeticLe
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs318

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

theorem log_exists_lem_62 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (M m q₃ : ℕ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → LogStruct c Θ sc h η M → (m : ℝ) ≤ sc.n →
    sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃ →
    ∀ P : AbelianHeightsNs136, P.ConvexMeasureSitesNs2 m 0 (logDef_38 η) →
      (∀ (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → Real.log Q ≤ Θ →
        ∃ ζ : ZmodLogZmodStruct w sc Q (P.convex_measure_eq_lem_2594 h η), ConvexMeasureNs1482.AbsZmodStruct2 ζ) ∧
      (∀ (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → Real.log Q ≤ sc.T →
        Nonempty (w.ConvexMeasureNs1206 sc Q (P.convex_measure_eq_lem_2594 h η))) := by
  obtain ⟨mvpoly_poly_coeff_le_lem_92, hC⟩ := ArtinDedekindLSeries.PolynomialRingsNs50.exp_exists_of_prime_lem_10 hH
  refine ⟨mvpoly_poly_coeff_le_lem_92, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.log_le_lem_414 hH ce
  refine ⟨max (max mvpoly_poly_coeff_le_lem_92 cF) 2, fun c hc => ?_⟩
  have h_eq_zero_hyp_128 : mvpoly_poly_coeff_le_lem_92 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have norm_le_lem_26 : 2 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η M m q₃ hS hSt hm h_le_hyp_5302 P hP
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans hS.prop_fld_1688
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) < h := by linarith
  have h_mem_hyp_2814 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have h_lt_hyp_1032 := hSt.coeff_eq_lem_930
  have h_le_hyp_12562 := hSt.convex_measure_le_lem_2342
  have h_le_hyp_1548 : η ≤ 1 / 50 := h_le_hyp_12562.trans (by norm_num)
  have hmN : m ≤ sc.n := by exact_mod_cast hm
  have h_step_hyp_11512 : (7 : ℝ) ≤ sc.Y := sc.combinatorics_graph_le_lem_1878
  have h_le_hyp_4388 := hSt.ge
  have prop_fld_1586 : Θ ≤ sc.T / 4 := by
    have h2 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ (by linarith) norm_le_lem_26).trans hSt.pow_le
    nlinarith
  have h_le_hyp_5248 : 0 ≤ logDef_38 η := Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) h_lt_hyp_1032.le)
  have h_log_lt_hyp_52 : ((logDef_38 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := Int.ceil_lt_add_one _
  set K : ℕ := (logDef_38 η).toNat with h_step_hyp_26958
  have h_ne_hyp_420 : (K : ℤ) = logDef_38 η := Int.toNat_of_nonneg h_le_hyp_5248
  have h_le_hyp_3118 : (K : ℝ) = ((logDef_38 η : ℤ) : ℝ) := by rw [← h_ne_hyp_420]; norm_cast
  have h_log_le_hyp_496 : Real.log 1.8 ≤ 0.7 := by
    have h1 : Real.log 1.8 ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
    linarith [Real.log_two_lt_d9]
  have h_log_le_hyp_30 : 0 ≤ Real.log 1.8 := Real.log_nonneg (by norm_num)
  have h_abs_le_hyp_20 : (K : ℝ) ≤ sc.T := by
    have h1 : Real.log 1.8 / η ≤ Real.log 1.8 * Θ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hSt.eta h_log_le_hyp_30
    nlinarith
  have h_le_hyp_7728 : (K : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right h_log_lt_hyp_52 h_lt_hyp_1032
    have h2 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    rw [h_le_hyp_3118]; linarith
  have h_step_hyp_7878 : Real.exp η * (1 - η) ≤ 1 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 := Real.exp_pos η
    calc Real.exp η * (1 - η) ≤ Real.exp η * Real.exp (-η) := by
          apply mul_le_mul_of_nonneg_left _ h2.le; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have h_exp_le_hyp_66 : Real.exp η ≤ 1.0002 := by
    have h1 : (0 : ℝ) < 1 - η := by linarith
    nlinarith [Real.exp_pos η]
  have h_log_le_hyp_678 : Real.exp ((K : ℝ) * η) ≤ 1.81 := by
    calc Real.exp ((K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h_le_hyp_7728
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.81 := by linarith
  let g : CoreArithmeticNs2422 := ⟨h, η, K, infPlaceFinPlaceDiscrDef, h_lt_hyp_1032, h_le_hyp_1548⟩
  have hW : ArtinGaloisNs1314 c sc g sc.T :=
    ⟨h_abs_le_hyp_20, by show Real.exp ((K : ℝ) * η) ≤ sc.T; linarith [sc.artin_galois_le_lem_1846], hS.prop_fld_1688, hS.convex_measure_le_lem_1784, hS.prop_fld_1558,
      hS.prop_fld_1294, hS.thin, hS.artin_galois_le_lem_1012⟩
  have hon : g.CoreArithmeticNs2604 (P.convex_measure_eq_lem_2594 h η) := AbelianHeightsNs136.convex_measure_le_lem_3280 hP g le_rfl h_ne_hyp_420.ge
  have h_val_hyp_138 : ∀ j μ, P.convex_measure_eq_lem_2594 h η j μ ≤ 1 := by
    intro j μ; unfold AbelianHeightsNs136.convex_measure_eq_lem_2594; split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨fun Q _ hQ h_le_hyp_7830 => ?_, fun Q _ hQ h_le_hyp_7830 => ?_⟩
  · have heC : sc.e ≤ (sc.T ^ mvpoly_poly_coeff_le_lem_92)⁻¹ := by
      rw [hS.polynomial_rings_iff_lem_178]; exact inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 hce)
    have h_step_hyp_6722 : ConvexMeasureNs326 mvpoly_poly_coeff_le_lem_92 sc g := ⟨⟨heC, hS.prop_fld_1580⟩, AnalyticZeroFree.CombinatoricsGraphNs556.combinatorics_graph_prop_lem_716 hW h_eq_zero_hyp_128⟩
    have val_fld_656 : (g.β * sc.T) ^ mvpoly_poly_coeff_le_lem_92 ≤ sc.G := (pow_le_pow_right₀ h_mem_hyp_2814 h_eq_zero_hyp_128).trans hS.prop_fld_2206
    have h_exp_le_hyp_34 : Real.exp ((K : ℝ) * g.η) ≤ ((2 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
      have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) sc.artin_galois_le_lem_1846
      show Real.exp ((K : ℝ) * η) ≤ ((2 : ℕ) : ℝ) * (1 - 1 / sc.T)
      push_cast; linarith
    have h_exists_hyp_114 : ∀ j μ, P.convex_measure_eq_lem_2594 h η j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + K), μ ∈ g.absDef_114 i := by
      intro j μ coeff_ne_zero_of_val_lem
      by_contra hno
      apply coeff_ne_zero_of_val_lem
      apply hon.2 j μ
      intro i hi hμ
      exact hno ⟨i, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by simp only [zero_add]; exact hi⟩, hμ⟩
    have hq : ((2 : ℕ) : ℝ) ^ m * sc.T ^ mvpoly_poly_coeff_le_lem_92 ≤ Q := by
      have h1 : (2 : ℝ) ^ m ≤ sc.Y ^ sc.n :=
        (pow_le_pow_right₀ (by norm_num) hmN).trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
      have h2 : sc.T ^ mvpoly_poly_coeff_le_lem_92 ≤ (h * sc.T) ^ c :=
        (pow_le_pow_left₀ val_fld_2864.le (by nlinarith) mvpoly_poly_coeff_le_lem_92).trans (pow_le_pow_right₀ h_mem_hyp_2814 h_eq_zero_hyp_128)
      have h3 : (2 : ℝ) ^ m * sc.T ^ mvpoly_poly_coeff_le_lem_92 ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
        mul_le_mul h1 h2 (pow_pos val_fld_2864 _).le (pow_nonneg (by linarith) _)
      push_cast; linarith
    exact hC w sc g h_step_hyp_6722 val_fld_656 2 Nat.prime_two (by push_cast; linarith [sc.artin_galois_le_lem_1846]) 0 K
      (Nat.zero_add K).le h_exp_le_hyp_34 (P.convex_measure_eq_lem_2594 h η) m hmN (AbelianHeightsNs136.measurable_lt_lem_22 hP h η) h_val_hyp_138 hon
      h_exists_hyp_114 Q hq (h_le_hyp_7830.trans prop_fld_1586)
  · have h_step_hyp_3472 : P.ConvexMeasureSitesNs2 sc.n 0 (logDef_38 η) :=
      ⟨hP.1, hP.2.1, fun j k hj => hP.2.2.1 j k (hmN.trans hj), hP.2.2.2⟩
    have h_le_hyp_14450 : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ h_mem_hyp_2814 hcF).trans hS.prop_fld_2206
    have h_eq_hyp_6618 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q := by
      have h2 : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_mem_hyp_2814 hcF
      have h3 : sc.Y ^ sc.n * (h * sc.T) ^ cF ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
      show sc.Y ^ sc.n * (h * sc.T) ^ cF ≤ Q
      linarith
    exact hF w sc g (AnalyticZeroFree.CombinatoricsGraphNs556.combinatorics_graph_prop_lem_716 hW hcF) h_le_hyp_14450 hS.polynomial_rings_iff_lem_178 hS.prop_fld_1580 (P.convex_measure_eq_lem_2594 h η) Q
      (AbelianHeightsNs136.measurable_lt_lem_22 h_step_hyp_3472 h η) hon h_val_hyp_138 h_eq_hyp_6618 h_le_hyp_7830

end ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs678.CoreArithmeticNs318
